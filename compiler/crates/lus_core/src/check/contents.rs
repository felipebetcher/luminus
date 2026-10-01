//! The content discipline (`lang.md` 2.10): what a read and a write ask of
//! a cell, what each operation leaves in its twin, and what a cell holds when
//! it dies.
//!
//! [`check_body`] walks the body of one definition forward, with the twins in
//! scope. Every operation that runs on a cell binds its twin again by an
//! erased binding right after the statement that runs it: a write leaves
//! `.Init(e)`, the array with that cell `update`d, or the record with that
//! field replaced; a read of a content of class `1` leaves `.Uninit`. A block,
//! a `match` or a loop hands what it changed out through the tuple it gives,
//! and the twin bound after it is the one each of its exits left. A local
//! array's first twin is the list of its full cells, a twin keyed at a new
//! local that holds a moved pointer is the twin of what it points to, and a
//! content of class `*` may be forgotten. A twin bound to anything else is a
//! content this pass does not follow, LUS9001. An operation whose twin is not
//! bound again before the next statement runs is a term the elaborator
//! cannot make.
//!
//! After a statement of many exits, a `match` whose branches leave different
//! contents, the twin is stuck on the value the statement gives. Whether the
//! cell is full is then decided at each exit: when every exit left it full,
//! or every one left it empty, so is it after. A term of type `Empty` never
//! gives a value, so it is no exit, and what stands after it never runs.
//!
//! A read that runs needs the content full, decided by 3.2 over the facts in
//! scope: the content computes to `.Init`, a hypothesis in scope states it,
//! or the decision the driver hands over says so. A read of a cell that is
//! not full is LUS4005, and so is a write over a full cell of class `1`, and
//! a write to a field of a record cell that is not full. An erased position
//! runs nothing and asks nothing. A cell no twin speaks of is full, with a
//! value no fact knows (`lang.md` 2.10: a parameter's cells are full on
//! entry).
//!
//! A cell of an array is read off the writes on top of the array's content:
//! a write at an index decided equal, by conversion or by a hypothesis in
//! scope, gives the cell, and one at an index decided apart leaves the cell
//! below. The whole array is full when every write that no later write at an
//! equal index hides is full, and so is the content under them.
//!
//! A loop is a function called where it stands (`lang.md` 2.14). At each
//! `self`, a cell from outside that the turn changed is carried to the next
//! turn by a state, or holds again what it held at the entry; otherwise the
//! next turn would read the content of the entry, and the change is a form
//! this pass does not follow, LUS9001. A cell full at every turn may be
//! carried as the value it holds: a `0` state that is the twin of the cell
//! and has the type of what it holds stands for the twin `.Init` of itself;
//! the entry and every `self` then leave the cell full, holding the value
//! given for that state. The cell behind a pointer given to a state is
//! full, unless a twin state holds its content.
//!
//! What a caller reads as full is full when the function gives it back
//! (`lang.md` 2.10, 4.6): at every exit, the cell of a `mut` parameter holds
//! a value unless the result states its content (LUS4011), and the cell
//! behind each pointer of the result is full unless a twin field of the
//! result states its content, which is then the content. A pointer stored in
//! a cell, or in a constructor's field that no later field states the
//! content behind, points to a full cell too: what reads it back reads it as
//! full.
//!
//! A cell dies at the `}` of the block that binds it, and a cell behind a
//! `Ptr(T, stack)` at the `}` of the block that made the pointer: its twin is
//! then `.Uninit` or of class `*`, or it is LUS4006 (`lang.md` 2.10, 4.2). A
//! forget, a twin bound to `.Uninit` with no operation, is the same death.
//! A `Ptr(T, stack)` never leaves its frame: in a result, a loop state, a
//! write through a pointer, a constructor field or a tail call it is LUS4013
//! (`lang.md` 4.2).

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use super::typing::{Locals, class_at, decided_apart, enter_branch_at, leave_branch, type_of_at};
use super::{CheckCode, CheckError, CheckInfo, Datum};
use crate::conv::{ConvAt, ConvMode, NoSolving, convert_at};
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{
    Cx, Unfolding, apply, close_body, eval_at, eval_place, force_at, force_at_with, global_value,
    open_telescope, place_value,
};
use crate::ids::{Class, CtorId, GlobalId, LetId, Lvl, Name, Origin, PlaceId, TermId};
use crate::level::LevelGraph;
use crate::quote::{QuoteMode, quote_at, quote_place};
use crate::signature::GlobalKind;
use crate::term::{FixData, FixKind, LendKind, Place, Term, Written};
use crate::value::{Args, Closure, Elim, Env, Head, MemoryHead, PlaceValue, UnfoldHead, Value};

/// Whether a content is full, as 3.2 decides it over the facts in scope
/// (`lang.md` 2.10): the content of one cell, under the binders of the
/// scope. The driver answers it with the steps of the contents; an answer of
/// `false` only means it was not decided.
pub type Full<'a> =
    dyn Fn(&mut Cx, &mut LevelGraph, &mut Locals, &Value) -> Result<bool, CoreError> + 'a;

/// What LUS4005 says of a read (`lang.md` 2.10).
const NOT_FULL: &str = "a read needs the content full: a `1` content moves out and leaves the \
     cell `.Uninit`";

/// What LUS4005 says of a write over a full `1` (`lang.md` 2.10).
const WOULD_DROP: &str = "a write needs the content `.Uninit` or of class `*`: a write over a \
     full `1` would drop it";

/// What LUS4005 says of a write to a field of a record that is not full.
const WRITTEN_WHOLE: &str =
    "a write to a field keeps the other fields, so the record has to be full: write it whole";

/// What LUS4006 says (`lang.md` 2.10).
const CANNOT_DIE: &str = "a cell dies at `}` or at `free` with its content `.Uninit` or of \
     class `*`";

/// What LUS4013 says of a stack address (`lang.md` 4.2).
pub(super) const STACK: &str = "a `Ptr(T, stack)` dies at the `}` of the block that made it: it is not \
     returned, stored, made a loop state or passed to a tail call";

/// What LUS9001 says of a content bound after a statement that no
/// operation of the statement leaves.
const NOT_FOLLOWED: &str = "the content a statement leaves in a cell, in a form this checker \
     does not follow";

/// What LUS9001 says of a change a turn of a loop makes to a cell from
/// outside and does not carry to the next turn.
const NOT_CARRIED: &str = "a cell from outside a loop that a turn changes and does not carry \
     to the next turn";

/// What LUS9001 says of a change inside a block that the block around it
/// does not hand out.
const NOT_HANDED_OUT: &str = "a change inside a block that the block around it does not hand out";

/// What LUS4005 says of a cell a loop carries as a value (`lang.md` 2.14).
const CARRIED_FULL: &str = "a loop that carries a cell's content as a state starts every turn \
     with the cell full: the entry and every `self` leave it full";

/// What LUS4011 says of a writer's cell when the lend ends (`lang.md` 4.6).
const WRITER_FULL: &str = "a `mut` parameter's cell holds a value of its type when the lend \
     ends, at every exit, unless the result states its content";

/// What LUS4005 says of a pointer that leaves a function (`lang.md` 2.10).
const LEAVES_FULL: &str = "a pointer that leaves a function points to a full cell, unless the \
     result states its content: the caller reads it as full";

/// What LUS4005 says of a pointer given to a loop's state (`lang.md` 2.14).
const STATE_FULL: &str = "a pointer given to a loop's state points to a full cell, unless a \
     state holds its content: the next turn reads it as full";

/// What LUS4005 says of a pointer stored in a cell or in a constructor's
/// field (`lang.md` 2.10).
const STORED_FULL: &str = "a pointer stored in a cell or in a field points to a full cell, \
     unless a field states its content: what reads it back reads it as full";

/// How deep the search for a writer or a pointer goes into one value.
const MENTION_FUEL: u32 = 16;

/// How deep the search for a `Ptr(T, stack)` goes into one type.
pub(super) const STACK_FUEL: u32 = 16;

/// How many moved pointers the search for the cell a pointer points to
/// follows.
const MOVES: u32 = 64;

/// Checks the content discipline of every definition of a group that runs.
/// The answer is, in the order of the group, the errors of each. A
/// definition that is erased, and a declaration, run nothing and change no
/// cell.
pub fn check_group(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    info: &CheckInfo,
    group: &[GlobalId],
    full: &Full<'_>,
) -> Result<Vec<(GlobalId, Vec<CheckError>)>, CoreError> {
    let mut found = Vec::with_capacity(group.len());
    for &id in group {
        let decl = *cx.signature().global(id).ok_or(CoreError::BadId)?;
        let erased = info.erased.get(id.index() as usize) == Some(&super::Kind::Erased);
        let errors = match decl.body {
            Some(body)
                if decl.kind == GlobalKind::Def && !erased && !cx.signature().is_ghost(id) =>
            {
                check_body(cx, levels, Some(id), body, full)?
            }
            _ => Vec::new(),
        };
        found.push((id, errors));
    }
    Ok(found)
}

/// Checks the content discipline of the body of one definition, under no
/// binder. `global` is the definition itself, whose declared result may not
/// hold a `Ptr(T, stack)` and whose tail call passes none. The errors come in
/// the order of the walk.
pub fn check_body(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    global: Option<GlobalId>,
    body: TermId,
    full: &Full<'_>,
) -> Result<Vec<CheckError>, CoreError> {
    let mut walk = Walk {
        cx,
        levels,
        full,
        locals: Locals::new(),
        names: Vec::new(),
        twins: Vec::new(),
        made: BTreeMap::new(),
        entry: BTreeSet::new(),
        held: BTreeSet::new(),
        frames: Vec::new(),
        settled: Vec::new(),
        global,
        errors: Vec::new(),
        standing: Origin::CHECKER,
    };
    walk.standing = walk.origin_of(body);
    if let Some(id) = global {
        walk.result_stays(id, body)?;
    }
    match walk.cx.store().term(body).ok_or(CoreError::BadId)? {
        Term::Lam(telescope, inner) => walk.function(telescope, inner, None, 0)?,
        _ => {
            walk.go(body, 0, Vec::new(), 0)?;
        }
    }
    Ok(walk.errors)
}

/// The hypotheses in scope that 3.1 and 3.2 read: every binder whose type is
/// a goal form, `Eq`, `Le`, `Lt` or `Not` of one, as a variable of the scope
/// and that type. A driver that decides fullness with the steps of the
/// contents hands these over.
pub fn hypotheses(cx: &mut Cx, locals: &Locals) -> Result<Vec<(TermId, Value)>, CoreError> {
    let depth = locals.depth();
    let mut found = Vec::new();
    for at in 0..depth.0 {
        let Some(ty) = locals.ty(Lvl(at)).cloned() else {
            continue;
        };
        if !goal_form(cx, &ty)? {
            continue;
        }
        let Some(ix) = Lvl(at).to_index(depth) else {
            continue;
        };
        let var = cx.store_mut().add(Term::Var(ix), Origin::CHECKER);
        found.push((var, ty));
    }
    Ok(found)
}

/// Whether a type is a proposition 3.1 or 3.2 reads. `Not` and `Lt` are
/// definitions, read as written; `Eq` and `Le` are type formers, read once
/// forced.
fn goal_form(cx: &Cx, ty: &Value) -> Result<bool, CoreError> {
    let builtins = cx.signature().builtins();
    let folded = force_at_with(cx, ty.clone(), 0, Unfolding::No)?;
    if let Value::Rigid(Head::Global(id), _) | Value::Unfold(UnfoldHead::Global(id), ..) = &folded
        && (builtins.not == Some(*id) || builtins.lt == Some(*id))
    {
        return Ok(true);
    }
    Ok(match force_at(cx, ty.clone(), 0)? {
        Value::TypeCon(id, _) => builtins.eq == Some(id) || builtins.le == Some(id),
        _ => false,
    })
}

// ---- what the walk carries ---------------------------------------------------

/// One twin in scope: the level of its binder and the cell it is the content
/// of.
#[derive(Clone, Debug)]
struct Twin {
    level: Lvl,
    key: PlaceValue,
}

/// A loop or a local function whose name is in scope.
#[derive(Clone, Debug)]
struct Frame {
    /// The level of the name it calls itself by.
    self_level: Lvl,
    kind: FixKind,
    /// Its parameters, read under `entry`.
    telescope: crate::ids::TelescopeId,
    /// The environment it was made in.
    entry: Env,
    /// The first level of its body: a cell bound from here on dies at a
    /// turn.
    floor: usize,
    /// The level of its first parameter: a cell rooted below it is from
    /// outside.
    states: u32,
    /// The cells whose content a loop carries as a value, full at every
    /// turn.
    carried: Vec<Carried>,
}

/// A cell full at a loop's entry and at every `self`, whose content the loop
/// carries as a value: a `0` state that is the twin of the cell and stands
/// for `.Init` of itself (`lang.md` 2.14).
#[derive(Clone, Debug)]
struct Carried {
    /// The cell.
    key: PlaceValue,
    /// The position of the state among the loop's.
    state: usize,
}

/// A field write: the record cell keeps its other fields.
#[derive(Clone, Debug)]
struct FieldWrite {
    /// The record cell, as the store holds it, so that an erased read of an
    /// old field can be made.
    record: PlaceId,
    /// The number of the field written.
    field: u32,
    /// The value written.
    value: Value,
    /// The record the cell held, when its content was known.
    old: Option<Value>,
    /// The environment before the write.
    env: Env,
    /// When the record is a cell of an array: the content of the array
    /// before the write and `nat` of the index. The twin is then of the
    /// whole array, `update`d at that index (`lang.md` 2.10).
    in_array: Option<(Value, Value)>,
}

/// What an operation leaves in a cell.
#[derive(Clone, Debug)]
enum Left {
    /// This content.
    Content(Value),
    /// Every cell of it `.Uninit`: a whole array moved out.
    Emptied,
    /// The record with one field replaced.
    Field(Rc<FieldWrite>),
}

/// An operation run by a statement that is not bound again yet.
#[derive(Clone, Debug)]
struct Op {
    /// The cell whose twin it changes.
    key: PlaceValue,
    left: Left,
    /// The type the cell holds after it.
    ty: Value,
    /// Where it runs.
    origin: Origin,
}

/// One way control leaves a block: the scope there, the value it gives, the
/// operations of its last term, and the twins in scope then.
#[derive(Clone, Debug)]
struct Exit {
    locals: Locals,
    tail: Value,
    ops: Vec<Op>,
    twins: Vec<Twin>,
    /// Where control leaves.
    origin: Origin,
}

/// What the scope says a cell holds now.
#[derive(Clone, Debug)]
enum Now {
    /// What an operation or a twin left, with the type it holds.
    Is(Left, Value),
    /// No twin ever spoke of it: full, with a value no fact knows.
    Untouched,
    /// A newer twin of a cell around it or inside it hid its own.
    Lost,
}

/// Whether a content is full.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Fill {
    Full,
    Empty,
    Unknown,
}

struct Walk<'c, 'f> {
    cx: &'c mut Cx,
    levels: &'c mut LevelGraph,
    full: &'f Full<'f>,
    locals: Locals,
    /// The name of each binder in scope, for what an error shows.
    names: Vec<Name>,
    /// The twins in scope, innermost last.
    twins: Vec<Twin>,
    /// Where each twin binder was made, by level: where a cell was emptied.
    made: BTreeMap<u32, Origin>,
    /// The levels of the twins of a function's parameters, as on entry.
    entry: BTreeSet<u32>,
    /// The levels of the states of a loop that carry a cell as its value:
    /// each stands for the content `.Init` of itself (`lang.md` 2.14).
    held: BTreeSet<u32>,
    frames: Vec<Frame>,
    /// The twins bound after a statement of many exits whose every exit
    /// left the cell full, or every one left it empty: the level of the
    /// twin, the content it holds, and that fill. The content is stuck on
    /// what the statement gives, so only the exits could decide it.
    settled: Vec<(Lvl, Value, Fill)>,
    global: Option<GlobalId>,
    errors: Vec<CheckError>,
    standing: Origin,
}

impl Walk<'_, '_> {
    fn origin_of(&self, term: TermId) -> Origin {
        match self.cx.store().origin(term) {
            Some(origin) if !origin.is_checker() => origin,
            _ => self.standing,
        }
    }

    fn depth(&self) -> Lvl {
        self.locals.depth()
    }

    fn shrink(&mut self, len: usize) {
        self.locals.truncate(len);
        self.names.truncate(len);
        let floor = u32::try_from(len).unwrap_or(u32::MAX);
        self.twins.retain(|twin| twin.level.0 < floor);
        self.entry.retain(|level| *level < floor);
        self.held.retain(|level| *level < floor);
        self.settled.retain(|(level, ..)| level.0 < floor);
    }

    fn eval(&self, term: TermId, rec: u32) -> Result<Value, CoreError> {
        eval_at(self.cx, self.locals.env(), term, rec)
    }

    fn force(&self, value: &Value, rec: u32) -> Result<Value, CoreError> {
        force_at(self.cx, value.clone(), rec)
    }

    fn same(
        &mut self,
        depth: Lvl,
        one: &Value,
        other: &Value,
        rec: u32,
    ) -> Result<bool, CoreError> {
        let at = ConvAt {
            depth,
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        Ok(convert_at(self.cx, self.levels, at, one, other, &mut NoSolving, rec)?.is_equal())
    }

    fn call(&self, id: Option<GlobalId>, args: Vec<Value>) -> Result<Value, CoreError> {
        let id = id.ok_or(CoreError::Malformed)?;
        apply(self.cx, global_value(self.cx, id)?, Args::from(args))
    }

    fn ctor(&self, id: Option<CtorId>, args: Vec<Value>) -> Result<Value, CoreError> {
        Ok(Value::Ctor(
            id.ok_or(CoreError::Malformed)?,
            Args::from(args),
        ))
    }

    /// Brings a binder into scope, a twin when it is one.
    fn push_bound(
        &mut self,
        ty: Value,
        twin_of: Option<Place>,
        name: Name,
        rec: u32,
    ) -> Result<(), CoreError> {
        let key = self.key_of(twin_of, rec)?;
        let level = self.locals.push_bound_twin(self.cx, ty, twin_of, rec)?;
        self.names.push(name);
        self.bound_twin(level, key);
        Ok(())
    }

    fn push_defined(
        &mut self,
        ty: Value,
        value: Value,
        twin_of: Option<Place>,
        name: Name,
        rec: u32,
    ) -> Result<(), CoreError> {
        let key = self.key_of(twin_of, rec)?;
        let level = self
            .locals
            .push_defined_twin(self.cx, ty, value, twin_of, rec)?;
        self.names.push(name);
        self.bound_twin(level, key);
        Ok(())
    }

    fn key_of(&self, twin_of: Option<Place>, rec: u32) -> Result<Option<PlaceValue>, CoreError> {
        let Some(place) = twin_of else {
            return Ok(None);
        };
        let key = place_value(self.cx, self.locals.env(), place, rec)?;
        Ok(Some(self.resolve(&self.locals, &key, rec)?))
    }

    fn bound_twin(&mut self, level: Lvl, key: Option<PlaceValue>) {
        if let Some(key) = key {
            self.twins.push(Twin { level, key });
            self.made.insert(level.0, self.standing);
        }
    }

    // ---- statements and blocks ------------------------------------------

    /// Walks a term that runs as a block: its statements in order, and each
    /// of its exits. `floor` is the first level bound in the block, whose
    /// cells die at its exits; `pending` is what ran before it and waits for
    /// its twin.
    fn go(
        &mut self,
        term: TermId,
        floor: usize,
        pending: Vec<Op>,
        rec: u32,
    ) -> Result<Vec<Exit>, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let before = self.standing;
        self.standing = self.origin_of(term);
        let walked = self.block(term, floor, pending, next);
        self.standing = before;
        walked
    }

    fn block(
        &mut self,
        term: TermId,
        floor: usize,
        pending: Vec<Op>,
        rec: u32,
    ) -> Result<Vec<Exit>, CoreError> {
        let node = self.cx.store().term(term).ok_or(CoreError::BadId)?;
        match node {
            Term::Let(id) => {
                let data = self.cx.store().let_data(id).ok_or(CoreError::BadId)?;
                if data.twin_of.is_some() {
                    // Twins with no statement before them: the start of a
                    // body or of a branch, or a forget.
                    let exit = self.here(Value::var(self.depth()), pending);
                    return self.rebinds(term, floor, None, vec![exit], rec);
                }
                if !pending.is_empty() {
                    return Err(CoreError::Malformed);
                }
                self.statement(id, floor, rec)
            }
            Term::Match(id) => {
                let data = self.cx.store().match_data(id).ok_or(CoreError::BadId)?;
                let mut pending = pending;
                self.runs(data.scrutinee, &mut pending, rec)?;
                let mut exits = Vec::new();
                for branch in self.cx.store().branches(data.branches).to_vec() {
                    let here = self.locals.len();
                    let entered =
                        enter_branch_at(self.cx, self.levels, &mut self.locals, data, branch, rec)?;
                    let names = self.cx.store().names(branch.names).to_vec();
                    let mut at = 0usize;
                    while self.names.len() < self.locals.len() {
                        self.names.push(names.get(at).copied().unwrap_or(Name(0)));
                        at += 1;
                    }
                    let walked = self.go(branch.body, floor, pending.clone(), rec);
                    leave_branch(self.cx, &mut self.locals, entered);
                    self.shrink(here);
                    exits.extend(walked?);
                }
                if let Some(default) = data.default {
                    exits.extend(self.go(default, floor, pending, rec)?);
                }
                Ok(exits)
            }
            Term::App(fun, args) if self.is_loop(fun)? => {
                if !pending.is_empty() {
                    return Err(CoreError::Malformed);
                }
                let args = self.cx.store().terms(args).to_vec();
                self.run_loop(term, fun, &args, rec)
            }
            // A loop of no state is run where it stands with no call.
            Term::Fix(_) if self.is_loop(term)? => {
                if !pending.is_empty() {
                    return Err(CoreError::Malformed);
                }
                self.run_loop(term, term, &[], rec)
            }
            _ => {
                let mut ops = pending;
                self.runs(term, &mut ops, rec)?;
                let tail = self.eval(term, rec)?;
                self.leaf_exit(term, tail, ops, floor, rec)
            }
        }
    }

    /// The exit a last term makes: a turn of a loop is none, and anything
    /// else leaves the block, where its cells die.
    fn leaf_exit(
        &mut self,
        term: TermId,
        tail: Value,
        ops: Vec<Op>,
        floor: usize,
        rec: u32,
    ) -> Result<Vec<Exit>, CoreError> {
        let origin = self.origin_of(term);
        let mut exit = self.here(tail, ops);
        exit.origin = origin;
        if let Some(Term::App(fun, args)) = self.cx.store().term(term) {
            let args = self.cx.store().terms(args).to_vec();
            if let Some(frame) = self.frame_called(fun)? {
                self.passes_on(&frame, &args, &exit, origin, rec)?;
                if frame.kind == FixKind::Loop {
                    self.turn_keeps(&frame, &exit, rec)?;
                    let given = self.given(&args, exit, origin, rec)?;
                    self.carries(&frame, &given, rec)?;
                    let exit = given.exit;
                    self.dies(&exit, frame.floor, origin, rec)?;
                    return Ok(Vec::new());
                }
            }
            if let Some(Term::Global(id)) = self.cx.store().term(fun)
                && Some(id) == self.global
            {
                self.stack_args(fun, &args, origin, "a tail call", rec)?;
            }
        }
        // Control never gets past a term of type `Empty`, so no cell dies
        // there (`lang.md` 2.6).
        if self.never_returns(term, rec)? {
            return Ok(Vec::new());
        }
        self.dies(&exit, floor, origin, rec)?;
        Ok(vec![exit])
    }

    /// Whether a term that runs never gives a value: its type is `Empty`,
    /// which has none, as a call of `abort` is.
    fn never_returns(&mut self, term: TermId, rec: u32) -> Result<bool, CoreError> {
        let Some(empty) = self.cx.signature().builtins().empty else {
            return Ok(false);
        };
        let ty = type_of_at(self.cx, self.levels, &mut self.locals, term, rec)?;
        Ok(matches!(self.force(&ty, rec)?, Value::TypeCon(id, _) if id == empty))
    }

    /// The scope as it stands, with the operations that wait for their twin.
    fn here(&self, tail: Value, ops: Vec<Op>) -> Exit {
        Exit {
            locals: self.locals.clone(),
            tail,
            ops,
            twins: self.twins.clone(),
            origin: self.standing,
        }
    }

    /// One statement: its value runs, then the twins it changed are bound
    /// again, then the rest.
    fn statement(&mut self, id: LetId, floor: usize, rec: u32) -> Result<Vec<Exit>, CoreError> {
        let data = self.cx.store().let_data(id).ok_or(CoreError::BadId)?;
        let ty = self.eval(data.ty, rec)?;
        let class = class_at(self.cx, &self.locals, data.written, &ty)?;
        let start = self.locals.len();
        let env_before = self.locals.env().clone();
        let before = self.standing;
        self.standing = self.origin_of(data.value);
        let exits = if class == Class::Zero && !self.runs_anyway(data.value, rec)? {
            // An erased position runs nothing (`lang.md` 1.2).
            let tail = self.eval(data.value, rec)?;
            vec![self.here(tail, Vec::new())]
        } else if self.is_block(data.value)? {
            self.go(data.value, start, Vec::new(), rec)?
        } else {
            let mut ops = Vec::new();
            self.runs(data.value, &mut ops, rec)?;
            if self.never_returns(data.value, rec)? {
                Vec::new()
            } else {
                let tail = self.eval(data.value, rec)?;
                vec![self.here(tail, ops)]
            }
        };
        self.standing = before;
        // A statement with no exit never gets to the rest of the block: a
        // call of type `Empty`, a `match` with no branch, a loop that never
        // leaves. What stands after it never runs (`lang.md` 2.6).
        if exits.is_empty() {
            return Ok(Vec::new());
        }
        let value = self.eval(data.value, rec)?;
        let here = self.locals.len();
        self.push_defined(ty, value, None, data.name, rec)?;
        let group = Group {
            env_before,
            start,
            level: Lvl(u32::try_from(here).unwrap_or(u32::MAX)),
        };
        let walked = self.rebinds(data.body, floor, Some(group), exits, rec);
        self.shrink(here);
        walked
    }

    /// Whether a value of an erased type runs all the same: a call of a
    /// function that writes, whose result is only facts and what it leaves
    /// in the cells it lends (`lang.md` 2.5).
    fn runs_anyway(&mut self, term: TermId, rec: u32) -> Result<bool, CoreError> {
        let Some(Term::App(fun, _)) = self.cx.store().term(term) else {
            return Ok(false);
        };
        let ty = type_of_at(self.cx, self.levels, &mut self.locals, fun, rec)?;
        Ok(matches!(
            self.force(&ty, rec)?,
            Value::Pi(_, crate::term::PiClass::Runs)
        ))
    }

    fn is_block(&self, term: TermId) -> Result<bool, CoreError> {
        Ok(match self.cx.store().term(term).ok_or(CoreError::BadId)? {
            Term::Let(_) | Term::Match(_) => true,
            Term::App(fun, _) => self.is_loop(fun)?,
            Term::Fix(_) => self.is_loop(term)?,
            _ => false,
        })
    }

    fn is_loop(&self, fun: TermId) -> Result<bool, CoreError> {
        Ok(match self.cx.store().term(fun).ok_or(CoreError::BadId)? {
            Term::Fix(id) => {
                self.cx.store().fix_data(id).ok_or(CoreError::BadId)?.kind == FixKind::Loop
            }
            _ => false,
        })
    }

    /// The twins bound right after a statement, each checked against every
    /// exit of it, then the rest of the block.
    fn rebinds(
        &mut self,
        term: TermId,
        floor: usize,
        group: Option<Group>,
        exits: Vec<Exit>,
        rec: u32,
    ) -> Result<Vec<Exit>, CoreError> {
        let here = self.locals.len();
        // What each exit binds the statement's variable to, so that a twin
        // bound from it is read as that exit gives it.
        let mut envs: Vec<Env> = exits
            .iter()
            .map(|exit| match &group {
                Some(group) => group.env_before.push(exit.tail.clone()),
                None => self.locals.env().clone(),
            })
            .collect();
        let mut rebound: Vec<PlaceValue> = Vec::new();
        let mut current = term;
        while let Some(Term::Let(id)) = self.cx.store().term(current) {
            let data = self.cx.store().let_data(id).ok_or(CoreError::BadId)?;
            let Some(place) = data.twin_of else {
                break;
            };
            let key = self.key_of(Some(place), rec)?.ok_or(CoreError::Malformed)?;
            let ty = self.eval(data.ty, rec)?;
            let value = self.eval(data.value, rec)?;
            // After a statement of many exits the twin is stuck on the value
            // the statement gives, so whether the cell is full is decided at
            // each exit, where its content is known.
            let many = group.is_some() && exits.len() > 1;
            let mut fills = Vec::with_capacity(exits.len());
            for (exit, env) in exits.iter().zip(envs.iter_mut()) {
                let actual = match &group {
                    Some(_) => eval_at(self.cx, env, data.value, rec)?,
                    None => value.clone(),
                };
                let at = Prescribed {
                    exit,
                    group: group.as_ref(),
                    key: &key,
                    ty: &ty,
                };
                fills.extend(self.prescribed(&at, &actual, many, rec)?);
                *env = env.push_twin(actual, key.clone());
            }
            let level = self.depth();
            self.push_defined(ty, value.clone(), Some(place), data.name, rec)?;
            if many
                && fills.len() == exits.len()
                && let Some(&first) = fills.first()
                && first != Fill::Unknown
                && fills.iter().all(|fill| *fill == first)
            {
                self.settled.push((level, value, first));
            }
            rebound.push(key);
            current = data.body;
        }
        // Every change a statement made is bound again before the next one
        // runs: the twin in scope is the content now (`lang.md` 2.10). The
        // last term of a block is no statement: an operation of the one
        // before it may wait for the twin the block hands out.
        let last = !matches!(self.cx.store().term(current), Some(Term::Let(_)));
        let mut pending = Vec::new();
        let mut lost = false;
        for exit in &exits {
            let start = group.as_ref().map(|group| group.start);
            for key in changed(exit, start) {
                if rebound.iter().any(|done| done.same_cell(&key)) {
                    continue;
                }
                let op = exit.ops.iter().rev().find(|op| op.key.same_cell(&key));
                match op {
                    Some(op) if last && exits.len() == 1 => pending.push(op.clone()),
                    // A twin bound inside the statement's block that the
                    // block does not hand out: after it the scope would
                    // still hold the content from before the change. The
                    // program is not wrong for it, and this checker cannot
                    // follow it.
                    None => {
                        if !lost {
                            let error = CheckError::new(self.standing, CheckCode::NotBuiltYet)
                                .with("what", Datum::Text(NOT_HANDED_OUT))
                                .with("cell", self.key_datum(&key));
                            self.errors.push(error);
                        }
                        lost = true;
                    }
                    _ => {
                        self.shrink(here);
                        return Err(CoreError::Malformed);
                    }
                }
            }
        }
        let walked = self.go(current, floor, pending, rec);
        self.shrink(here);
        walked
    }

    /// Checks one twin bound after a statement against one exit of it: the
    /// content the operations of the exit prescribe, or the one the exit
    /// hands out, or a forget. With `fill`, the answer is also whether the
    /// cell is full at that exit, when the twin is one of those.
    fn prescribed(
        &mut self,
        at: &Prescribed<'_>,
        actual: &Value,
        fill: bool,
        rec: u32,
    ) -> Result<Option<Fill>, CoreError> {
        let exit = at.exit;
        let depth = Lvl(exit.locals.depth().0.max(self.depth().0).saturating_add(1));
        let mut locals = exit.locals.clone();
        // A twin keyed at the local the statement binds: the local array's
        // first twin, or the cell a moved pointer points to.
        let key = match at.group {
            Some(group) => match self.rekey(&locals, at.key, group.level, &exit.tail, rec)? {
                Rekey::Same(key) => key,
                Rekey::First => {
                    let expected = self.full_content(at.ty, &exit.tail, rec)?;
                    if self.same(depth, actual, &expected, rec)? {
                        return Ok(fill.then_some(Fill::Full));
                    }
                    self.not_followed();
                    return Ok(None);
                }
            },
            None => at.key.clone(),
        };
        let now = self.known(&locals, &exit.ops, &key, rec)?;
        let matched = match &now {
            Now::Is(Left::Content(content), _) => self.same(depth, actual, content, rec)?,
            Now::Is(Left::Emptied, _) => self.all_empty(actual, rec)?,
            Now::Is(Left::Field(write), _) => self.field_replaced(depth, actual, write, rec)?,
            Now::Untouched | Now::Lost => {
                let stuck = self.stuck_content(&locals, &key, rec)?;
                match stuck {
                    Some(stuck) => self.same(depth, actual, &stuck, rec)?,
                    None => false,
                }
            }
        };
        if matched {
            if !fill {
                return Ok(None);
            }
            // A cell no twin spoke of is full, whatever its stuck content.
            let found = match now {
                Now::Untouched => Fill::Full,
                _ => self.decide(&mut locals, actual, rec)?,
            };
            return Ok(Some(found));
        }
        // A forget: the content is let go with no operation, which only a
        // content of class `*` may be, or one that is empty already.
        if self.is_forget(actual, rec)? {
            let held = self.decide_now(&mut locals, &now, rec)?;
            if held == Fill::Empty {
                return Ok(fill.then_some(Fill::Empty));
            }
            let class = match &now {
                Now::Is(_, held) => class_at(self.cx, &locals, Written::None, held)?,
                _ => self.twin_class(&locals, at.ty)?,
            };
            if class != Class::Many {
                let error = CheckError::new(self.standing, CheckCode::CellCannotDie)
                    .with("cell", self.key_datum(&key))
                    .note(CANNOT_DIE);
                self.errors.push(error);
            }
            return Ok(fill.then_some(Fill::Empty));
        }
        self.not_followed();
        Ok(None)
    }

    /// LUS9001 for a twin bound after a statement to a content that no
    /// operation of the statement leaves. No rule of `lang.md` 2.10 refuses
    /// the program for it: the content is in a form this pass does not
    /// follow.
    fn not_followed(&mut self) {
        self.not_followed_at(self.standing);
    }

    fn not_followed_at(&mut self, origin: Origin) {
        let error =
            CheckError::new(origin, CheckCode::NotBuiltYet).with("what", Datum::Text(NOT_FOLLOWED));
        self.errors.push(error);
    }

    /// The key of a twin bound after a statement, read at the exit: a key
    /// rooted at the statement's own local is its first twin, or, when that
    /// local holds a pointer moved from another, the cell that one points to.
    fn rekey(
        &mut self,
        locals: &Locals,
        key: &PlaceValue,
        level: Lvl,
        tail: &Value,
        rec: u32,
    ) -> Result<Rekey, CoreError> {
        if root_level(key) != Some(level) {
            return Ok(Rekey::Same(key.clone()));
        }
        if matches!(key, PlaceValue::Cell(_)) {
            return Ok(Rekey::First);
        }
        match self.force(tail, rec)? {
            Value::Rigid(Head::Var(from), spine) if spine.is_empty() => {
                let moved = with_root(key, PlaceValue::Cell(from));
                Ok(Rekey::Same(self.resolve(locals, &moved, rec)?))
            }
            _ => Err(CoreError::Malformed),
        }
    }

    /// The content of a cell full of `value`: `.Init(value)`, or the list of
    /// full cells of an array, as the type of its twin says.
    fn full_content(
        &mut self,
        twin_ty: &Value,
        value: &Value,
        rec: u32,
    ) -> Result<Value, CoreError> {
        let builtins = *self.cx.signature().builtins();
        let (held, list) = self
            .content_elem(twin_ty, rec)?
            .ok_or(CoreError::Malformed)?;
        if list {
            self.call(builtins.contents, vec![held, value.clone()])
        } else {
            self.ctor(builtins.init, vec![held, value.clone()])
        }
    }

    // ---- loops and functions --------------------------------------------

    /// A loop applied where it stands to its first state: the twins it
    /// carries start as the contents now, and its exits are the ways out that
    /// are no turn.
    fn run_loop(
        &mut self,
        term: TermId,
        fun: TermId,
        args: &[TermId],
        rec: u32,
    ) -> Result<Vec<Exit>, CoreError> {
        let Some(Term::Fix(id)) = self.cx.store().term(fun) else {
            return Err(CoreError::Malformed);
        };
        let data = self.cx.store().fix_data(id).ok_or(CoreError::BadId)?;
        let origin = self.origin_of(term);
        let entry = self.locals.env().clone();
        let frame = Frame {
            self_level: Lvl(0),
            kind: FixKind::Loop,
            telescope: data.telescope,
            entry: entry.clone(),
            floor: 0,
            states: 0,
            carried: Vec::new(),
        };
        let mut ops = Vec::new();
        for arg in args {
            self.runs(*arg, &mut ops, rec)?;
        }
        if !ops.is_empty() {
            return Err(CoreError::Malformed);
        }
        let start = self.here(Value::var(self.depth()), Vec::new());
        self.passes_on(&frame, args, &start, origin, rec)?;
        self.stack_states(&data, origin, rec)?;
        let given = self.given(args, start, origin, rec)?;
        self.fix_body(&data, Some(&given), rec)
    }

    /// The arguments of a call of a loop by its name, read where it stands.
    fn given(
        &mut self,
        args: &[TermId],
        exit: Exit,
        origin: Origin,
        rec: u32,
    ) -> Result<Given, CoreError> {
        let mut values = Vec::with_capacity(args.len());
        let mut places = Vec::with_capacity(args.len());
        for arg in args {
            values.push(self.eval(*arg, rec)?);
            places.push(self.arg_place(*arg, rec)?);
        }
        Ok(Given {
            values,
            places,
            exit,
            origin,
        })
    }

    /// The body of a loop or of a local function, under its parameters and
    /// its name.
    fn fix_body(
        &mut self,
        data: &FixData,
        given: Option<&Given>,
        rec: u32,
    ) -> Result<Vec<Exit>, CoreError> {
        let here = self.locals.len();
        let frames = self.frames.len();
        let entry = self.locals.env().clone();
        let walked = self.fix_inside(data, entry, here, given, rec);
        self.frames.truncate(frames);
        self.shrink(here);
        walked
    }

    fn fix_inside(
        &mut self,
        data: &FixData,
        entry: Env,
        here: usize,
        given: Option<&Given>,
        rec: u32,
    ) -> Result<Vec<Exit>, CoreError> {
        let self_ty = if self.cx.store().telescope_len(data.telescope) == 0 {
            self.eval(data.result, rec)?
        } else {
            let pi = self.cx.store_mut().add(
                Term::Pi(data.telescope, data.result, crate::term::PiClass::Computed),
                Origin::CHECKER,
            );
            self.eval(pi, rec)?
        };
        self.open(data.telescope, data.kind == FixKind::Function, rec)?;
        if data.kind == FixKind::Function {
            let result = self.eval(data.result, rec)?;
            if self.holds_stack(&result, STACK_FUEL, rec)? {
                self.stack_error(self.standing, "a result");
            }
        }
        let self_level = self.depth();
        self.locals.push_bound(self_ty);
        self.names.push(data.name);
        let floor = self.locals.len();
        self.frames.push(Frame {
            self_level,
            kind: data.kind,
            telescope: data.telescope,
            entry,
            floor,
            states: u32::try_from(here).unwrap_or(u32::MAX),
            carried: Vec::new(),
        });
        let floor = match data.kind {
            FixKind::Loop => floor,
            FixKind::Function => here,
        };
        if data.kind == FixKind::Loop {
            let states = u32::try_from(here).unwrap_or(u32::MAX);
            self.held_states(data.telescope, states, rec)?;
            if let (Some(given), Some(frame)) = (given, self.frames.last().cloned()) {
                self.carries(&frame, given, rec)?;
            }
        }
        let exits = self.go(data.body, floor, Vec::new(), rec)?;
        if data.kind == FixKind::Function {
            let count = self.cx.store().telescope_len(data.telescope) as usize;
            self.leaves(here, count, &exits, rec)?;
        }
        Ok(exits)
    }

    /// At every exit of a function, the cell of each `mut` parameter holds a
    /// value (`lang.md` 4.6), and the cell behind each pointer of the result
    /// is full unless the result states its content: a caller reads a cell
    /// no fact speaks of as full, as the function read its parameters'
    /// (`lang.md` 2.10). `first` is the level of the first parameter.
    fn leaves(
        &mut self,
        first: usize,
        count: usize,
        exits: &[Exit],
        rec: u32,
    ) -> Result<(), CoreError> {
        for exit in exits {
            for at in first..first.saturating_add(count) {
                let level = Lvl(u32::try_from(at).unwrap_or(u32::MAX));
                let Some(ty) = exit.locals.ty(level).cloned() else {
                    continue;
                };
                if !matches!(self.force(&ty, rec)?, Value::Lent(LendKind::Mut, _)) {
                    continue;
                }
                let key = PlaceValue::Val(Rc::new(PlaceValue::Cell(level)));
                let key = self.resolve(&exit.locals, &key, rec)?;
                // A writer returned or passed on in a tail call hands its
                // promise over with it.
                if self.mentions(&exit.locals, &exit.tail, level, &key, MENTION_FUEL, rec)? {
                    continue;
                }
                // A result that states the content the cell is left with
                // promises that content instead; the out twin field is then
                // checked against the cell with the other twin fields.
                if self.result_states(exit, &key, rec)? {
                    continue;
                }
                let mut locals = exit.locals.clone();
                let now = self.known(&locals, &exit.ops, &key, rec)?;
                if self.fill_now(&mut locals, &exit.ops, &key, &now, rec)? != Fill::Full {
                    let name = self.names.get(at).copied().unwrap_or(Name(0));
                    let error = CheckError::new(exit.origin, CheckCode::WriterLeftEmpty)
                        .with("cell", Datum::Name(name))
                        .note(WRITER_FULL);
                    self.errors.push(error);
                }
            }
            self.result_cells(exit, &exit.tail, &[], MENTION_FUEL, rec)?;
        }
        Ok(())
    }

    /// Whether the result an exit gives states what the cell at `key` holds:
    /// a twin field of the result is the cell's, and a later field's type
    /// reads it (`lang.md` 4.6: unless the result states the content, a
    /// writer's cell holds a full value when the lend ends).
    fn result_states(
        &mut self,
        exit: &Exit,
        key: &PlaceValue,
        rec: u32,
    ) -> Result<bool, CoreError> {
        let Value::Tuple(ty, fields) = self.force(&exit.tail, rec)? else {
            return Ok(false);
        };
        let ty = ty.get(self.cx, rec)?;
        let Value::TupleTy(closure, _) = self.force(&ty, rec)? else {
            return Ok(false);
        };
        let fields = fields.to_vec();
        let opened = open_telescope(self.cx, &closure, &fields, rec)?;
        let outer = closure.env.len();
        let places: Vec<Option<PlaceValue>> = fields
            .iter()
            .map(|field| match field {
                Value::Rigid(Head::Var(level), spine) if spine.is_empty() => {
                    Some(PlaceValue::Cell(*level))
                }
                _ => None,
            })
            .collect();
        // A variable past every local of the exit: a field's type that
        // changes when the twin field is replaced by it reads that field.
        let fresh = Value::var(exit.locals.depth());
        let depth = Lvl(exit.locals.depth().0.saturating_add(1));
        for (at, binder) in opened.iter().enumerate() {
            let Some(twin) = &binder.twin else {
                continue;
            };
            let Some(twin) = at_call(outer, twin, &places) else {
                continue;
            };
            let twin = self.resolve(&exit.locals, &twin, rec)?;
            if !twin.same_cell(key) {
                continue;
            }
            let mut other = fields.clone();
            if let Some(field) = other.get_mut(at) {
                *field = fresh.clone();
            }
            let reopened = open_telescope(self.cx, &closure, &other, rec)?;
            for (one, two) in opened.iter().zip(&reopened).skip(at.saturating_add(1)) {
                if !self.same(depth, &one.ty, &two.ty, rec)? {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    /// Whether a value mentions the writer at `level`, or lends its cell, as
    /// a field of a tuple or a constructor or an argument of a call.
    fn mentions(
        &mut self,
        locals: &Locals,
        value: &Value,
        level: Lvl,
        key: &PlaceValue,
        fuel: u32,
        rec: u32,
    ) -> Result<bool, CoreError> {
        if fuel == 0 {
            return Ok(false);
        }
        let fuel = fuel - 1;
        let parts: Vec<Value> = match self.force(value, rec)? {
            Value::Rigid(Head::Var(found), spine) if spine.is_empty() => return Ok(found == level),
            Value::Rigid(Head::Memory(operation), spine) if spine.is_empty() => {
                return Ok(match &*operation {
                    MemoryHead::Lend(_, place) => {
                        let place = self.resolve(locals, place, rec)?;
                        place.same_cell(key) || key.is_under(&place) || place.is_under(key)
                    }
                    _ => false,
                });
            }
            Value::Tuple(_, fields) => fields.to_vec(),
            Value::Ctor(_, args) => args.to_vec(),
            Value::Rigid(_, spine) | Value::Unfold(_, spine, _) => spine
                .iter()
                .flat_map(|elim| match elim {
                    Elim::App(args) => args.to_vec(),
                    _ => Vec::new(),
                })
                .collect(),
            _ => Vec::new(),
        };
        for part in &parts {
            if self.mentions(locals, part, level, key, fuel, rec)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The cells behind the pointers a function's result holds, as fields
    /// of tuples and constructors, at one exit: each is full, unless a twin
    /// field of the result states its content, and then that twin is the
    /// content the cell holds. `stated` are the cells stated so far.
    fn result_cells(
        &mut self,
        exit: &Exit,
        value: &Value,
        stated: &[PlaceValue],
        fuel: u32,
        rec: u32,
    ) -> Result<(), CoreError> {
        if fuel == 0 {
            return Ok(());
        }
        let fuel = fuel - 1;
        let (closure, fields) = match self.force(value, rec)? {
            Value::Tuple(ty, fields) => {
                let ty = ty.get(self.cx, rec)?;
                let Value::TupleTy(closure, _) = self.force(&ty, rec)? else {
                    return Ok(());
                };
                (closure, fields.to_vec())
            }
            Value::Ctor(id, args) => {
                let decl = *self.cx.signature().ctor(id).ok_or(CoreError::BadId)?;
                let params = self
                    .cx
                    .signature()
                    .type_con(decl.type_con)
                    .ok_or(CoreError::BadId)?
                    .params;
                let params = self.cx.store().telescope_len(params) as usize;
                let fields = self.cx.store().telescope_len(decl.fields) as usize;
                if args.len() != params.saturating_add(fields) {
                    return Ok(());
                }
                let mut env = Env::empty();
                for arg in args.iter().take(params) {
                    env = env.push(arg.clone());
                }
                let closure = Closure {
                    env,
                    telescope: decl.fields,
                    body: TermId::new(0),
                };
                (closure, args.iter().skip(params).cloned().collect())
            }
            Value::Rigid(Head::Var(level), spine) if spine.is_empty() => {
                return self.pointer_leaves(exit, level, stated, rec);
            }
            _ => return Ok(()),
        };
        let opened = open_telescope(self.cx, &closure, &fields, rec)?;
        let outer = closure.env.len();
        let places: Vec<Option<PlaceValue>> = fields
            .iter()
            .map(|field| match field {
                Value::Rigid(Head::Var(level), spine) if spine.is_empty() => {
                    Some(PlaceValue::Cell(*level))
                }
                _ => None,
            })
            .collect();
        let mut stated = stated.to_vec();
        let depth = Lvl(exit.locals.depth().0.saturating_add(1));
        for (binder, field) in opened.iter().zip(&fields) {
            let Some(key) = &binder.twin else {
                continue;
            };
            let Some(key) = at_call(outer, key, &places) else {
                continue;
            };
            let key = self.resolve(&exit.locals, &key, rec)?;
            let expected = match self.known(&exit.locals, &exit.ops, &key, rec)? {
                Now::Is(Left::Content(content), _) => Some(content),
                Now::Untouched | Now::Lost => self.stuck_content(&exit.locals, &key, rec)?,
                Now::Is(..) => None,
            };
            let matched = match expected {
                Some(expected) => self.same(depth, field, &expected, rec)?,
                None => false,
            };
            if !matched {
                self.not_followed_at(exit.origin);
            }
            stated.push(key);
        }
        for (binder, field) in opened.iter().zip(&fields) {
            if binder.twin.is_some()
                || class_at(self.cx, &exit.locals, binder.written, &binder.ty)? == Class::Zero
            {
                continue;
            }
            self.result_cells(exit, field, &stated, fuel, rec)?;
        }
        Ok(())
    }

    /// A pointer that leaves the function: the cell behind it is full,
    /// unless it is stated.
    fn pointer_leaves(
        &mut self,
        exit: &Exit,
        level: Lvl,
        stated: &[PlaceValue],
        rec: u32,
    ) -> Result<(), CoreError> {
        let Some(ty) = exit.locals.ty(level).cloned() else {
            return Ok(());
        };
        if !self.leaves_full(&ty, rec)? {
            return Ok(());
        }
        let key = PlaceValue::Val(Rc::new(PlaceValue::Cell(level)));
        let key = self.resolve(&exit.locals, &key, rec)?;
        if stated.iter().any(|done| done.same_cell(&key)) {
            return Ok(());
        }
        let mut locals = exit.locals.clone();
        let now = self.known(&locals, &exit.ops, &key, rec)?;
        if self.fill_now(&mut locals, &exit.ops, &key, &now, rec)? != Fill::Full {
            let error = CheckError::new(exit.origin, CheckCode::CellNotFull)
                .with("cell", self.key_datum(&key))
                .note(LEAVES_FULL);
            self.errors.push(error);
        }
        Ok(())
    }

    /// The states of a loop that carry a cell as its value: a binder that
    /// is the twin of a cell and has the type of what the cell holds, not
    /// `Content` of it, stands for `.Init` of its value, so the cell is full
    /// at every turn by its shape (`lang.md` 2.14). An array's cells are no
    /// one value: such a state of an array is malformed.
    fn held_states(
        &mut self,
        telescope: crate::ids::TelescopeId,
        states: u32,
        rec: u32,
    ) -> Result<(), CoreError> {
        let count = self.cx.store().telescope_len(telescope);
        for position in 0..count {
            let level = Lvl(states.saturating_add(position));
            let Some(key) = self
                .twins
                .iter()
                .rev()
                .find(|twin| twin.level == level)
                .map(|twin| twin.key.clone())
            else {
                continue;
            };
            let ty = self.locals.ty(level).cloned().ok_or(CoreError::BadId)?;
            if self.content_elem(&ty, rec)?.is_some() {
                continue;
            }
            if self.is_array_type(&ty, rec)? {
                return Err(CoreError::Malformed);
            }
            self.held.insert(level.0);
            if let Some(frame) = self.frames.last_mut() {
                frame.carried.push(Carried {
                    key,
                    state: position as usize,
                });
            }
        }
        Ok(())
    }

    /// Whether a type is an array or a list: the content of its cell is a
    /// list of contents, never `.Init` of one value.
    fn is_array_type(&self, ty: &Value, rec: u32) -> Result<bool, CoreError> {
        let builtins = *self.cx.signature().builtins();
        let forced = self.force(ty, rec)?;
        if let Some(array) = builtins.array
            && global_args(&forced, array).is_some()
        {
            return Ok(true);
        }
        Ok(matches!(forced, Value::TypeCon(id, _) if Some(id) == builtins.list))
    }

    /// At a loop's entry or at a `self`: each cell the loop carries as a
    /// value is full, and holds the value given for its state.
    fn carries(&mut self, frame: &Frame, given: &Given, rec: u32) -> Result<(), CoreError> {
        let exit = &given.exit;
        for carried in &frame.carried {
            let Some(key) = at_call(frame.states, &carried.key, &given.places) else {
                self.not_followed_at(given.origin);
                continue;
            };
            let key = self.resolve(&exit.locals, &key, rec)?;
            let arg = given
                .values
                .get(carried.state)
                .cloned()
                .ok_or(CoreError::Arity)?;
            let mut locals = exit.locals.clone();
            let now = self.known(&locals, &exit.ops, &key, rec)?;
            let fill = self.fill_now(&mut locals, &exit.ops, &key, &now, rec)?;
            if fill != Fill::Full {
                let error = CheckError::new(given.origin, CheckCode::CellNotFull)
                    .with("cell", self.key_datum(&key))
                    .note(CARRIED_FULL);
                self.errors.push(error);
                continue;
            }
            if !self.holds_value(&locals, &now, &key, &arg, rec)? {
                self.not_followed_at(given.origin);
            }
        }
        self.pointer_states(frame, given, rec)
    }

    /// At a loop's entry or at a `self`: the cell behind a pointer given to
    /// a state is full, unless a twin state of the loop holds its content.
    /// The turn reads a cell no twin speaks of as full, as a function reads
    /// its parameters' (`lang.md` 2.10, 2.14).
    fn pointer_states(&mut self, frame: &Frame, given: &Given, rec: u32) -> Result<(), CoreError> {
        let closure = Closure {
            env: frame.entry.clone(),
            telescope: frame.telescope,
            body: TermId::new(0),
        };
        let opened = open_telescope(self.cx, &closure, &given.values, rec)?;
        let exit = &given.exit;
        for (at, binder) in opened.iter().enumerate() {
            if binder.twin.is_some()
                || class_at(self.cx, &exit.locals, binder.written, &binder.ty)? == Class::Zero
                || !self.leaves_full(&binder.ty, rec)?
            {
                continue;
            }
            let level = frame
                .states
                .saturating_add(u32::try_from(at).unwrap_or(u32::MAX));
            let twinned = opened.iter().any(|other| match &other.twin {
                Some(PlaceValue::Val(pointer)) => {
                    matches!(&**pointer, PlaceValue::Cell(found) if found.0 == level)
                }
                _ => false,
            });
            if twinned {
                continue;
            }
            // A pointer a call made names no cell a twin speaks of yet.
            let Some(Some(root)) = given.places.get(at) else {
                continue;
            };
            let key = PlaceValue::Val(Rc::new(root.clone()));
            let key = self.resolve(&exit.locals, &key, rec)?;
            let mut locals = exit.locals.clone();
            let now = self.known(&locals, &exit.ops, &key, rec)?;
            if self.fill_now(&mut locals, &exit.ops, &key, &now, rec)? != Fill::Full {
                let error = CheckError::new(given.origin, CheckCode::CellNotFull)
                    .with("cell", self.key_datum(&key))
                    .note(STATE_FULL);
                self.errors.push(error);
            }
        }
        Ok(())
    }

    /// A pointer stored where no twin follows it, in a cell or in a
    /// constructor's field that nothing states the content behind: its cell
    /// is full, as what reads the pointer back reads it (`lang.md` 2.10). A
    /// pointer a call made names no cell a twin speaks of yet.
    fn stored_full(&mut self, value: TermId, ops: &[Op], rec: u32) -> Result<(), CoreError> {
        let Value::Rigid(Head::Var(level), spine) = self.eval(value, rec)? else {
            return Ok(());
        };
        if !spine.is_empty() {
            return Ok(());
        }
        let key = PlaceValue::Val(Rc::new(PlaceValue::Cell(level)));
        let mut locals = self.locals.clone();
        let key = self.resolve(&locals, &key, rec)?;
        let now = self.known(&locals, ops, &key, rec)?;
        if self.fill_now(&mut locals, ops, &key, &now, rec)? != Fill::Full {
            let origin = self.origin_of(value);
            let error = CheckError::new(origin, CheckCode::CellNotFull)
                .with("cell", self.key_datum(&key))
                .note(STORED_FULL);
            self.errors.push(error);
        }
        Ok(())
    }

    /// Whether a type is a pointer whose cell a reader reads as full when no
    /// twin speaks of it: not static memory, whose content is never known,
    /// and not the stack, whose address never leaves its block.
    fn leaves_full(&self, ty: &Value, rec: u32) -> Result<bool, CoreError> {
        let builtins = *self.cx.signature().builtins();
        let Some(ptr) = builtins.ptr else {
            return Ok(false);
        };
        let Some(args) = global_args(&self.force(ty, rec)?, ptr) else {
            return Ok(false);
        };
        if let Some(region) = args.get(1) {
            let region = self.force(region, rec)?;
            for id in [builtins.static_region, builtins.stack]
                .into_iter()
                .flatten()
            {
                if global_args(&region, id).is_some() {
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// Whether a full cell holds the value: its content is `.Init` of it,
    /// itself or as a hypothesis states it, or the value is an erased read
    /// of the cell now.
    fn holds_value(
        &mut self,
        locals: &Locals,
        now: &Now,
        key: &PlaceValue,
        value: &Value,
        rec: u32,
    ) -> Result<bool, CoreError> {
        let depth = Lvl(locals.depth().0.saturating_add(1));
        if let Now::Is(Left::Content(content), _) = now {
            let mut forms = vec![content.clone()];
            forms.extend(self.stated_as(locals, content, rec)?);
            for form in &forms {
                if let Some(inside) = self.full_of(form, rec)?
                    && self.same(depth, &inside, value, rec)?
                {
                    return Ok(true);
                }
            }
        }
        if let Value::Rigid(Head::Memory(operation), spine) = self.force(value, rec)?
            && spine.is_empty()
            && let MemoryHead::Read(place) | MemoryHead::ReadAt(place, _) = &*operation
        {
            let place = self.resolve(locals, place, rec)?;
            return Ok(place.same_cell(key));
        }
        Ok(false)
    }

    /// Whether the content now of a cell is full: every cell of an array
    /// `.Uninit` is empty. A parameter's twin still as it was on entry, which
    /// no hypothesis states, is full (`lang.md` 2.10: full on entry, unless
    /// a parameter states its content).
    fn fill_now(
        &mut self,
        locals: &mut Locals,
        ops: &[Op],
        key: &PlaceValue,
        now: &Now,
        rec: u32,
    ) -> Result<Fill, CoreError> {
        let Now::Is(Left::Content(content), _) = now else {
            return self.decide_now(locals, now, rec);
        };
        if self.all_empty(content, rec)? {
            return Ok(Fill::Empty);
        }
        let fill = self.decide(locals, content, rec)?;
        if fill != Fill::Unknown || ops.iter().any(|op| op.key.same_cell(key)) {
            return Ok(fill);
        }
        let on_entry = match locals.env().twin_at(key) {
            Some((level, _)) => self.entry.contains(&level.0),
            None => false,
        };
        if on_entry && self.stated_as(locals, content, rec)?.is_empty() {
            return Ok(Fill::Full);
        }
        Ok(fill)
    }

    /// At a `self`, every cell from outside the loop that a turn changed is
    /// carried to the next turn: by a state of the loop, as a twin or as a
    /// value, or it holds again what it held at the entry. Otherwise the next
    /// turn would read the content of the entry (`lang.md` 2.14).
    fn turn_keeps(&mut self, frame: &Frame, exit: &Exit, rec: u32) -> Result<(), CoreError> {
        let outer = |key: &PlaceValue| match root_level(key) {
            Some(root) => root.0 < frame.states,
            None => true,
        };
        let mut keys: Vec<PlaceValue> = Vec::new();
        for twin in exit.twins.iter().rev() {
            if twin.level.0 >= frame.states
                && outer(&twin.key)
                && !keys.iter().any(|key| key.same_cell(&twin.key))
            {
                keys.push(twin.key.clone());
            }
        }
        for op in &exit.ops {
            if outer(&op.key) && !keys.iter().any(|key| key.same_cell(&op.key)) {
                keys.push(op.key.clone());
            }
        }
        let depth = Lvl(exit.locals.depth().0.saturating_add(1));
        for key in keys {
            let as_state = exit.twins.iter().any(|twin| {
                twin.level.0 >= frame.states
                    && twin.level.0 < frame.self_level.0
                    && (twin.key.same_cell(&key) || twin.key.is_under(&key))
            });
            let as_value = frame
                .carried
                .iter()
                .any(|carried| carried.key.same_cell(&key) || carried.key.is_under(&key));
            if as_state || as_value {
                continue;
            }
            let now = self.known(&exit.locals, &exit.ops, &key, rec)?;
            let before = frame.entry.twin(&key).cloned();
            let kept = match (&now, before) {
                (Now::Is(Left::Content(content), _), Some(before)) => {
                    self.same(depth, content, &before, rec)?
                }
                (Now::Untouched, None) => true,
                _ => false,
            };
            if !kept {
                let error = CheckError::new(exit.origin, CheckCode::NotBuiltYet)
                    .with("what", Datum::Text(NOT_CARRIED))
                    .with("cell", self.key_datum(&key));
                self.errors.push(error);
            }
        }
        Ok(())
    }

    /// A function made where it stands, a lambda or a local function: its
    /// body is a frame of its own, whose parameters die at its `}`.
    fn function(
        &mut self,
        telescope: crate::ids::TelescopeId,
        body: TermId,
        fix: Option<FixData>,
        rec: u32,
    ) -> Result<(), CoreError> {
        let frames = self.frames.len();
        let here = self.locals.len();
        let walked = match fix {
            Some(data) => self.fix_body(&data, None, rec).map(|_| ()),
            None => self.open(telescope, true, rec).and_then(|()| {
                let exits = self.go(body, here, Vec::new(), rec)?;
                let count = self.cx.store().telescope_len(telescope) as usize;
                self.leaves(here, count, &exits, rec)
            }),
        };
        self.frames.truncate(frames);
        self.shrink(here);
        walked
    }

    /// Binds the parameters of a function or a loop. The twins of a
    /// function's parameters are their contents on entry: a cell behind
    /// them that no twin speaks of is full (`lang.md` 2.10). A loop's state
    /// holds what the turn before left, which no fact knows.
    fn open(
        &mut self,
        telescope: crate::ids::TelescopeId,
        entry: bool,
        rec: u32,
    ) -> Result<(), CoreError> {
        let binders = self
            .cx
            .store()
            .telescope(telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        for binder in binders {
            let ty = self.eval(binder.ty, rec)?;
            let level = self.depth();
            self.push_bound(ty, binder.twin_of, binder.name, rec)?;
            if entry && binder.twin_of.is_some() {
                self.entry.insert(level.0);
            }
        }
        Ok(())
    }

    /// The loop or the local function a call names, when its name is in
    /// scope.
    fn frame_called(&self, fun: TermId) -> Result<Option<Frame>, CoreError> {
        let Some(Term::Var(ix)) = self.cx.store().term(fun) else {
            return Ok(None);
        };
        let Some(level) = Lvl::of_index(self.depth(), ix) else {
            return Err(CoreError::BadId);
        };
        Ok(self
            .frames
            .iter()
            .rev()
            .find(|frame| frame.self_level == level)
            .cloned())
    }

    /// The arguments of a call of a loop or a local function by its name: a
    /// twin it carries is the content its cell holds now, and no state holds
    /// a `Ptr(T, stack)` of this turn.
    fn passes_on(
        &mut self,
        frame: &Frame,
        args: &[TermId],
        exit: &Exit,
        origin: Origin,
        rec: u32,
    ) -> Result<(), CoreError> {
        let closure = Closure {
            env: frame.entry.clone(),
            telescope: frame.telescope,
            body: TermId::new(0),
        };
        let held = frame.kind == FixKind::Loop;
        self.twin_arguments(&closure, args, exit, held, rec)?;
        if frame.kind == FixKind::Function {
            for arg in args {
                let ty = type_of_at(self.cx, self.levels, &mut self.locals, *arg, rec)?;
                if class_at(self.cx, &self.locals, Written::None, &ty)? != Class::Zero
                    && self.holds_stack(&ty, STACK_FUEL, rec)?
                {
                    self.stack_error(origin, "a tail call");
                }
            }
        }
        Ok(())
    }

    /// The twin arguments of a call: each is the content the cell its key
    /// names holds in the caller, read through the argument that gives that
    /// cell (`lang.md` 2.10).
    fn twin_arguments(
        &mut self,
        closure: &Closure,
        args: &[TermId],
        exit: &Exit,
        held: bool,
        rec: u32,
    ) -> Result<(), CoreError> {
        let binders = self
            .cx
            .store()
            .telescope(closure.telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        if binders.iter().all(|binder| binder.twin_of.is_none()) {
            return Ok(());
        }
        if binders.len() != args.len() {
            return Err(CoreError::Arity);
        }
        let mut values = Vec::with_capacity(args.len());
        for arg in args {
            values.push(self.eval(*arg, rec)?);
        }
        let opened = open_telescope(self.cx, closure, &values, rec)?;
        let outer = closure.env.len();
        let locals = exit.locals.clone();
        let depth = Lvl(locals.depth().0.saturating_add(1));
        for (at, binder) in opened.iter().enumerate() {
            let Some(key) = &binder.twin else {
                continue;
            };
            // A state that carries a cell as its value is given the value,
            // not the content: the loop's entry and its `self` check that the
            // cell holds it (`lang.md` 2.14). No other binder is such a twin.
            if self.content_elem(&binder.ty, rec)?.is_none() {
                if held {
                    continue;
                }
                return Err(CoreError::Malformed);
            }
            // A key rooted at a parameter given a lend is the cell that lend
            // names in the caller already (`lang.md` 4.6).
            let through_lend = binders
                .get(at)
                .and_then(|written| written.twin_of)
                .and_then(|place| self.lent_root(place, at, args));
            // A key rooted at an earlier parameter is the cell the argument
            // given for it names in the caller.
            let key = match root_level(key) {
                _ if through_lend.is_some() => key.clone(),
                Some(level) if level.0 >= outer => {
                    let position = (level.0 - outer) as usize;
                    let Some(arg) = args.get(position) else {
                        return Err(CoreError::Malformed);
                    };
                    match self.arg_place(*arg, rec)? {
                        Some(root) => with_root(key, root),
                        None => continue,
                    }
                }
                _ => key.clone(),
            };
            let key = self.resolve(&locals, &key, rec)?;
            let Some(actual) = values.get(at) else {
                return Err(CoreError::Arity);
            };
            let expected = match self.known(&locals, &exit.ops, &key, rec)? {
                Now::Is(Left::Content(content), _) => Some(content),
                Now::Untouched | Now::Lost => self.stuck_content(&locals, &key, rec)?,
                Now::Is(..) => None,
            };
            let Some(expected) = expected else {
                continue;
            };
            if !self.same(depth, actual, &expected, rec)? {
                // A twin argument the elaborator made from another cell.
                return Err(CoreError::Malformed);
            }
        }
        Ok(())
    }

    /// The argument a written twin place of a telescope stands on through a
    /// `Val`, when that argument is a lend: the place then names the cell the
    /// lend names.
    fn lent_root(&self, place: Place, at: usize, args: &[TermId]) -> Option<TermId> {
        let Place::Val(inner) = place else {
            return None;
        };
        let Some(Place::Cell(ix)) = self.cx.store().place(inner) else {
            return None;
        };
        let position = at.checked_sub((ix.0 as usize).saturating_add(1))?;
        let arg = *args.get(position)?;
        matches!(self.cx.store().term(arg), Some(Term::Lend(..))).then_some(arg)
    }

    /// The cell an argument names in the caller: a variable's own cell, or
    /// the place a read reads.
    fn arg_place(&mut self, arg: TermId, rec: u32) -> Result<Option<PlaceValue>, CoreError> {
        Ok(match self.cx.store().term(arg).ok_or(CoreError::BadId)? {
            Term::Var(ix) => Lvl::of_index(self.depth(), ix).map(PlaceValue::Cell),
            Term::Read(place) => Some(eval_place(self.cx, self.locals.env(), place, rec)?),
            _ => None,
        })
    }

    // ---- what runs --------------------------------------------------------

    /// Walks a term that runs and is no block: every read and write in it, in
    /// order, with the operations it runs added to `ops`.
    fn runs(&mut self, term: TermId, ops: &mut Vec<Op>, rec: u32) -> Result<(), CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let node = self.cx.store().term(term).ok_or(CoreError::BadId)?;
        match node {
            Term::Var(ix) => {
                let level = Lvl::of_index(self.depth(), ix).ok_or(CoreError::BadId)?;
                let cell = PlaceValue::Cell(level);
                // A variable whose cell has a twin is read out of its cell.
                if self.locals.env().twin(&cell).is_some() {
                    self.read(term, cell, None, ops, next)?;
                }
            }
            Term::Read(place) => {
                let cell = eval_place(self.cx, self.locals.env(), place, next)?;
                self.read(term, cell, Some(place), ops, next)?;
            }
            Term::Write(place, value) => {
                self.runs(value, ops, next)?;
                self.write(term, place, value, ops, next)?;
            }
            Term::App(fun, args) => {
                let args = self.cx.store().terms(args).to_vec();
                self.app(term, fun, &args, ops, next)?;
            }
            Term::Tuple(ty, fields) => {
                let fields = self.cx.store().terms(fields).to_vec();
                let ty = self.eval(ty, next)?;
                let Value::TupleTy(closure, _) = self.force(&ty, next)? else {
                    return Err(CoreError::Malformed);
                };
                let mut values = Vec::with_capacity(fields.len());
                for field in &fields {
                    values.push(self.eval(*field, next)?);
                }
                let opened = open_telescope(self.cx, &closure, &values, next)?;
                for (field, binder) in fields.iter().zip(opened) {
                    if class_at(self.cx, &self.locals, binder.written, &binder.ty)? != Class::Zero {
                        self.runs(*field, ops, next)?;
                    }
                }
            }
            Term::List(_, items) => {
                for item in self.cx.store().terms(items).to_vec() {
                    self.runs(item, ops, next)?;
                }
            }
            Term::Repeat(_, item, _) => self.runs(item, ops, next)?,
            Term::Proj(base, ..) => self.runs(base, ops, next)?,
            Term::Let(_) | Term::Match(_) => {
                let here = self.locals.len();
                let exits = self.go(term, here, Vec::new(), next)?;
                self.hand_on(&exits, here, ops, next)?;
            }
            Term::Lam(telescope, body) => self.function(telescope, body, None, next)?,
            Term::Fix(id) => {
                let data = self.cx.store().fix_data(id).ok_or(CoreError::BadId)?;
                if data.kind == FixKind::Loop {
                    self.loop_inside(term, term, &[], ops, next)?;
                } else {
                    self.function(data.telescope, data.body, Some(data), next)?;
                }
            }
            // A lend, a key, a literal, a type or a name runs no read or
            // write of a cell here.
            _ => {}
        }
        Ok(())
    }

    /// A call: its arguments that run, in order, then the twins it is given.
    fn app(
        &mut self,
        term: TermId,
        fun: TermId,
        args: &[TermId],
        ops: &mut Vec<Op>,
        rec: u32,
    ) -> Result<(), CoreError> {
        let head = self.cx.store().term(fun).ok_or(CoreError::BadId)?;
        match head {
            Term::Fix(id) => {
                let data = self.cx.store().fix_data(id).ok_or(CoreError::BadId)?;
                if data.kind == FixKind::Loop {
                    return self.loop_inside(term, fun, args, ops, rec);
                }
            }
            Term::Lam(telescope, body) => return self.applied(telescope, body, args, ops, rec),
            _ => {}
        }
        if args.is_empty() {
            return Ok(());
        }
        let fun_ty = type_of_at(self.cx, self.levels, &mut self.locals, fun, rec)?;
        let Value::Pi(closure, _) = self.force(&fun_ty, rec)? else {
            return Err(CoreError::Malformed);
        };
        let mut values = Vec::with_capacity(args.len());
        for arg in args {
            values.push(self.eval(*arg, rec)?);
        }
        let opened = open_telescope(self.cx, &closure, &values, rec)?;
        let is_ctor = matches!(head, Term::Ctor(_));
        let outer = closure.env.len();
        for (at, (arg, binder)) in args.iter().zip(&opened).enumerate() {
            if class_at(self.cx, &self.locals, binder.written, &binder.ty)? == Class::Zero {
                continue;
            }
            self.runs(*arg, ops, rec)?;
            if is_ctor && self.holds_stack(&binder.ty, STACK_FUEL, rec)? {
                let origin = self.origin_of(*arg);
                self.stack_error(origin, "a constructor field");
            }
            // A field that holds a pointer and that no later field states
            // the content behind: what reads the pointer back out of the
            // value reads its cell as full.
            let field = outer.saturating_add(u32::try_from(at).unwrap_or(u32::MAX));
            let stated = opened.iter().skip(at.saturating_add(1)).any(|later| {
                later
                    .twin
                    .as_ref()
                    .is_some_and(|twin| root_level(twin) == Some(Lvl(field)))
            });
            if is_ctor && !stated && self.leaves_full(&binder.ty, rec)? {
                self.stored_full(*arg, ops, rec)?;
            }
        }
        match head {
            Term::Fix(_) | Term::Var(_) | Term::Global(_) => {
                let exit = self.here(Value::var(self.depth()), ops.clone());
                let held = self
                    .frame_called(fun)?
                    .is_some_and(|frame| frame.kind == FixKind::Loop);
                self.twin_arguments(&closure, args, &exit, held, rec)?;
            }
            _ => {}
        }
        if !is_ctor {
            self.out_twins(term, &closure, args, ops, rec)?;
        }
        Ok(())
    }

    /// What a call leaves in the cells it lends to writers: each out twin
    /// at the head of its result is the content of the cell its argument
    /// lends, from here on (`lang.md` 2.3 and 4.6).
    fn out_twins(
        &mut self,
        term: TermId,
        closure: &Closure,
        args: &[TermId],
        ops: &mut Vec<Op>,
        rec: u32,
    ) -> Result<(), CoreError> {
        let Some(Term::TupleTy(fields, _)) = self.cx.store().term(closure.body) else {
            return Ok(());
        };
        let fields = self
            .cx
            .store()
            .telescope(fields)
            .ok_or(CoreError::BadId)?
            .to_vec();
        if fields.first().and_then(|field| field.twin_of).is_none() {
            return Ok(());
        }
        let params = self
            .cx
            .store()
            .telescope(closure.telescope)
            .ok_or(CoreError::BadId)?
            .len();
        let mut values = Vec::with_capacity(args.len());
        for arg in args {
            values.push(self.eval(*arg, rec)?);
        }
        let mut env =
            crate::eval::bind_telescope(self.cx, &closure.env, closure.telescope, &values, rec)?;
        let result = self.eval(term, rec)?;
        let origin = self.origin_of(term);
        let builtins = *self.cx.signature().builtins();
        for (at, field) in fields.iter().enumerate() {
            let at_u32 = u32::try_from(at).map_err(|_| CoreError::Malformed)?;
            let content = crate::eval::project_at(self.cx, result.clone(), at_u32, Name(0), rec)?;
            let lent = match field.twin_of {
                Some(Place::Val(cell)) => match self.cx.store().place(cell) {
                    Some(Place::Cell(ix)) => (ix.0 as usize)
                        .checked_sub(at)
                        .and_then(|back| params.checked_sub(back.saturating_add(1)))
                        .and_then(|param| args.get(param).copied()),
                    _ => None,
                },
                _ => None,
            };
            if let Some(arg) = lent
                && let Some(Term::Lend(_, place)) = self.cx.store().term(arg)
            {
                let key = eval_place(self.cx, self.locals.env(), place, rec)?;
                let key = self.resolve(&self.locals, &key, rec)?;
                let ty = eval_at(self.cx, &env, field.ty, rec)?;
                // The type the cell holds: `U` of `Content(U)`, or of
                // `List(Content(U))` for an array.
                let held = match force_at(self.cx, ty, rec)? {
                    Value::TypeCon(id, args) if Some(id) == builtins.list => match args.first() {
                        Some(item) => match force_at(self.cx, item.clone(), rec)? {
                            Value::TypeCon(_, inner) => inner.first().cloned(),
                            _ => None,
                        },
                        None => None,
                    },
                    Value::TypeCon(id, args) if Some(id) == builtins.content => {
                        args.first().cloned()
                    }
                    _ => None,
                };
                let Some(held) = held else {
                    return Err(CoreError::Malformed);
                };
                ops.push(Op {
                    key,
                    left: Left::Content(content.clone()),
                    ty: held,
                    origin,
                });
            }
            env = env.push(content);
        }
        Ok(())
    }

    /// A loop inside an expression: the elaborator binds one that changes a
    /// cell in front of its statement, so this one changes none.
    fn loop_inside(
        &mut self,
        term: TermId,
        fun: TermId,
        args: &[TermId],
        ops: &mut Vec<Op>,
        rec: u32,
    ) -> Result<(), CoreError> {
        let here = self.locals.len();
        let exits = self.run_loop(term, fun, args, rec)?;
        self.hand_on(&exits, here, ops, rec)
    }

    /// What a block, a `match` or a loop inside an expression changed in
    /// the cells around it: each change is an operation of the statement,
    /// whose twin is bound after it. Only a block with one exit leaves one
    /// content, so a change behind two exits is a term the elaborator does
    /// not make there.
    fn hand_on(
        &mut self,
        exits: &[Exit],
        start: usize,
        ops: &mut Vec<Op>,
        rec: u32,
    ) -> Result<(), CoreError> {
        let changes: Vec<Vec<PlaceValue>> = exits
            .iter()
            .map(|exit| changed(exit, Some(start)))
            .collect();
        if changes.iter().all(Vec::is_empty) {
            return Ok(());
        }
        let ([exit], [keys]) = (exits, changes.as_slice()) else {
            return Err(CoreError::Malformed);
        };
        let origin = self.standing;
        for key in keys {
            let Now::Is(left, ty) = self.known(&exit.locals, &exit.ops, key, rec)? else {
                return Err(CoreError::Malformed);
            };
            ops.push(Op {
                key: key.clone(),
                left,
                ty,
                origin,
            });
        }
        Ok(())
    }

    /// A lambda applied where it stands: its arguments run, then its body
    /// runs as a block that changes no cell outside it.
    fn applied(
        &mut self,
        telescope: crate::ids::TelescopeId,
        body: TermId,
        args: &[TermId],
        ops: &mut Vec<Op>,
        rec: u32,
    ) -> Result<(), CoreError> {
        for arg in args {
            self.runs(*arg, ops, rec)?;
        }
        let binders = self
            .cx
            .store()
            .telescope(telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        if binders.len() != args.len() {
            return Err(CoreError::Arity);
        }
        let env = self.locals.env().clone();
        let here = self.locals.len();
        let mut walked = Ok(());
        for (binder, arg) in binders.iter().zip(args) {
            let pushed = self.eval(binder.ty, rec).and_then(|ty| {
                let value = eval_at(self.cx, &env, *arg, rec)?;
                self.push_defined(ty, value, binder.twin_of, binder.name, rec)
            });
            if pushed.is_err() {
                walked = pushed;
                break;
            }
        }
        if walked.is_ok() {
            walked = self
                .go(body, here, Vec::new(), rec)
                .and_then(|exits| self.hand_on(&exits, here, ops, rec));
        }
        self.shrink(here);
        walked
    }

    /// A read that runs: the content has to be full; a read of a `1`
    /// content moves it out (`lang.md` 2.10).
    fn read(
        &mut self,
        term: TermId,
        cell: PlaceValue,
        place: Option<PlaceId>,
        ops: &mut Vec<Op>,
        rec: u32,
    ) -> Result<(), CoreError> {
        let origin = self.origin_of(term);
        let cell = self.resolve(&self.locals.clone(), &cell, rec)?;
        let mut locals = self.locals.clone();
        let (fill, emptied) = self.fullness(&mut locals, ops, &cell, rec)?;
        if fill != Fill::Full {
            let mut error = CheckError::new(origin, CheckCode::CellNotFull)
                .with("cell", Datum::Term(term))
                .note(NOT_FULL);
            if fill == Fill::Empty
                && let Some(at) = emptied.filter(|at| !at.is_checker())
            {
                error = error.at(at, "where it was emptied");
            }
            self.errors.push(error);
        }
        let ty = type_of_at(self.cx, self.levels, &mut self.locals, term, rec)?;
        if class_at(self.cx, &self.locals, Written::None, &ty)? != Class::One {
            return Ok(());
        }
        let builtins = *self.cx.signature().builtins();
        match &cell {
            PlaceValue::Index(array, index) => {
                let inner = match place.and_then(|id| self.cx.store().place(id)) {
                    Some(Place::Index(inner, _)) => Some(inner),
                    _ => None,
                };
                let Some((old, held)) = self.array_now(ops, array, inner, rec)? else {
                    return Ok(());
                };
                let at = self.nat_index(index)?;
                let empty = self.ctor(builtins.uninit, vec![held.clone()])?;
                let left = self.call(builtins.update, vec![held.clone(), old, at, empty])?;
                ops.push(Op {
                    key: (**array).clone(),
                    left: Left::Content(left),
                    ty: held,
                    origin,
                });
            }
            // A `1` field moved out of a record in memory is not made by
            // the elaborator; its record stays as it was here.
            PlaceValue::Proj(..) => {}
            _ => {
                let left = if matches!(self.force(&ty, rec)?, Value::Array(_)) {
                    Left::Emptied
                } else {
                    Left::Content(self.ctor(builtins.uninit, vec![ty.clone()])?)
                };
                ops.push(Op {
                    key: cell,
                    left,
                    ty,
                    origin,
                });
            }
        }
        Ok(())
    }

    /// A write that runs: over a full cell of class `1` it would drop what
    /// is there; into a field it keeps the others, so the record has to be
    /// full (`lang.md` 2.10).
    fn write(
        &mut self,
        term: TermId,
        place: PlaceId,
        value: TermId,
        ops: &mut Vec<Op>,
        rec: u32,
    ) -> Result<(), CoreError> {
        let origin = self.origin_of(term);
        let cell = eval_place(self.cx, self.locals.env(), place, rec)?;
        let cell = self.resolve(&self.locals.clone(), &cell, rec)?;
        let written = self.eval(value, rec)?;
        let written_ty = type_of_at(self.cx, self.levels, &mut self.locals, value, rec)?;
        if through_pointer(&cell) && self.holds_stack(&written_ty, STACK_FUEL, rec)? {
            self.stack_error(origin, "a cell behind a pointer");
        }
        if self.leaves_full(&written_ty, rec)? {
            self.stored_full(value, ops, rec)?;
        }
        let read = self.cx.store_mut().add(Term::Read(place), origin);
        let old_ty = type_of_at(self.cx, self.levels, &mut self.locals, read, rec)?;
        let old_class = class_at(self.cx, &self.locals, Written::None, &old_ty)?;
        let mut locals = self.locals.clone();
        let builtins = *self.cx.signature().builtins();
        match &cell {
            PlaceValue::Proj(record, field, _) => {
                let (fill, _) = self.fullness(&mut locals, ops, record, rec)?;
                if fill != Fill::Full {
                    self.errors.push(
                        CheckError::new(origin, CheckCode::CellNotFull)
                            .with("write", Datum::Term(term))
                            .note(WRITTEN_WHOLE),
                    );
                } else if old_class == Class::One {
                    self.errors.push(
                        CheckError::new(origin, CheckCode::CellNotFull)
                            .with("write", Datum::Term(term))
                            .note(WOULD_DROP),
                    );
                }
                let Some(Place::Proj(record_place, ..)) = self.cx.store().place(place) else {
                    return Err(CoreError::Malformed);
                };
                // A record in a cell of an array is written through the twin
                // of the whole array.
                if let PlaceValue::Index(array, index) = &**record {
                    let inner = match self.cx.store().place(record_place) {
                        Some(Place::Index(inner, _)) => Some(inner),
                        _ => None,
                    };
                    let Some((before, held)) = self.array_now(ops, array, inner, rec)? else {
                        return Err(CoreError::Malformed);
                    };
                    let at = self.nat_index(index)?;
                    let builtins = *self.cx.signature().builtins();
                    let cell = self.call(
                        builtins.content_at,
                        vec![held.clone(), before.clone(), at.clone()],
                    )?;
                    let old = self.init_value(&cell, rec)?;
                    ops.push(Op {
                        key: (**array).clone(),
                        left: Left::Field(Rc::new(FieldWrite {
                            record: record_place,
                            field: *field,
                            value: written,
                            old,
                            env: self.locals.env().clone(),
                            in_array: Some((before, at)),
                        })),
                        ty: held,
                        origin,
                    });
                    return Ok(());
                }
                let (old, held) = match self.known(&locals, ops, record, rec)? {
                    Now::Is(Left::Content(content), held) => {
                        (self.init_value(&content, rec)?, held)
                    }
                    Now::Is(_, held) => (None, held),
                    Now::Untouched | Now::Lost => {
                        let record_read = self.cx.store_mut().add(Term::Read(record_place), origin);
                        let held =
                            type_of_at(self.cx, self.levels, &mut self.locals, record_read, rec)?;
                        (None, held)
                    }
                };
                ops.push(Op {
                    key: (**record).clone(),
                    left: Left::Field(Rc::new(FieldWrite {
                        record: record_place,
                        field: *field,
                        value: written,
                        old,
                        env: self.locals.env().clone(),
                        in_array: None,
                    })),
                    ty: held,
                    origin,
                });
            }
            _ => {
                if old_class == Class::One {
                    let (fill, _) = self.fullness(&mut locals, ops, &cell, rec)?;
                    if fill != Fill::Empty {
                        self.errors.push(
                            CheckError::new(origin, CheckCode::CellNotFull)
                                .with("write", Datum::Term(term))
                                .note(WOULD_DROP),
                        );
                    }
                }
                match &cell {
                    PlaceValue::Index(array, index) => {
                        let inner = match self.cx.store().place(place) {
                            Some(Place::Index(inner, _)) => Some(inner),
                            _ => None,
                        };
                        let Some((old, held)) = self.array_now(ops, array, inner, rec)? else {
                            return Err(CoreError::Malformed);
                        };
                        let at = self.nat_index(index)?;
                        let full = self.ctor(builtins.init, vec![held.clone(), written])?;
                        let left = self.call(builtins.update, vec![held.clone(), old, at, full])?;
                        ops.push(Op {
                            key: (**array).clone(),
                            left: Left::Content(left),
                            ty: held,
                            origin,
                        });
                    }
                    _ => {
                        let left = match self.force(&written_ty, rec)? {
                            Value::Array(parts) => {
                                let item = parts.0.clone();
                                self.call(builtins.contents, vec![item, written])?
                            }
                            _ => self.ctor(builtins.init, vec![written_ty.clone(), written])?,
                        };
                        ops.push(Op {
                            key: cell,
                            left: Left::Content(left),
                            ty: written_ty,
                            origin,
                        });
                    }
                }
            }
        }
        Ok(())
    }

    // ---- what a cell holds ------------------------------------------------

    /// The place with a pointer moved from one local to another read as the
    /// first: both point to one cell. A lend is read as the cell it names.
    fn resolve(
        &self,
        locals: &Locals,
        place: &PlaceValue,
        rec: u32,
    ) -> Result<PlaceValue, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let rec = rec.saturating_add(1);
        let place = locals
            .env()
            .resolved(place)
            .unwrap_or_else(|| place.clone());
        Ok(match &place {
            PlaceValue::Val(inner) => {
                let inner = self.resolve(locals, inner, rec)?;
                let mut inner = inner;
                for _ in 0..MOVES {
                    let PlaceValue::Cell(level) = inner else {
                        break;
                    };
                    let Some(Value::Rigid(Head::Var(from), spine)) = locals.definition(level)
                    else {
                        break;
                    };
                    if !spine.is_empty() || *from == level {
                        break;
                    }
                    inner = PlaceValue::Cell(*from);
                }
                PlaceValue::Val(Rc::new(inner))
            }
            PlaceValue::Proj(inner, field, name) => {
                PlaceValue::Proj(Rc::new(self.resolve(locals, inner, rec)?), *field, *name)
            }
            PlaceValue::Index(inner, index) => {
                PlaceValue::Index(Rc::new(self.resolve(locals, inner, rec)?), index.clone())
            }
            _ => place,
        })
    }

    /// What the cell at the place holds now: an operation not bound again
    /// yet, else its innermost twin.
    fn known(
        &mut self,
        locals: &Locals,
        ops: &[Op],
        place: &PlaceValue,
        rec: u32,
    ) -> Result<Now, CoreError> {
        for op in ops.iter().rev() {
            if op.key.same_cell(place) {
                return Ok(Now::Is(op.left.clone(), op.ty.clone()));
            }
            if op.key.is_under(place) || place.holds(&op.key) || op.key.may_be(place) {
                return Ok(Now::Lost);
            }
        }
        let env = locals.env();
        match env.twin_at(place) {
            Some((level, content)) => {
                let content = content.clone();
                let twin_ty = locals.ty(level).cloned().ok_or(CoreError::BadId)?;
                if self.held.contains(&level.0) {
                    let init = self.cx.signature().builtins().init;
                    let init = self.ctor(init, vec![twin_ty.clone(), content])?;
                    return Ok(Now::Is(Left::Content(init), twin_ty));
                }
                let (held, _) = self
                    .content_elem(&twin_ty, rec)?
                    .ok_or(CoreError::Malformed)?;
                Ok(Now::Is(Left::Content(content), held))
            }
            None => match env.waited_on(place) {
                // A cell behind a parameter's twin still as it was on
                // entry is a cell reachable from the parameter: full.
                None => Ok(Now::Untouched),
                Some(level) if self.entry.contains(&level.0) => Ok(Now::Untouched),
                Some(_) => Ok(Now::Lost),
            },
        }
    }

    /// Whether the cell at the place is full, and where it was emptied when
    /// it is not: a field is full when its record is, and a cell of an array
    /// is read off the twin of the array.
    fn fullness(
        &mut self,
        locals: &mut Locals,
        ops: &[Op],
        place: &PlaceValue,
        rec: u32,
    ) -> Result<(Fill, Option<Origin>), CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        match place {
            PlaceValue::Proj(record, ..) => self.fullness(locals, ops, record, next),
            PlaceValue::Index(array, index) => {
                if let Now::Is(left, _) = self.known(locals, ops, place, next)? {
                    let fill = self.decide_left(locals, &left, next)?;
                    return Ok((fill, self.emptied_at(locals, ops, place)));
                }
                match self.known(locals, ops, array, next)? {
                    Now::Is(Left::Content(content), held) => {
                        let fill =
                            self.cell_of_array(locals, array, &content, &held, index, next)?;
                        Ok((fill, self.emptied_at(locals, ops, array)))
                    }
                    Now::Is(Left::Emptied, _) => Ok((Fill::Empty, None)),
                    Now::Is(Left::Field(_), _) => Ok((Fill::Unknown, None)),
                    Now::Untouched => Ok((Fill::Full, None)),
                    Now::Lost => Ok((Fill::Unknown, None)),
                }
            }
            _ => {
                let now = self.known(locals, ops, place, next)?;
                let fill = self.decide_now(locals, &now, next)?;
                Ok((fill, self.emptied_at(locals, ops, place)))
            }
        }
    }

    /// Where the content now of a cell was made.
    fn emptied_at(&self, locals: &Locals, ops: &[Op], place: &PlaceValue) -> Option<Origin> {
        if let Some(op) = ops.iter().rev().find(|op| op.key.same_cell(place)) {
            return Some(op.origin);
        }
        let (level, _) = locals.env().twin_at(place)?;
        self.made.get(&level.0).copied()
    }

    fn decide_now(&mut self, locals: &mut Locals, now: &Now, rec: u32) -> Result<Fill, CoreError> {
        match now {
            Now::Is(left, _) => self.decide_left(locals, left, rec),
            Now::Untouched => Ok(Fill::Full),
            Now::Lost => Ok(Fill::Unknown),
        }
    }

    fn decide_left(
        &mut self,
        locals: &mut Locals,
        left: &Left,
        rec: u32,
    ) -> Result<Fill, CoreError> {
        match left {
            Left::Content(content) => self.decide(locals, content, rec),
            Left::Emptied => Ok(Fill::Empty),
            Left::Field(_) => Ok(Fill::Full),
        }
    }

    /// Whether a content is full, by 3.2 over the facts in scope: it computes
    /// to a constructor of `Content`, a hypothesis in scope equates it to
    /// one, or the decision the driver hands over finds it full.
    fn decide(
        &mut self,
        locals: &mut Locals,
        content: &Value,
        rec: u32,
    ) -> Result<Fill, CoreError> {
        let builtins = *self.cx.signature().builtins();
        if let Some(fill) = self.shape_of(content, rec)? {
            return Ok(fill);
        }
        if let Some(fill) = self.settled_fill(locals.depth(), content, rec)? {
            return Ok(fill);
        }
        if let Some(fill) = self.updates_fill(locals, content, rec)?
            && fill != Fill::Unknown
        {
            return Ok(fill);
        }
        if let Some(eq) = builtins.eq {
            let depth = locals.depth();
            for at in 0..depth.0 {
                let Some(ty) = locals.ty(Lvl(at)).cloned() else {
                    continue;
                };
                let Value::TypeCon(id, args) = self.force(&ty, rec)? else {
                    continue;
                };
                let [_, one, other] = args.as_ref() else {
                    continue;
                };
                if id != eq {
                    continue;
                }
                for (side, far) in [(one, other), (other, one)] {
                    if let Some(fill) = self.shape_of(far, rec)?
                        && self.same(depth, side, content, rec)?
                    {
                        return Ok(fill);
                    }
                }
            }
        }
        if (self.full)(self.cx, self.levels, locals, content)? {
            return Ok(Fill::Full);
        }
        Ok(Fill::Unknown)
    }

    /// Whether cell `index` of an array whose content is `content` is full.
    /// The content is read as itself and as every form a hypothesis equates
    /// it to. The contents the cell held before, under the writes that
    /// `update`d them, only lend their lengths: each has the length the type
    /// of the array says (`lang.md` 2.10), and 3.2 reads that.
    fn cell_of_array(
        &mut self,
        locals: &Locals,
        array: &PlaceValue,
        content: &Value,
        held: &Value,
        index: &Value,
        rec: u32,
    ) -> Result<Fill, CoreError> {
        let builtins = *self.cx.signature().builtins();
        let at = self.nat_index(index)?;
        // The content now, and every form a hypothesis equates it to: each is
        // what the cell holds now.
        let scoped_now = locals.clone();
        let mut now = vec![content.clone()];
        now.extend(self.stated_as(&scoped_now, content, rec)?);
        // An index that runs is in bounds, checked where it runs, so a cell
        // of an array whose every cell is full, or every cell empty, is so.
        // A write at an index decided equal gives the cell; one at an index
        // decided apart leaves the cell as the content under it has it.
        for form in &now {
            if let Some(fill) = self.peeled(locals, form, &at, rec)? {
                return Ok(fill);
            }
        }
        // Every content the cell held has the length its type says: the
        // ones a write `update`d, and those a hypothesis equates them to.
        let mut held_before = Vec::new();
        let mut current = content.clone();
        for _ in 0..MOVES {
            match call_of(&current) {
                Some((id, args)) if Some(id) == builtins.update => {
                    let Some(base) = args.get(1) else {
                        break;
                    };
                    held_before.push(base.clone());
                    current = base.clone();
                }
                _ => break,
            }
        }
        let mut scoped = locals.clone();
        let depth = scoped.depth();
        let mut stated = Vec::new();
        for form in &held_before {
            stated.extend(self.stated_as(&scoped, form, rec)?);
        }
        held_before.extend(stated);
        for form in now.iter().chain(held_before.iter()) {
            self.length_fact(&mut scoped, depth, array, form, rec)?;
        }
        let mut fill = Fill::Unknown;
        for form in &now {
            let cell = self.call(
                builtins.content_at,
                vec![held.clone(), form.clone(), at.clone()],
            )?;
            fill = self.decide(&mut scoped, &cell, rec)?;
            if fill != Fill::Unknown {
                break;
            }
        }
        Ok(fill)
    }

    /// Whether cell `at` of an array content is full, read through the
    /// writes on top of it: `update` at the same index is the cell written,
    /// at an index decided apart it is the cell below. Under the writes, a
    /// content whose every cell is full or empty, itself or as a hypothesis
    /// states it, decides. `None` when no step decides.
    fn peeled(
        &mut self,
        locals: &Locals,
        content: &Value,
        at: &Value,
        rec: u32,
    ) -> Result<Option<Fill>, CoreError> {
        let builtins = *self.cx.signature().builtins();
        let depth = locals.depth();
        let mut current = content.clone();
        for _ in 0..MOVES {
            let Some((id, args)) = call_of(&current) else {
                break;
            };
            let [_, below, index, cell] = args.as_ref() else {
                break;
            };
            if Some(id) != builtins.update {
                break;
            }
            if self.decided_equal(locals, index, at, rec)? {
                let mut scoped = locals.clone();
                return match self.decide(&mut scoped, cell, rec)? {
                    Fill::Unknown => Ok(None),
                    fill => Ok(Some(fill)),
                };
            }
            if !decided_apart(self.cx, self.levels, locals, index, at, rec)? {
                return Ok(None);
            }
            current = below.clone();
        }
        let mut forms = vec![current.clone()];
        forms.extend(self.stated_as(locals, &current, rec)?);
        for form in &forms {
            match self.list_fill(form, rec)? {
                Some(Fill::Full) => return Ok(Some(Fill::Full)),
                Some(Fill::Empty) => return Ok(Some(Fill::Empty)),
                _ => {}
            }
            if let Some(fill) = self.settled_fill(depth, form, rec)? {
                return Ok(Some(fill));
            }
        }
        Ok(None)
    }

    /// Whether every cell of an array content made by writes is full, or
    /// every one empty: each write not hidden by a later one at an index
    /// decided equal gives its cell, and the content under the writes gives
    /// the rest (`lang.md` 2.10). `None` when the content is no write.
    fn updates_fill(
        &mut self,
        locals: &Locals,
        content: &Value,
        rec: u32,
    ) -> Result<Option<Fill>, CoreError> {
        let update = self.cx.signature().builtins().update;
        let mut covered: Vec<Value> = Vec::new();
        let mut fills = Vec::new();
        let mut current = content.clone();
        for _ in 0..MOVES {
            let Some((id, args)) = call_of(&current) else {
                break;
            };
            let [_, below, index, cell] = args.as_ref() else {
                break;
            };
            if Some(id) != update {
                break;
            }
            let mut hidden = false;
            for done in &covered {
                if self.decided_equal(locals, index, done, rec)? {
                    hidden = true;
                    break;
                }
            }
            if !hidden {
                let mut scoped = locals.clone();
                fills.push(self.decide(&mut scoped, cell, rec)?);
                covered.push(index.clone());
            }
            current = below.clone();
        }
        if covered.is_empty() {
            return Ok(None);
        }
        let mut scoped = locals.clone();
        fills.push(self.decide(&mut scoped, &current, rec)?);
        let first = fills.first().copied().unwrap_or(Fill::Unknown);
        Ok(Some(if fills.iter().all(|fill| *fill == first) {
            first
        } else {
            Fill::Unknown
        }))
    }

    /// Whether two indices are decided equal: they convert, or a hypothesis
    /// in scope equates them (`lang.md` 2.10, 3.1).
    fn decided_equal(
        &mut self,
        locals: &Locals,
        one: &Value,
        other: &Value,
        rec: u32,
    ) -> Result<bool, CoreError> {
        let depth = Lvl(locals.depth().0.saturating_add(1));
        if self.same(depth, one, other, rec)? {
            return Ok(true);
        }
        for form in self.stated_as(locals, one, rec)? {
            if self.same(depth, &form, other, rec)? {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether a content is one a statement of many exits left full at every
    /// exit, or empty at every exit. Each exit decided it where the content
    /// was known; after the statement it is stuck on the value the
    /// statement gives, and is the same stuck value here.
    fn settled_fill(
        &mut self,
        depth: Lvl,
        content: &Value,
        rec: u32,
    ) -> Result<Option<Fill>, CoreError> {
        for (level, settled, fill) in self.settled.clone() {
            if level.0 < depth.0 && self.same(depth, content, &settled, rec)? {
                return Ok(Some(fill));
            }
        }
        Ok(None)
    }

    /// The other side of every hypothesis in scope whose one side is the
    /// value.
    fn stated_as(
        &mut self,
        locals: &Locals,
        value: &Value,
        rec: u32,
    ) -> Result<Vec<Value>, CoreError> {
        let Some(eq) = self.cx.signature().builtins().eq else {
            return Ok(Vec::new());
        };
        let depth = locals.depth();
        let mut found = Vec::new();
        for at in 0..depth.0 {
            let Some(ty) = locals.ty(Lvl(at)).cloned() else {
                continue;
            };
            let Value::TypeCon(id, args) = self.force(&ty, rec)? else {
                continue;
            };
            let [_, one, other] = args.as_ref() else {
                continue;
            };
            if id != eq {
                continue;
            }
            if self.same(depth, one, value, rec)? {
                found.push(other.clone());
            } else if self.same(depth, other, value, rec)? {
                found.push(one.clone());
            }
        }
        Ok(found)
    }

    /// The one equation of an array taken on trust, `array_len` (`lang.md`
    /// 2.10): the content of the array at the place has the length its type
    /// says. It is bound in `locals` as one more hypothesis, for 3.2 to read.
    fn length_fact(
        &mut self,
        locals: &mut Locals,
        depth: Lvl,
        array: &PlaceValue,
        content: &Value,
        rec: u32,
    ) -> Result<(), CoreError> {
        let Some(array_len) = self.cx.signature().builtins().array_len else {
            return Ok(());
        };
        let place = quote_place(self.cx, depth, array, QuoteMode::Folded, rec)?;
        let read = self.cx.store_mut().add(Term::Read(place), Origin::CHECKER);
        let mut outer = locals.clone();
        outer.truncate(depth.0 as usize);
        let ty = type_of_at(self.cx, self.levels, &mut outer, read, rec)?;
        let Value::Array(parts) = self.force(&ty, rec)? else {
            return Ok(());
        };
        let (item, len) = (parts.0.clone(), parts.1.clone());
        let args = vec![item, len, content.clone()];
        let decl = *self
            .cx
            .signature()
            .global(array_len)
            .ok_or(CoreError::BadId)?;
        let law = eval_at(self.cx, &Env::empty(), decl.ty, rec)?;
        let Value::Pi(closure, _) = self.force(&law, rec)? else {
            return Ok(());
        };
        let fact = close_body(self.cx, &closure, &args, rec)?;
        let proof = apply(self.cx, global_value(self.cx, array_len)?, Args::from(args))?;
        locals.push_defined(fact.clone(), proof.clone());
        // The cells of some items have as many items as cells, which 3.1
        // reads as a fact about the items themselves.
        let builtins = *self.cx.signature().builtins();
        let (Some(nat), Some(eq)) = (builtins.nat, builtins.eq) else {
            return Ok(());
        };
        let Some((id, parts)) = call_of(content) else {
            return Ok(());
        };
        let [item, items] = parts.as_ref() else {
            return Ok(());
        };
        if Some(id) != builtins.contents {
            return Ok(());
        }
        let nat_ty = Value::TypeCon(nat, Args::from(Vec::new()));
        let content_ty = match builtins.content {
            Some(content) => Value::TypeCon(content, Args::from(vec![item.clone()])),
            None => return Ok(()),
        };
        let cells_len = self.call(builtins.length, vec![content_ty, content.clone()])?;
        let items_len = self.call(builtins.length, vec![item.clone(), items.clone()])?;
        let same = self.call(builtins.length_contents, vec![item.clone(), items.clone()])?;
        let back = self.call(
            builtins.sym,
            vec![nat_ty.clone(), cells_len.clone(), items_len.clone(), same],
        )?;
        let len = parts_len(&fact).unwrap_or_else(|| Value::var(depth));
        let proof = self.call(
            builtins.trans,
            vec![
                nat_ty.clone(),
                items_len.clone(),
                cells_len,
                len.clone(),
                back,
                proof,
            ],
        )?;
        let fact = Value::TypeCon(eq, Args::from(vec![nat_ty, items_len, len]));
        locals.push_defined(fact, proof);
        Ok(())
    }

    /// Whether every cell of an array content is full or every cell empty,
    /// read off its shape: the list of full cells of some items, `replicate`
    /// of one content, or cells written out.
    fn list_fill(&self, list: &Value, rec: u32) -> Result<Option<Fill>, CoreError> {
        let builtins = *self.cx.signature().builtins();
        let (mut full, mut empty) = (false, false);
        let mut current = list.clone();
        for _ in 0..(1u32 << 16) {
            if let Some((id, args)) = call_of(&current) {
                if Some(id) == builtins.contents {
                    full = true;
                    break;
                }
                if Some(id) == builtins.replicate
                    && let [_, _, item] = args.as_ref()
                {
                    match self.constructor_of(item, rec)? {
                        Some(Fill::Full) => full = true,
                        Some(Fill::Empty) => empty = true,
                        _ => return Ok(None),
                    }
                    break;
                }
            }
            match self.force(&current, rec)? {
                Value::Ctor(id, _) if Some(id) == builtins.nil => break,
                Value::Ctor(id, args) if Some(id) == builtins.cons => {
                    let [_, head, tail] = args.as_ref() else {
                        return Ok(None);
                    };
                    match self.constructor_of(head, rec)? {
                        Some(Fill::Full) => full = true,
                        Some(Fill::Empty) => empty = true,
                        _ => return Ok(None),
                    }
                    current = tail.clone();
                }
                _ => return Ok(None),
            }
        }
        Ok(Some(match (full, empty) {
            (_, false) => Fill::Full,
            (false, true) => Fill::Empty,
            (true, true) => Fill::Unknown,
        }))
    }

    /// Whether a content is full or empty by its shape alone: a constructor
    /// of one cell, or the cells of an array.
    fn shape_of(&self, content: &Value, rec: u32) -> Result<Option<Fill>, CoreError> {
        if let Some(fill) = self.constructor_of(content, rec)? {
            return Ok(Some(fill));
        }
        self.list_fill(content, rec)
    }

    /// `Full` for `.Init(v)` and `Empty` for `.Uninit`, once forced.
    fn constructor_of(&self, content: &Value, rec: u32) -> Result<Option<Fill>, CoreError> {
        let builtins = self.cx.signature().builtins();
        Ok(match self.force(content, rec)? {
            Value::Ctor(id, _) if Some(id) == builtins.init => Some(Fill::Full),
            Value::Ctor(id, _) if Some(id) == builtins.uninit => Some(Fill::Empty),
            _ => None,
        })
    }

    /// The content of an array and the type of its items, now.
    fn array_now(
        &mut self,
        ops: &[Op],
        array: &PlaceValue,
        array_place: Option<PlaceId>,
        rec: u32,
    ) -> Result<Option<(Value, Value)>, CoreError> {
        let locals = self.locals.clone();
        match self.known(&locals, ops, array, rec)? {
            Now::Is(Left::Content(content), held) => Ok(Some((content, held))),
            Now::Untouched => {
                // The content of an array no twin speaks of is its `Val`,
                // stuck, as an erased read of it is.
                let Some(Place::Val(pointer)) =
                    array_place.and_then(|id| self.cx.store().place(id))
                else {
                    return Ok(None);
                };
                let term = self.cx.store_mut().add(Term::Val(pointer), Origin::CHECKER);
                let content = self.eval(term, rec)?;
                let ty = type_of_at(self.cx, self.levels, &mut self.locals, term, rec)?;
                Ok(self
                    .content_elem(&ty, rec)?
                    .map(|(held, _)| (content, held)))
            }
            _ => Ok(None),
        }
    }

    /// The content an erased read of a cell no twin speaks of gives: the
    /// stuck `Val` of the pointer it is behind.
    fn stuck_content(
        &mut self,
        locals: &Locals,
        key: &PlaceValue,
        rec: u32,
    ) -> Result<Option<Value>, CoreError> {
        let PlaceValue::Val(pointer) = key else {
            return Ok(None);
        };
        let PlaceValue::Cell(level) = &**pointer else {
            return Ok(None);
        };
        let Some(ix) = level.to_index(locals.depth()) else {
            return Ok(None);
        };
        let cell = self.cx.store_mut().add_place(Place::Cell(ix));
        let term = self.cx.store_mut().add(Term::Val(cell), Origin::CHECKER);
        Ok(Some(eval_at(self.cx, locals.env(), term, rec)?))
    }

    /// `U` of a twin of type `Content(U)`, or of `List(Content(U))` with
    /// `true`: the type the cell holds and whether it is an array.
    fn content_elem(&self, ty: &Value, rec: u32) -> Result<Option<(Value, bool)>, CoreError> {
        let builtins = self.cx.signature().builtins();
        let (Some(content), Some(list)) = (builtins.content, builtins.list) else {
            return Ok(None);
        };
        let Value::TypeCon(id, args) = self.force(ty, rec)? else {
            return Ok(None);
        };
        let [arg] = args.as_ref() else {
            return Ok(None);
        };
        if id == content {
            return Ok(Some((arg.clone(), false)));
        }
        if id != list {
            return Ok(None);
        }
        let Value::TypeCon(inner, items) = self.force(arg, rec)? else {
            return Ok(None);
        };
        match items.as_ref() {
            [held] if inner == content => Ok(Some((held.clone(), true))),
            _ => Ok(None),
        }
    }

    /// The class of what a twin of this type holds.
    fn twin_class(&self, locals: &Locals, twin_ty: &Value) -> Result<Class, CoreError> {
        match self.content_elem(twin_ty, 0)? {
            Some((held, _)) => class_at(self.cx, locals, Written::None, &held),
            None => Ok(Class::One),
        }
    }

    /// `nat(i)` of a `u64` index that runs.
    fn nat_index(&self, index: &Value) -> Result<Value, CoreError> {
        let builtins = self.cx.signature().builtins();
        match builtins.nat_of_u64 {
            Some(nat) => self.call(Some(nat), vec![index.clone()]),
            None => Ok(index.clone()),
        }
    }

    /// What a full content holds: `v` of `.Init(v)`, or the items of the
    /// full cells of an array.
    fn full_of(&self, content: &Value, rec: u32) -> Result<Option<Value>, CoreError> {
        if let Some((id, args)) = call_of(content)
            && Some(id) == self.cx.signature().builtins().contents
            && let [_, items] = args.as_ref()
        {
            return Ok(Some(items.clone()));
        }
        self.init_value(content, rec)
    }

    /// `v` of a content `.Init(v)`.
    fn init_value(&self, content: &Value, rec: u32) -> Result<Option<Value>, CoreError> {
        let init = self.cx.signature().builtins().init;
        Ok(match self.force(content, rec)? {
            Value::Ctor(id, args) if Some(id) == init => args.get(1).cloned(),
            _ => None,
        })
    }

    /// Whether a twin is the record a field write prescribes: `.Init` of the
    /// constructor with that field replaced and every other field as it was,
    /// read off the old record or by an erased read of the field.
    fn field_replaced(
        &mut self,
        depth: Lvl,
        actual: &Value,
        write: &FieldWrite,
        rec: u32,
    ) -> Result<bool, CoreError> {
        let Some((before, at)) = &write.in_array else {
            return self.record_replaced(depth, actual, write, rec);
        };
        let update = self.cx.signature().builtins().update;
        let Some((id, args)) = call_of(actual) else {
            return Ok(false);
        };
        let [_, content, index, cell] = args.as_ref() else {
            return Ok(false);
        };
        if Some(id) != update
            || !self.same(depth, index, at, rec)?
            || !self.same_now(depth, content, before, &write.env, rec)?
        {
            return Ok(false);
        }
        self.record_replaced(depth, cell, write, rec)
    }

    /// Whether two contents are one, or are one once each is read again in
    /// `env`. A twin written out anew holds the erased reads of the fields it
    /// keeps as they stand where it is bound, where the twin in scope holds
    /// them as they stood when it was bound: a stuck read waits on the twin
    /// of its time (`lang.md` 2.10). Read again in one scope, the two are
    /// the same reads. This is coarser than the time of each read, and never
    /// makes a read full that is not.
    fn same_now(
        &mut self,
        depth: Lvl,
        one: &Value,
        other: &Value,
        env: &Env,
        rec: u32,
    ) -> Result<bool, CoreError> {
        if self.same(depth, one, other, rec)? {
            return Ok(true);
        }
        let here = Lvl(env.len());
        let (Ok(one), Ok(other)) = (
            quote_at(self.cx, here, one, QuoteMode::Folded, rec),
            quote_at(self.cx, here, other, QuoteMode::Folded, rec),
        ) else {
            return Ok(false);
        };
        let one = eval_at(self.cx, env, one, rec)?;
        let other = eval_at(self.cx, env, other, rec)?;
        self.same(depth, &one, &other, rec)
    }

    /// The same for the content of the record cell itself.
    fn record_replaced(
        &mut self,
        depth: Lvl,
        actual: &Value,
        write: &FieldWrite,
        rec: u32,
    ) -> Result<bool, CoreError> {
        let Some(record) = self.init_value(actual, rec)? else {
            return Ok(false);
        };
        let Value::Ctor(ctor, args) = self.force(&record, rec)? else {
            return Ok(false);
        };
        let decl = *self.cx.signature().ctor(ctor).ok_or(CoreError::BadId)?;
        let params = self
            .cx
            .signature()
            .type_con(decl.type_con)
            .ok_or(CoreError::BadId)?
            .params;
        let params = self.cx.store().telescope_len(params) as usize;
        let fields = self.cx.store().telescope_len(decl.fields) as usize;
        if args.len() != params.saturating_add(fields) {
            return Ok(false);
        }
        for number in 0..fields {
            let Some(found) = args.get(params + number) else {
                return Ok(false);
            };
            let number = u32::try_from(number).unwrap_or(u32::MAX);
            if number == write.field {
                if !self.same(depth, found, &write.value, rec)? {
                    return Ok(false);
                }
                continue;
            }
            let name = Name(0);
            let mut kept = false;
            if let Some(old) = &write.old {
                let before = crate::eval::project_at(self.cx, old.clone(), number, name, rec)?;
                kept = self.same(depth, found, &before, rec)?;
            }
            if !kept {
                let place = self
                    .cx
                    .store_mut()
                    .add_place(Place::Proj(write.record, number, name));
                let term = self.cx.store_mut().add(Term::Read(place), Origin::CHECKER);
                let before = eval_at(self.cx, &write.env, term, rec)?;
                kept = self.same(depth, found, &before, rec)?;
            }
            if !kept {
                // The record read whole, erased, and its field taken.
                let term = self
                    .cx
                    .store_mut()
                    .add(Term::Read(write.record), Origin::CHECKER);
                let whole = eval_at(self.cx, &write.env, term, rec)?;
                let before = crate::eval::project_at(self.cx, whole, number, name, rec)?;
                kept = self.same(depth, found, &before, rec)?;
            }
            if !kept {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether a twin lets its content go: `.Uninit`, or every cell of an
    /// array `.Uninit`.
    fn is_forget(&self, actual: &Value, rec: u32) -> Result<bool, CoreError> {
        if self.constructor_of(actual, rec)? == Some(Fill::Empty) {
            return Ok(true);
        }
        self.all_empty(actual, rec)
    }

    /// Whether every cell of an array content is `.Uninit`: the empty list,
    /// cells of `.Uninit`, or `replicate` of `.Uninit`.
    fn all_empty(&self, list: &Value, rec: u32) -> Result<bool, CoreError> {
        let builtins = *self.cx.signature().builtins();
        let mut current = list.clone();
        for _ in 0..(1u32 << 16) {
            if let Some((id, args)) = call_of(&current)
                && Some(id) == builtins.replicate
                && let [_, _, item] = args.as_ref()
            {
                return Ok(self.constructor_of(item, rec)? == Some(Fill::Empty));
            }
            match self.force(&current, rec)? {
                Value::Ctor(id, _) if Some(id) == builtins.nil => return Ok(true),
                Value::Ctor(id, args) if Some(id) == builtins.cons => {
                    let [_, head, tail] = args.as_ref() else {
                        return Ok(false);
                    };
                    if self.constructor_of(head, rec)? != Some(Fill::Empty) {
                        return Ok(false);
                    }
                    current = tail.clone();
                }
                _ => return Ok(false),
            }
        }
        Ok(false)
    }

    // ---- where cells die --------------------------------------------------

    /// At an exit, every cell bound in the block, and every cell behind a
    /// `Ptr(T, stack)` made in it, dies: its twin is `.Uninit` or of class
    /// `*` (`lang.md` 2.10, 4.2).
    fn dies(
        &mut self,
        exit: &Exit,
        floor: usize,
        origin: Origin,
        rec: u32,
    ) -> Result<(), CoreError> {
        let floor = u32::try_from(floor).unwrap_or(u32::MAX);
        let mut seen: Vec<PlaceValue> = Vec::new();
        for twin in exit.twins.iter().rev() {
            let Some(root) = root_level(&twin.key) else {
                continue;
            };
            if root.0 < floor || seen.iter().any(|done| done.same_cell(&twin.key)) {
                continue;
            }
            seen.push(twin.key.clone());
            let dying = match &twin.key {
                PlaceValue::Cell(_) => true,
                PlaceValue::Val(pointer) if matches!(**pointer, PlaceValue::Cell(_)) => {
                    let ty = exit.locals.ty(root).cloned().ok_or(CoreError::BadId)?;
                    self.is_stack_ptr(&ty, rec)?
                }
                _ => false,
            };
            if !dying {
                continue;
            }
            let mut locals = exit.locals.clone();
            let now = self.known(&locals, &exit.ops, &twin.key, rec)?;
            let fill = match &now {
                Now::Is(Left::Content(content), _) if self.all_empty(content, rec)? => Fill::Empty,
                _ => self.decide_now(&mut locals, &now, rec)?,
            };
            if fill == Fill::Empty {
                continue;
            }
            let class = match &now {
                Now::Is(_, held) => class_at(self.cx, &locals, Written::None, held)?,
                _ => Class::One,
            };
            if class == Class::Many {
                continue;
            }
            let name = self.names.get(root.0 as usize).copied().unwrap_or(Name(0));
            let error = CheckError::new(origin, CheckCode::CellCannotDie)
                .with("cell", Datum::Name(name))
                .note(CANNOT_DIE);
            self.errors.push(error);
        }
        Ok(())
    }

    fn key_datum(&self, key: &PlaceValue) -> Datum {
        match root_level(key) {
            Some(level) => {
                Datum::Name(self.names.get(level.0 as usize).copied().unwrap_or(Name(0)))
            }
            None => Datum::Text("a cell"),
        }
    }

    // ---- the stack --------------------------------------------------------

    /// LUS4013 when the declared result of the definition holds a
    /// `Ptr(T, stack)`.
    fn result_stays(&mut self, id: GlobalId, body: TermId) -> Result<(), CoreError> {
        let decl = *self.cx.signature().global(id).ok_or(CoreError::BadId)?;
        let ty = eval_at(self.cx, &Env::empty(), decl.ty, 0)?;
        let result = match self.force(&ty, 0)? {
            Value::Pi(closure, _) => {
                let count = self.cx.store().telescope_len(closure.telescope);
                let vars: Vec<Value> = (0..count).map(|at| Value::var(Lvl(at))).collect();
                close_body(self.cx, &closure, &vars, 0)?
            }
            other => other,
        };
        if self.holds_stack(&result, STACK_FUEL, 0)? {
            let origin = self.origin_of(body);
            self.stack_error(origin, "a result");
        }
        Ok(())
    }

    /// LUS4013 when a state of a loop holds a `Ptr(T, stack)`.
    fn stack_states(&mut self, data: &FixData, origin: Origin, rec: u32) -> Result<(), CoreError> {
        let binders = self
            .cx
            .store()
            .telescope(data.telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let mut env = self.locals.env().clone();
        let base = env.len();
        for (at, binder) in binders.iter().enumerate() {
            let ty = eval_at(self.cx, &env, binder.ty, rec)?;
            if binder.written != Written::Ghost && self.holds_stack(&ty, STACK_FUEL, rec)? {
                self.stack_error(origin, "a loop state");
            }
            let level = Lvl(base.saturating_add(u32::try_from(at).unwrap_or(u32::MAX)));
            env = env.push(Value::var(level));
        }
        Ok(())
    }

    /// LUS4013 for each argument that runs and holds a `Ptr(T, stack)`.
    fn stack_args(
        &mut self,
        fun: TermId,
        args: &[TermId],
        origin: Origin,
        into: &'static str,
        rec: u32,
    ) -> Result<(), CoreError> {
        let fun_ty = type_of_at(self.cx, self.levels, &mut self.locals, fun, rec)?;
        let Value::Pi(closure, _) = self.force(&fun_ty, rec)? else {
            return Ok(());
        };
        let mut values = Vec::with_capacity(args.len());
        for arg in args {
            values.push(self.eval(*arg, rec)?);
        }
        for binder in open_telescope(self.cx, &closure, &values, rec)? {
            if class_at(self.cx, &self.locals, binder.written, &binder.ty)? != Class::Zero
                && self.holds_stack(&binder.ty, STACK_FUEL, rec)?
            {
                self.stack_error(origin, into);
            }
        }
        Ok(())
    }

    fn stack_error(&mut self, origin: Origin, into: &'static str) {
        let error = CheckError::new(origin, CheckCode::LeavesItsFrame)
            .with("goes into", Datum::Text(into))
            .note(STACK);
        self.errors.push(error);
    }

    fn is_stack_ptr(&self, ty: &Value, rec: u32) -> Result<bool, CoreError> {
        is_stack_ptr(self.cx, ty, rec)
    }

    fn holds_stack(&self, ty: &Value, fuel: u32, rec: u32) -> Result<bool, CoreError> {
        holds_stack(self.cx, self.depth(), ty, fuel, rec)
    }
}

/// Whether a type is `Ptr(T, stack)`.
pub(super) fn is_stack_ptr(cx: &Cx, ty: &Value, rec: u32) -> Result<bool, CoreError> {
    let builtins = cx.signature().builtins();
    let (Some(ptr), Some(stack)) = (builtins.ptr, builtins.stack) else {
        return Ok(false);
    };
    let Some(args) = global_args(&force_at(cx, ty.clone(), rec)?, ptr) else {
        return Ok(false);
    };
    let Some(region) = args.get(1) else {
        return Ok(false);
    };
    Ok(global_args(&force_at(cx, region.clone(), rec)?, stack).is_some())
}

/// Whether a value of the type, read under `depth` binders, may hold a
/// `Ptr(T, stack)`: the pointer itself, or a type that takes one as an
/// argument, an array of them, a tuple with one. A type argument that no
/// field holds at runtime counts too: too strict, never unsound.
pub(super) fn holds_stack(
    cx: &Cx,
    depth: Lvl,
    ty: &Value,
    fuel: u32,
    rec: u32,
) -> Result<bool, CoreError> {
    if fuel == 0 {
        return Ok(false);
    }
    let fuel = fuel - 1;
    if is_stack_ptr(cx, ty, rec)? {
        return Ok(true);
    }
    let ptr = cx.signature().builtins().ptr;
    match force_at(cx, ty.clone(), rec)? {
        Value::TypeCon(_, args) => {
            for arg in args.iter() {
                if holds_stack(cx, depth, arg, fuel, rec)? {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        Value::Array(parts) => holds_stack(cx, depth, &parts.0, fuel, rec),
        Value::TupleTy(closure, _) => {
            let count = cx.store().telescope_len(closure.telescope);
            let base = depth.0.saturating_add(64);
            let vars: Vec<Value> = (0..count)
                .map(|at| Value::var(Lvl(base.saturating_add(at))))
                .collect();
            for binder in open_telescope(cx, &closure, &vars, rec)? {
                if binder.written != Written::Ghost
                    && holds_stack(cx, depth, &binder.ty, fuel, rec)?
                {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        other => match ptr.and_then(|ptr| global_args(&other, ptr)) {
            Some(args) => match args.first() {
                Some(item) => holds_stack(cx, depth, item, fuel, rec),
                None => Ok(false),
            },
            None => Ok(false),
        },
    }
}

/// What a statement binds: the scope before it, the first level bound in
/// its value, and the level of its own local.
#[derive(Clone, Debug)]
struct Group {
    env_before: Env,
    start: usize,
    level: Lvl,
}

/// One twin bound after a statement, read at one exit of it: the exit, the
/// statement, the key the twin names and the type of the twin.
struct Prescribed<'a> {
    exit: &'a Exit,
    group: Option<&'a Group>,
    key: &'a PlaceValue,
    ty: &'a Value,
}

/// The arguments of a call of a loop by its name: each value, the cell each
/// names in the caller, the scope there and where the call stands.
struct Given {
    values: Vec<Value>,
    places: Vec<Option<PlaceValue>>,
    exit: Exit,
    origin: Origin,
}

/// A key of a callee's scope read at a call: a key rooted at one of the
/// callee's parameters, at level `outer` and up, is rooted at the cell the
/// argument given for it names. `None` when that argument names no cell.
fn at_call(outer: u32, key: &PlaceValue, places: &[Option<PlaceValue>]) -> Option<PlaceValue> {
    match root_level(key) {
        Some(level) if level.0 >= outer => {
            let position = (level.0 - outer) as usize;
            let root = places.get(position)?.clone()?;
            Some(with_root(key, root))
        }
        _ => Some(key.clone()),
    }
}

/// A key read at an exit.
enum Rekey {
    /// The cell it names there.
    Same(PlaceValue),
    /// The first twin of the local the statement binds.
    First,
}

/// The cells an exit changed that a twin after the statement has to bind
/// again: those its operations wrote, and those of the scope around the
/// statement, the levels before `start`, given a twin inside it.
fn changed(exit: &Exit, start: Option<usize>) -> Vec<PlaceValue> {
    let floor = start.map(|start| u32::try_from(start).unwrap_or(u32::MAX));
    let outside = |key: &PlaceValue| match (floor, root_level(key)) {
        (Some(floor), Some(root)) => root.0 < floor,
        _ => true,
    };
    let mut keys: Vec<PlaceValue> = exit
        .ops
        .iter()
        .filter(|op| outside(&op.key))
        .map(|op| op.key.clone())
        .collect();
    if let Some(start) = floor {
        for twin in &exit.twins {
            if twin.level.0 >= start
                && outside(&twin.key)
                && !keys.iter().any(|key| key.same_cell(&twin.key))
            {
                keys.push(twin.key.clone());
            }
        }
    }
    keys
}

/// The level of the local a place starts from, when it starts from one.
fn root_level(place: &PlaceValue) -> Option<Lvl> {
    match place.root() {
        PlaceValue::Cell(level) => Some(*level),
        _ => None,
    }
}

/// The place with its root replaced.
fn with_root(place: &PlaceValue, root: PlaceValue) -> PlaceValue {
    match place {
        PlaceValue::Val(inner) => PlaceValue::Val(Rc::new(with_root(inner, root))),
        PlaceValue::Proj(inner, field, name) => {
            PlaceValue::Proj(Rc::new(with_root(inner, root)), *field, *name)
        }
        PlaceValue::Index(inner, index) => {
            PlaceValue::Index(Rc::new(with_root(inner, root)), index.clone())
        }
        _ => root,
    }
}

/// The last argument of an `Eq`: the length an `array_len` fact states.
fn parts_len(fact: &Value) -> Option<Value> {
    match fact {
        Value::TypeCon(_, args) => args.last().cloned(),
        Value::Unfold(_, spine, _) | Value::Rigid(_, spine) => match spine.as_slice() {
            [Elim::App(args)] => args.last().cloned(),
            _ => None,
        },
        _ => None,
    }
}

/// Whether a place goes through a pointer or a lend.
fn through_pointer(place: &PlaceValue) -> bool {
    let mut current = place;
    loop {
        current = match current {
            PlaceValue::Val(_) => return true,
            PlaceValue::Proj(inner, ..) | PlaceValue::Index(inner, _) => inner,
            _ => return false,
        };
    }
}

/// A global applied once, as the global and its arguments.
fn call_of(value: &Value) -> Option<(GlobalId, Args)> {
    match value {
        Value::Rigid(Head::Global(id), spine) | Value::Unfold(UnfoldHead::Global(id), spine, _) => {
            match spine.as_slice() {
                [Elim::App(args)] => Some((*id, args.clone())),
                _ => None,
            }
        }
        _ => None,
    }
}

/// The arguments of a global applied once, when the value is that global.
fn global_args(value: &Value, id: GlobalId) -> Option<Args> {
    match value {
        Value::Rigid(Head::Global(found), spine)
        | Value::Unfold(UnfoldHead::Global(found), spine, _)
            if *found == id =>
        {
            match spine.as_slice() {
                [Elim::App(args)] => Some(args.clone()),
                [] => Some(Args::from(Vec::new())),
                _ => None,
            }
        }
        _ => None,
    }
}
