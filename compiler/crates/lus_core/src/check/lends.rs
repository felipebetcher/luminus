//! Lends (`lang.md` 4.6): while a live value's type cites a cell, that cell
//! and every cell that overlaps it are not written, moved, consumed or freed
//! by anyone else, and not read either while the value is a writer.
//!
//! [`check_body`] walks the body of one definition forward. At each point it
//! keeps the rest of the path: the terms that run after the one it stands on,
//! innermost last. A value is alive there when one of those terms mentions it
//! at runtime; a mention in a type or a proof does not count. The free
//! runtime variables of each term are found once and kept by `TermId`.
//!
//! A type cites the cell each `Ref e` or `Mut e` in it names, and every cell
//! the types of the variables it mentions cite. A `Ptr`'s allocation names an
//! allocation, not a lend, and cites nothing; the cell behind a `Ptr` is
//! rooted at that allocation, so a move of the record that holds the `Ptr`
//! is no move of the cell, and a move or a consumption of a value frees every
//! cell behind each `Ptr` among its runtime fields.
//!
//! A loop is one statement: its whole body stays on the rest of the path
//! while the body runs, so a lend used inside it is alive through every
//! turn and dies after it. A lend of a local that leaves its frame, returned,
//! written into a cell that is not the frame's, or passed back to the loop
//! by a call of its name, is LUS4013.

use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

use super::typing::{
    Locals, callee_binders_at, class_at, enter_branch_at, leave_branch, type_of_at,
};
use super::{CheckCode, CheckError, Datum};
use crate::conv::{ConvAt, ConvMode, NoSolving, convert_at};
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{Cx, apply, eval_at, force_at, global_value, open_telescope, place_value};
use crate::ids::{Class, Ix, Lvl, Name, Origin, PlaceId, TermId};
use crate::level::LevelGraph;
use crate::term::{FixData, FixKind, LendKind, Place, Range, Term, Written};
use crate::value::{Elim, Head, PlaceValue, UnfoldHead, Value};

/// What LUS4012 says of a cell that dies while a value cites it.
const STILL_ALIVE: &str = "a cell dies at `free` or at `}` only when no live value cites it";

/// What LUS4013 says (`lang.md` 4.6).
const OUTLIVES: &str = "a lend of a local never outlives it: it is not returned, stored in what \
     leaves, carried out of the body that made it, or passed to a tail call";

/// What LUS4009 says (`lang.md` 4.6).
const BESIDE_A_WRITER: &str =
    "a `mut` stands alone: no other lend or use of the same cell in the same call";

/// Checks the lends of the body of one definition, under no binder. The
/// errors come in the order of the walk.
pub fn check_body(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    body: TermId,
) -> Result<Vec<CheckError>, CoreError> {
    if !touches_memory(cx, body, 0)? {
        return Ok(Vec::new());
    }
    let mut walk = Walk {
        cx,
        levels,
        locals: Locals::new(),
        names: Vec::new(),
        aliases: BTreeMap::new(),
        rest: Vec::new(),
        frames: vec![Frame {
            start: 0,
            self_level: None,
        }],
        memo: HashMap::new(),
        errors: Vec::new(),
        standing: Origin::CHECKER,
    };
    walk.term(body, true, 0)?;
    Ok(walk.errors)
}

/// Whether a term reads, writes or lends a cell anywhere. A body that does
/// none of these makes no lend and touches no lent cell, so the walk is
/// skipped.
fn touches_memory(cx: &Cx, root: TermId, rec: u32) -> Result<bool, CoreError> {
    let mut todo = vec![root];
    let mut seen = 0u32;
    while let Some(term) = todo.pop() {
        seen = seen.saturating_add(1);
        if seen > MAX_DEPTH.saturating_mul(1024) || rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let store = cx.store();
        match store.term(term).ok_or(CoreError::BadId)? {
            Term::Lend(..) | Term::Write(..) | Term::Read(_) => return Ok(true),
            Term::App(fun, args) => {
                todo.push(fun);
                todo.extend_from_slice(store.terms(args));
            }
            Term::Tuple(_, fields) | Term::List(_, fields) => {
                todo.extend_from_slice(store.terms(fields));
            }
            Term::Proj(base, ..) => todo.push(base),
            Term::Repeat(_, item, _) => todo.push(item),
            Term::Const(_, value) => todo.push(value),
            Term::Lam(_, body) => todo.push(body),
            Term::Let(id) => {
                let data = store.let_data(id).ok_or(CoreError::BadId)?;
                todo.push(data.value);
                todo.push(data.body);
            }
            Term::Fix(id) => {
                let data = store.fix_data(id).ok_or(CoreError::BadId)?;
                todo.push(data.body);
            }
            Term::Match(id) => {
                let data = store.match_data(id).ok_or(CoreError::BadId)?;
                todo.push(data.scrutinee);
                for branch in store.branches(data.branches) {
                    todo.push(branch.body);
                }
                todo.extend(data.default);
            }
            _ => {}
        }
    }
    Ok(false)
}

// ---- cells -------------------------------------------------------------------

/// Where a cell starts.
#[derive(Clone, PartialEq, Debug)]
enum Root {
    /// A local or a parameter held by value, by the level of its binder.
    Local(Lvl),
    /// A variable of type `Place`: a cell of the caller's, or an allocation.
    Abstract(Lvl),
}

/// One step from a cell into a cell inside it.
#[derive(Clone, Debug)]
enum Step {
    /// A field, by its number.
    Field(u32, Name),
    /// A cell of an array, at an index.
    Index(Value),
    /// The cell a pointer there points to, where its allocation is not known.
    Deref,
}

/// A cell, as a root and the steps from it.
#[derive(Clone, Debug)]
struct Cell {
    root: Root,
    steps: Vec<Step>,
    /// The reader the path went through, when it went through one.
    via_reader: Option<Lvl>,
}

impl Cell {
    fn at(root: Root) -> Cell {
        Cell {
            root,
            steps: Vec::new(),
            via_reader: None,
        }
    }

    fn then(mut self, step: Step) -> Cell {
        self.steps.push(step);
        self
    }
}

/// A cell a live value's type cites, and whether it cites it as a writer.
#[derive(Clone, Debug)]
struct Cited {
    cell: Cell,
    writer: bool,
}

/// What an event does to a cell.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Access {
    /// A read or a `ref`: only a live writer stands in its way.
    Read,
    /// A write, a move, a consumption or a `mut`: any live lend does.
    Write,
    /// The cell dies: a `free`, or a consumption of the `Ptr` to it.
    Free,
}

// ---- the walk ----------------------------------------------------------------

/// A body the walk stands in: a function, or a loop, or a body applied where
/// it stands. Its locals start at `start`.
#[derive(Clone, Copy, Debug)]
struct Frame {
    start: u32,
    /// The level of the name a loop calls itself by.
    self_level: Option<Lvl>,
}

/// A term that runs later on the path, under `depth` binders. Only the
/// variables below `floor` are the ones in scope now.
#[derive(Clone, Copy, Debug)]
struct Later {
    term: TermId,
    depth: u32,
    floor: u32,
}

struct Walk<'a> {
    cx: &'a mut Cx,
    levels: &'a mut LevelGraph,
    locals: Locals,
    /// The name of each binder in scope, by level.
    names: Vec<Name>,
    /// A field a branch binds from a path is that path's field.
    aliases: BTreeMap<u32, Cell>,
    /// The rest of the path, innermost last.
    rest: Vec<Later>,
    /// The bodies the walk stands in, innermost last.
    frames: Vec<Frame>,
    /// The free runtime variables of each term, by index, each with where it
    /// is first mentioned.
    memo: HashMap<TermId, Rc<BTreeMap<u32, Origin>>>,
    errors: Vec<CheckError>,
    standing: Origin,
}

impl Walk<'_> {
    fn depth(&self) -> u32 {
        u32::try_from(self.locals.len()).unwrap_or(u32::MAX)
    }

    fn origin_of(&self, term: TermId) -> Origin {
        match self.cx.store().origin(term) {
            Some(origin) if !origin.is_checker() => origin,
            _ => self.standing,
        }
    }

    fn name_of(&self, level: Lvl) -> Name {
        self.names.get(level.0 as usize).copied().unwrap_or(Name(0))
    }

    fn frame(&self) -> Frame {
        self.frames.last().copied().unwrap_or(Frame {
            start: 0,
            self_level: None,
        })
    }

    fn push_bound(
        &mut self,
        ty: Value,
        twin: Option<Place>,
        name: Name,
        rec: u32,
    ) -> Result<(), CoreError> {
        self.locals.push_bound_twin(self.cx, ty, twin, rec)?;
        self.names.push(name);
        Ok(())
    }

    fn shrink(&mut self, len: usize) {
        self.locals.truncate(len);
        self.names.truncate(len);
        let floor = u32::try_from(len).unwrap_or(u32::MAX);
        self.aliases.retain(|level, _| *level < floor);
    }

    // ---- terms -------------------------------------------------------------

    /// Walks one term that runs, `tail` when its value leaves the innermost
    /// frame.
    fn term(&mut self, term: TermId, tail: bool, rec: u32) -> Result<(), CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let before = self.standing;
        let origin = self.origin_of(term);
        self.standing = origin;
        let done = self.node(term, tail, origin, next);
        self.standing = before;
        done
    }

    fn node(
        &mut self,
        term: TermId,
        tail: bool,
        origin: Origin,
        rec: u32,
    ) -> Result<(), CoreError> {
        let node = self.cx.store().term(term).ok_or(CoreError::BadId)?;
        match node {
            Term::Var(_) | Term::Proj(..) => {
                self.use_path(term, origin, rec)?;
            }
            Term::Read(place) => self.read(term, place, origin, rec)?,
            Term::Write(place, value) => {
                self.term(value, false, rec)?;
                self.write(place, value, origin, rec)?;
            }
            Term::Lend(kind, place) => self.lend(kind, place, origin, rec)?,
            Term::App(fun, args) => return self.app(term, fun, args, tail, rec),
            Term::Tuple(_, fields) | Term::List(_, fields) => {
                let fields = self.cx.store().terms(fields).to_vec();
                self.in_order(&fields, rec)?;
            }
            Term::Repeat(_, item, _) | Term::Const(_, item) => self.term(item, false, rec)?,
            Term::Let(id) => return self.binding(id, tail, rec),
            Term::Match(id) => return self.match_on(id, tail, rec),
            Term::Lam(telescope, body) => {
                let saved = std::mem::take(&mut self.rest);
                let here = self.locals.len();
                self.open(telescope, rec)?;
                self.frames.push(Frame {
                    start: u32::try_from(here).unwrap_or(u32::MAX),
                    self_level: None,
                });
                let walked = self.term(body, true, rec);
                self.frames.pop();
                self.shrink(here);
                self.rest = saved;
                walked?;
                return Ok(());
            }
            Term::Fix(id) => {
                let data = self.cx.store().fix_data(id).ok_or(CoreError::BadId)?;
                return self.fix(&data, tail, term, rec);
            }
            _ => {}
        }
        if tail {
            self.leaves(term, origin, rec)?;
        }
        Ok(())
    }

    /// Walks terms that run one after the other: while one runs, the ones
    /// after it are on the rest of the path.
    fn in_order(&mut self, terms: &[TermId], rec: u32) -> Result<(), CoreError> {
        let depth = self.depth();
        let mark = self.rest.len();
        for later in terms.iter().rev() {
            self.rest.push(Later {
                term: *later,
                depth,
                floor: depth,
            });
        }
        for term in terms {
            self.rest.pop();
            self.term(*term, false, rec)?;
        }
        self.rest.truncate(mark);
        Ok(())
    }

    fn open(&mut self, telescope: crate::ids::TelescopeId, rec: u32) -> Result<(), CoreError> {
        let binders = self
            .cx
            .store()
            .telescope(telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        for binder in binders {
            let env = self.locals.env().clone();
            let ty = eval_at(self.cx, &env, binder.ty, rec)?;
            self.push_bound(ty, binder.twin_of, binder.name, rec)?;
        }
        Ok(())
    }

    fn binding(&mut self, id: crate::ids::LetId, tail: bool, rec: u32) -> Result<(), CoreError> {
        let data = self.cx.store().let_data(id).ok_or(CoreError::BadId)?;
        let env = self.locals.env().clone();
        let ty = eval_at(self.cx, &env, data.ty, rec)?;
        let class = class_at(self.cx, &self.locals, data.written, &ty)?;
        let depth = self.depth();
        if class != Class::Zero {
            self.rest.push(Later {
                term: data.body,
                depth: depth.saturating_add(1),
                floor: depth,
            });
            let walked = self.term(data.value, false, rec);
            self.rest.pop();
            walked?;
        }
        let value = eval_at(self.cx, &env, data.value, rec)?;
        let here = self.locals.len();
        self.locals
            .push_defined_twin(self.cx, ty, value, data.twin_of, rec)?;
        self.names.push(data.name);
        let walked = self.term(data.body, tail, rec);
        self.shrink(here);
        walked
    }

    fn match_on(&mut self, id: crate::ids::MatchId, tail: bool, rec: u32) -> Result<(), CoreError> {
        let data = self.cx.store().match_data(id).ok_or(CoreError::BadId)?;
        let scrutinee = self.path_cell(data.scrutinee, rec)?;
        let depth = self.depth();
        let mark = self.rest.len();
        // A catch-all runs under no binder, so what it mentions is alive
        // while the scrutinee is read; the branches bind the fields first,
        // which the walk of each one sees.
        if let Some(default) = data.default {
            self.rest.push(Later {
                term: default,
                depth,
                floor: depth,
            });
        }
        let walked = self.term(data.scrutinee, false, rec);
        self.rest.truncate(mark);
        walked?;
        let branches = self.cx.store().branches(data.branches).to_vec();
        for branch in branches {
            let here = self.locals.len();
            let entered =
                enter_branch_at(self.cx, self.levels, &mut self.locals, data, branch, rec)?;
            let names = self.cx.store().names(branch.names).to_vec();
            let mut at = 0usize;
            while self.names.len() < self.locals.len() {
                let name = names.get(at).copied().unwrap_or(Name(0));
                self.names.push(name);
                at += 1;
            }
            if let Some(base) = &scrutinee {
                for (number, (level, _)) in entered.fields.iter().enumerate() {
                    let name = names.get(number).copied().unwrap_or(Name(0));
                    let number = u32::try_from(number).unwrap_or(u32::MAX);
                    let cell = base.clone().then(Step::Field(number, name));
                    self.aliases.insert(level.0, cell);
                }
            }
            let walked = self.term(branch.body, tail, rec);
            leave_branch(self.cx, &mut self.locals, entered);
            self.shrink(here);
            walked?;
        }
        if let Some(default) = data.default {
            self.term(default, tail, rec)?;
        }
        Ok(())
    }

    /// A call. A body applied where it stands, a lambda or a loop, is walked
    /// as the code that runs there; any other callee is only called.
    fn app(
        &mut self,
        term: TermId,
        fun: TermId,
        args: Range<TermId>,
        tail: bool,
        rec: u32,
    ) -> Result<(), CoreError> {
        let args = self.cx.store().terms(args).to_vec();
        let head = self.cx.store().term(fun).ok_or(CoreError::BadId)?;
        let origin = self.origin_of(term);
        match head {
            Term::Lam(telescope, body) => {
                self.in_order(&args, rec)?;
                let env = self.locals.env().clone();
                let binders = self
                    .cx
                    .store()
                    .telescope(telescope)
                    .ok_or(CoreError::BadId)?
                    .to_vec();
                if binders.len() != args.len() {
                    return Err(CoreError::Arity);
                }
                let here = self.locals.len();
                for (binder, arg) in binders.iter().zip(&args) {
                    let scope = self.locals.env().clone();
                    let ty = eval_at(self.cx, &scope, binder.ty, rec)?;
                    let value = eval_at(self.cx, &env, *arg, rec)?;
                    self.locals.push_defined(ty, value);
                    self.names.push(binder.name);
                }
                self.frames.push(Frame {
                    start: u32::try_from(here).unwrap_or(u32::MAX),
                    self_level: None,
                });
                let walked = self.term(body, true, rec);
                self.frames.pop();
                self.shrink(here);
                walked?;
                if tail {
                    self.leaves(term, origin, rec)?;
                }
                return Ok(());
            }
            Term::Fix(id) => {
                let data = self.cx.store().fix_data(id).ok_or(CoreError::BadId)?;
                if data.kind == FixKind::Loop {
                    self.in_order(&args, rec)?;
                    return self.fix(&data, tail, term, rec);
                }
            }
            _ => {}
        }
        // The runtime arguments, in order; an erased one runs nothing.
        let runtime = self.runtime_args(fun, &args, rec)?;
        self.in_order(&runtime, rec)?;
        self.one_call(&runtime, rec)?;
        let frame = self.frame();
        let calls_itself = match head {
            Term::Var(ix) => {
                let level = Lvl::of_index(self.locals.depth(), ix);
                level.is_some() && level == frame.self_level
            }
            _ => false,
        };
        if tail && calls_itself {
            // The next turn of a loop runs in the same frame, so the locals of
            // this turn are gone when it starts (`lang.md` 4.6).
            for arg in runtime {
                let at = self.origin_of(arg);
                self.leaves(arg, at, rec)?;
            }
        } else if tail {
            self.leaves(term, origin, rec)?;
        }
        Ok(())
    }

    /// The arguments of a call that run: those whose binder is not of class
    /// `0`.
    fn runtime_args(
        &mut self,
        fun: TermId,
        args: &[TermId],
        rec: u32,
    ) -> Result<Vec<TermId>, CoreError> {
        if args.is_empty() {
            return Ok(Vec::new());
        }
        let ty = type_of_at(self.cx, self.levels, &mut self.locals, fun, rec)?;
        let env = self.locals.env().clone();
        let mut values = Vec::with_capacity(args.len());
        for arg in args {
            values.push(eval_at(self.cx, &env, *arg, rec)?);
        }
        let classes = callee_binders_at(self.cx, &self.locals, &ty, &values, rec)?;
        if classes.len() != args.len() {
            return Err(CoreError::Arity);
        }
        Ok(args
            .iter()
            .zip(classes)
            .filter(|(_, class)| *class != Class::Zero)
            .map(|(arg, _)| *arg)
            .collect())
    }

    /// A local function, or a loop applied where it stands to its first
    /// state. A loop runs here, so what is alive around it stays alive, and
    /// its whole body is on the rest of the path of each turn.
    fn fix(&mut self, data: &FixData, tail: bool, term: TermId, rec: u32) -> Result<(), CoreError> {
        let origin = self.origin_of(term);
        let inline = data.kind == FixKind::Loop;
        let saved = if inline {
            None
        } else {
            Some(std::mem::take(&mut self.rest))
        };
        let here = self.locals.len();
        let env = self.locals.env().clone();
        let self_ty = if self.cx.store().telescope_len(data.telescope) == 0 {
            eval_at(self.cx, &env, data.result, rec)?
        } else {
            let pi = self.cx.store_mut().add(
                Term::Pi(data.telescope, data.result, crate::term::PiClass::Computed),
                Origin::CHECKER,
            );
            eval_at(self.cx, &env, pi, rec)?
        };
        self.open(data.telescope, rec)?;
        let self_level = self.locals.push_bound(self_ty);
        self.names.push(data.name);
        let start = u32::try_from(here).unwrap_or(u32::MAX);
        self.frames.push(Frame {
            start,
            self_level: Some(self_level),
        });
        if inline {
            self.rest.push(Later {
                term: data.body,
                depth: self.depth(),
                floor: start,
            });
        }
        let walked = self.term(data.body, true, rec);
        if inline {
            self.rest.pop();
        }
        self.frames.pop();
        self.shrink(here);
        if let Some(saved) = saved {
            self.rest = saved;
        }
        walked?;
        if inline && tail {
            self.leaves(term, origin, rec)?;
        }
        Ok(())
    }

    // ---- places and paths --------------------------------------------------

    /// The cell a term names when it is a path: a variable and fields.
    fn path_cell(&mut self, term: TermId, rec: u32) -> Result<Option<Cell>, CoreError> {
        let mut fields = Vec::new();
        let mut current = term;
        for _ in rec..MAX_DEPTH {
            match self.cx.store().term(current).ok_or(CoreError::BadId)? {
                Term::Proj(base, field, name) => {
                    fields.push(Step::Field(field, name));
                    current = base;
                }
                Term::Var(ix) => {
                    let Some(level) = Lvl::of_index(self.locals.depth(), ix) else {
                        return Err(CoreError::BadId);
                    };
                    let mut cell = self.local_cell(level);
                    cell.steps.extend(fields.into_iter().rev());
                    return Ok(Some(cell));
                }
                _ => return Ok(None),
            }
        }
        Err(CoreError::TooDeep)
    }

    /// The cell of a local: its own, or the one of the path it was bound
    /// from.
    fn local_cell(&self, level: Lvl) -> Cell {
        match self.aliases.get(&level.0) {
            Some(cell) => cell.clone(),
            None => Cell::at(Root::Local(level)),
        }
    }

    /// The cells a place of a term names. A stuck `match` of places names
    /// every place of its branches.
    fn place_cells(&mut self, id: PlaceId, rec: u32) -> Result<Vec<Cell>, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let place = self.cx.store().place(id).ok_or(CoreError::BadId)?;
        Ok(match place {
            Place::Cell(ix) => {
                let level = Lvl::of_index(self.locals.depth(), ix).ok_or(CoreError::BadId)?;
                vec![self.local_cell(level)]
            }
            Place::Abstract(ix) => {
                let level = Lvl::of_index(self.locals.depth(), ix).ok_or(CoreError::BadId)?;
                vec![Cell::at(Root::Abstract(level))]
            }
            Place::Proj(inner, field, name) => self
                .place_cells(inner, next)?
                .into_iter()
                .map(|cell| cell.then(Step::Field(field, name)))
                .collect(),
            Place::Index(inner, index) => {
                let env = self.locals.env().clone();
                let index = eval_at(self.cx, &env, index, next)?;
                self.place_cells(inner, next)?
                    .into_iter()
                    .map(|cell| cell.then(Step::Index(index.clone())))
                    .collect()
            }
            Place::Val(inner) => {
                // The type of what the place holds says where it points.
                let read = self.cx.store_mut().add(Term::Read(inner), Origin::CHECKER);
                let ty = type_of_at(self.cx, self.levels, &mut self.locals, read, next)?;
                let outer = self.place_cells(inner, next)?;
                self.pointee(&ty, outer, next)?
            }
            Place::Term(term) => {
                let env = self.locals.env().clone();
                let value = eval_at(self.cx, &env, term, next)?;
                self.term_place(&value, next)?
            }
            Place::Static => Vec::new(),
        })
    }

    /// The cells behind a pointer or a lend of type `ty` held in `outer`.
    fn pointee(&mut self, ty: &Value, outer: Vec<Cell>, rec: u32) -> Result<Vec<Cell>, CoreError> {
        match force_at(self.cx, ty.clone(), rec)? {
            Value::Lent(kind, lent) => {
                let mut cells = self.value_cells(&lent.1, rec)?;
                if kind == LendKind::Ref {
                    let reader = outer.iter().find_map(|cell| match cell.root {
                        Root::Local(level) if cell.steps.is_empty() => Some(level),
                        _ => cell.via_reader,
                    });
                    for cell in &mut cells {
                        cell.via_reader = cell.via_reader.or(reader);
                    }
                }
                Ok(cells)
            }
            other => match self.allocation(&other, rec)? {
                Some(level) => Ok(vec![Cell::at(Root::Abstract(level))]),
                None => Ok(outer
                    .into_iter()
                    .map(|cell| cell.then(Step::Deref))
                    .collect()),
            },
        }
    }

    /// The allocation a `Ptr` type names, when it is a variable.
    fn allocation(&mut self, ty: &Value, rec: u32) -> Result<Option<Lvl>, CoreError> {
        let Some(args) = self.ptr_args(ty, rec)? else {
            return Ok(None);
        };
        let Some(alloc) = args.get(3) else {
            return Ok(None);
        };
        Ok(match force_at(self.cx, alloc.clone(), rec)? {
            Value::Rigid(Head::Var(level), spine) if spine.is_empty() => Some(level),
            _ => None,
        })
    }

    /// The arguments of a `Ptr` type.
    fn ptr_args(&mut self, ty: &Value, rec: u32) -> Result<Option<Vec<Value>>, CoreError> {
        let Some(ptr) = self.cx.signature().builtins().ptr else {
            return Ok(None);
        };
        let (head, spine) = match ty {
            Value::Rigid(Head::Global(id), spine) => (*id, spine),
            Value::Unfold(UnfoldHead::Global(id), spine, _) => (*id, spine),
            other => {
                let forced = force_at(self.cx, other.clone(), rec)?;
                return match forced {
                    Value::Rigid(Head::Global(id), ref spine) if id == ptr => {
                        Ok(Some(spine_args(spine)))
                    }
                    _ => Ok(None),
                };
            }
        };
        Ok((head == ptr).then(|| spine_args(spine)))
    }

    /// The cells a place value names.
    fn value_cells(&mut self, place: &PlaceValue, rec: u32) -> Result<Vec<Cell>, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        Ok(match place {
            PlaceValue::Cell(level) => vec![self.local_cell(*level)],
            PlaceValue::Abstract(value) => match force_at(self.cx, value.clone(), next)? {
                Value::Rigid(Head::Var(level), spine) if spine.is_empty() => {
                    vec![Cell::at(Root::Abstract(level))]
                }
                Value::Place(inner) => self.value_cells(&inner, next)?,
                _ => Vec::new(),
            },
            PlaceValue::Val(inner) => {
                let outer = self.value_cells(inner, next)?;
                let held = match &**inner {
                    PlaceValue::Cell(level) => self.locals.ty(*level).cloned(),
                    _ => None,
                };
                match held {
                    Some(ty) => self.pointee(&ty, outer, next)?,
                    None => outer
                        .into_iter()
                        .map(|cell| cell.then(Step::Deref))
                        .collect(),
                }
            }
            PlaceValue::Proj(inner, field, name) => self
                .value_cells(inner, next)?
                .into_iter()
                .map(|cell| cell.then(Step::Field(*field, *name)))
                .collect(),
            PlaceValue::Index(inner, index) => self
                .value_cells(inner, next)?
                .into_iter()
                .map(|cell| cell.then(Step::Index(index.clone())))
                .collect(),
            PlaceValue::Term(value) => self.term_place(value, next)?,
            PlaceValue::Static => Vec::new(),
        })
    }

    /// The cells a place given by a term names: the place it evaluates to, or
    /// every place a stuck `match` of places may give.
    fn term_place(&mut self, value: &Value, rec: u32) -> Result<Vec<Cell>, CoreError> {
        match force_at(self.cx, value.clone(), rec)? {
            Value::Place(inner) => self.value_cells(&inner, rec),
            Value::Rigid(_, spine) => {
                let Some(Elim::Match(id, env)) = spine.last().cloned() else {
                    return Ok(Vec::new());
                };
                let data = self.cx.store().match_data(id).ok_or(CoreError::BadId)?;
                let mut bodies: Vec<(TermId, u32)> = self
                    .cx
                    .store()
                    .branches(data.branches)
                    .iter()
                    .map(|branch| (branch.body, branch.names.len()))
                    .collect();
                bodies.extend(data.default.map(|body| (body, 0)));
                let mut cells = Vec::new();
                for (body, _) in bodies {
                    // A branch that gives a place of the scope around the
                    // `match` names it whatever the fields are.
                    if let Some(Term::Place(id)) = self.cx.store().term(body) {
                        let place = self.cx.store().place(id).ok_or(CoreError::BadId)?;
                        let fields = u32::try_from(self.fields_of(data, body)).unwrap_or(0);
                        let env = env.extend((0..fields).map(|_| Value::var(Lvl(u32::MAX))));
                        if let Ok(found) = place_value(self.cx, &env, place, rec) {
                            cells.extend(self.value_cells(&found, rec)?);
                        }
                    }
                }
                Ok(cells)
            }
            _ => Ok(Vec::new()),
        }
    }

    /// How many binders stand over the body of a branch: its fields and its
    /// hypotheses.
    fn fields_of(&self, data: crate::term::MatchData, body: TermId) -> usize {
        let store = self.cx.store();
        for branch in store.branches(data.branches) {
            if branch.body == body {
                let fields = match branch.ctor {
                    Some(ctor) => self
                        .cx
                        .signature()
                        .ctor(ctor)
                        .map(|decl| store.telescope_len(decl.fields) as usize)
                        .unwrap_or(0),
                    None => branch.names.len() as usize,
                };
                return fields + store.telescope_len(branch.hypotheses) as usize;
            }
        }
        0
    }

    // ---- what a type cites -------------------------------------------------

    /// Every cell a type cites, with whether it cites it as a writer.
    fn cites(&mut self, ty: &Value, rec: u32) -> Result<Vec<Cited>, CoreError> {
        let mut out = Vec::new();
        let mut seen = Vec::new();
        self.cites_into(ty, &mut out, &mut seen, rec)?;
        Ok(out)
    }

    fn cites_into(
        &mut self,
        ty: &Value,
        out: &mut Vec<Cited>,
        seen: &mut Vec<Lvl>,
        rec: u32,
    ) -> Result<(), CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let ptr = self.cx.signature().builtins().ptr;
        match force_at(self.cx, ty.clone(), next)? {
            Value::Lent(kind, lent) => {
                self.cites_into(&lent.0, out, seen, next)?;
                let cells = self.value_cells(&lent.1, next)?;
                for cell in cells {
                    if let Root::Local(level) = cell.root {
                        self.var_cites(level, out, seen, next)?;
                    }
                    out.push(Cited {
                        cell,
                        writer: kind == LendKind::Mut,
                    });
                }
            }
            Value::Rigid(head, spine) => {
                if let Head::Var(level) = head {
                    self.var_cites(level, out, seen, next)?;
                }
                let is_ptr = matches!(head, Head::Global(id) if Some(id) == ptr);
                for elim in &spine {
                    if let Elim::App(args) = elim {
                        for (at, arg) in args.iter().enumerate() {
                            // A `Ptr`'s allocation names no lend.
                            if !(is_ptr && at == 3) {
                                self.cites_into(arg, out, seen, next)?;
                            }
                        }
                    }
                }
            }
            Value::TypeCon(_, args) | Value::Ctor(_, args) => {
                for arg in args.iter() {
                    self.cites_into(arg, out, seen, next)?;
                }
            }
            Value::Array(parts) => self.cites_into(&parts.0, out, seen, next)?,
            Value::TupleTy(closure, _) => {
                let count = self.cx.store().telescope_len(closure.telescope);
                let fresh: Vec<Value> = (0..count).map(|_| Value::var(Lvl(u32::MAX))).collect();
                let opened = open_telescope(self.cx, &closure, &fresh, next)?;
                for binder in opened {
                    if binder.written != Written::Ghost {
                        self.cites_into(&binder.ty, out, seen, next)?;
                    }
                }
            }
            Value::Place(place) => {
                for cell in self.value_cells(&place, next)? {
                    out.push(Cited {
                        cell,
                        writer: false,
                    });
                }
            }
            // A function type cites no cell: a lambda captures no lend.
            _ => {}
        }
        Ok(())
    }

    /// What the type of a variable cites, once per variable.
    fn var_cites(
        &mut self,
        level: Lvl,
        out: &mut Vec<Cited>,
        seen: &mut Vec<Lvl>,
        rec: u32,
    ) -> Result<(), CoreError> {
        if seen.contains(&level) {
            return Ok(());
        }
        seen.push(level);
        if let Some(ty) = self.locals.ty(level).cloned() {
            self.cites_into(&ty, out, seen, rec)?;
        }
        Ok(())
    }

    // ---- alive -------------------------------------------------------------

    /// The free runtime variables of a term, by index, each with where it is
    /// first mentioned. A type, a proof and the content of a cell are no
    /// runtime mention.
    fn free(&mut self, term: TermId, rec: u32) -> Result<Rc<BTreeMap<u32, Origin>>, CoreError> {
        if let Some(found) = self.memo.get(&term) {
            return Ok(found.clone());
        }
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let mut out = BTreeMap::new();
        let store_term = self.cx.store().term(term).ok_or(CoreError::BadId)?;
        let origin = self.cx.store().origin(term).unwrap_or(Origin::CHECKER);
        let add = |out: &mut BTreeMap<u32, Origin>, found: &BTreeMap<u32, Origin>, under: u32| {
            for (ix, at) in found {
                if let Some(ix) = ix.checked_sub(under) {
                    out.entry(ix).or_insert(*at);
                }
            }
        };
        match store_term {
            Term::Var(Ix(ix)) => {
                out.insert(ix, origin);
            }
            Term::Proj(base, ..) | Term::Repeat(_, base, _) | Term::Const(_, base) => {
                let found = self.free(base, next)?;
                add(&mut out, &found, 0);
            }
            Term::Read(place) | Term::Lend(_, place) => {
                self.place_free(place, origin, &mut out, next)?;
            }
            Term::Write(place, value) => {
                self.place_free(place, origin, &mut out, next)?;
                let found = self.free(value, next)?;
                add(&mut out, &found, 0);
            }
            Term::App(fun, args) => {
                let found = self.free(fun, next)?;
                add(&mut out, &found, 0);
                for arg in self.cx.store().terms(args).to_vec() {
                    let found = self.free(arg, next)?;
                    add(&mut out, &found, 0);
                }
            }
            Term::Tuple(_, fields) | Term::List(_, fields) => {
                for field in self.cx.store().terms(fields).to_vec() {
                    let found = self.free(field, next)?;
                    add(&mut out, &found, 0);
                }
            }
            Term::Lam(telescope, body) => {
                let under = self.cx.store().telescope_len(telescope);
                let found = self.free(body, next)?;
                add(&mut out, &found, under);
            }
            Term::Let(id) => {
                let data = self.cx.store().let_data(id).ok_or(CoreError::BadId)?;
                // The value of a ghost binding is a proof, which runs nothing.
                if data.written != Written::Ghost {
                    let found = self.free(data.value, next)?;
                    add(&mut out, &found, 0);
                }
                let found = self.free(data.body, next)?;
                add(&mut out, &found, 1);
            }
            Term::Fix(id) => {
                let data = self.cx.store().fix_data(id).ok_or(CoreError::BadId)?;
                let under = self
                    .cx
                    .store()
                    .telescope_len(data.telescope)
                    .saturating_add(1);
                let found = self.free(data.body, next)?;
                add(&mut out, &found, under);
            }
            Term::Match(id) => {
                let data = self.cx.store().match_data(id).ok_or(CoreError::BadId)?;
                let found = self.free(data.scrutinee, next)?;
                add(&mut out, &found, 0);
                for branch in self.cx.store().branches(data.branches).to_vec() {
                    let under = u32::try_from(self.fields_of(data, branch.body)).unwrap_or(0);
                    let found = self.free(branch.body, next)?;
                    add(&mut out, &found, under);
                }
                if let Some(default) = data.default {
                    let found = self.free(default, next)?;
                    add(&mut out, &found, 0);
                }
            }
            _ => {}
        }
        let out = Rc::new(out);
        self.memo.insert(term, out.clone());
        Ok(out)
    }

    /// The variables a place mentions at runtime: its head and its indices.
    fn place_free(
        &mut self,
        id: PlaceId,
        origin: Origin,
        out: &mut BTreeMap<u32, Origin>,
        rec: u32,
    ) -> Result<(), CoreError> {
        let mut current = id;
        for _ in rec..MAX_DEPTH {
            match self.cx.store().place(current).ok_or(CoreError::BadId)? {
                Place::Cell(Ix(ix)) => {
                    out.entry(ix).or_insert(origin);
                    return Ok(());
                }
                Place::Val(inner) | Place::Proj(inner, ..) => current = inner,
                Place::Index(inner, index) => {
                    let found = self.free(index, rec)?;
                    for (ix, at) in found.iter() {
                        out.entry(*ix).or_insert(*at);
                    }
                    current = inner;
                }
                Place::Term(term) => {
                    let found = self.free(term, rec)?;
                    for (ix, at) in found.iter() {
                        out.entry(*ix).or_insert(*at);
                    }
                    return Ok(());
                }
                Place::Abstract(_) | Place::Static => return Ok(()),
            }
        }
        Err(CoreError::TooDeep)
    }

    /// The values alive here, by level, each with where it is next mentioned
    /// on the rest of the path.
    fn alive(&mut self, rec: u32) -> Result<BTreeMap<u32, Origin>, CoreError> {
        let mut out = BTreeMap::new();
        for later in self.rest.clone().iter().rev() {
            let found = self.free(later.term, rec)?;
            for (ix, at) in found.iter() {
                let Some(level) = later.depth.checked_sub(ix.saturating_add(1)) else {
                    continue;
                };
                if level < later.floor {
                    out.entry(level).or_insert(*at);
                }
            }
        }
        Ok(out)
    }

    // ---- the rule ----------------------------------------------------------

    /// LUS4012 when a live value other than `except` cites a cell that
    /// overlaps one of `cells` in a way `access` may not reach.
    fn rule(
        &mut self,
        cells: &[Cell],
        access: Access,
        origin: Origin,
        except: Option<Lvl>,
        rec: u32,
    ) -> Result<(), CoreError> {
        if cells.is_empty() {
            return Ok(());
        }
        let alive = self.alive(rec)?;
        for (level, next) in alive {
            let level = Lvl(level);
            if Some(level) == except {
                continue;
            }
            let Some(ty) = self.locals.ty(level).cloned() else {
                continue;
            };
            if class_at(self.cx, &self.locals, Written::None, &ty)? == Class::Zero {
                continue;
            }
            let cited = self.cites(&ty, rec)?;
            let mut hit = None;
            for one in &cited {
                if access == Access::Read && !one.writer {
                    continue;
                }
                for cell in cells {
                    if self.overlap(&one.cell, cell, rec)? {
                        hit = Some(cell.clone());
                        break;
                    }
                }
                if hit.is_some() {
                    break;
                }
            }
            let Some(cell) = hit else {
                continue;
            };
            let mut error = CheckError::new(origin, CheckCode::CellUsedWhileLent)
                .with("cell", self.cell_datum(&cell))
                .with("lent to", Datum::Name(self.name_of(level)))
                .at(next, "still used here");
            if access == Access::Free {
                error = error.note(STILL_ALIVE);
            }
            self.errors.push(error);
            return Ok(());
        }
        Ok(())
    }

    fn cell_datum(&self, cell: &Cell) -> Datum {
        let root = match cell.root {
            Root::Local(level) | Root::Abstract(level) => self.name_of(level),
        };
        let fields = cell
            .steps
            .iter()
            .filter_map(|step| match step {
                Step::Field(_, name) => Some(*name),
                _ => None,
            })
            .collect();
        Datum::Path(root, fields)
    }

    /// Whether two cells overlap: one is a prefix of the other, with no two
    /// fields apart and no two indices decided apart on the way.
    fn overlap(&mut self, one: &Cell, other: &Cell, rec: u32) -> Result<bool, CoreError> {
        if one.root != other.root {
            return Ok(false);
        }
        for (left, right) in one.steps.iter().zip(&other.steps) {
            match (left, right) {
                (Step::Field(a, _), Step::Field(b, _)) if a != b => return Ok(false),
                (Step::Index(a), Step::Index(b)) if self.apart(a, b, rec)? => return Ok(false),
                _ => {}
            }
        }
        Ok(true)
    }

    /// Two indices are apart when both are closed numbers that differ, or
    /// when a local in scope proves `Not(Eq(nat(i), nat(j)))` in either
    /// order (`lang.md` 2.10).
    fn apart(&mut self, one: &Value, other: &Value, rec: u32) -> Result<bool, CoreError> {
        let a = force_at(self.cx, one.clone(), rec)?;
        let b = force_at(self.cx, other.clone(), rec)?;
        match (&a, &b) {
            (Value::U64(x), Value::U64(y)) => return Ok(x != y),
            (Value::Nat(x), Value::Nat(y)) => return Ok(x != y),
            _ => {}
        }
        let builtins = *self.cx.signature().builtins();
        let (Some(nat), Some(eq), Some(not)) = (builtins.nat, builtins.eq, builtins.not) else {
            return Ok(false);
        };
        let forms = |value: &Value| -> Result<Vec<Value>, CoreError> {
            let mut found = vec![value.clone()];
            if let Some(of_u64) = builtins.nat_of_u64 {
                let fun = global_value(self.cx, of_u64)?;
                found.push(apply(self.cx, fun, Rc::from(vec![value.clone()]))?);
            }
            Ok(found)
        };
        let firsts = forms(&a)?;
        let seconds = forms(&b)?;
        let depth = self.locals.depth();
        let facts: Vec<Value> = (0..self.locals.len())
            .filter_map(|at| {
                self.locals
                    .ty(Lvl(u32::try_from(at).unwrap_or(u32::MAX)))
                    .cloned()
            })
            .collect();
        for left in &firsts {
            for right in &seconds {
                for (x, y) in [(left, right), (right, left)] {
                    let nat_ty = Value::TypeCon(nat, Rc::from(Vec::new()));
                    let equal = Value::TypeCon(eq, Rc::from(vec![nat_ty, x.clone(), y.clone()]));
                    let fun = global_value(self.cx, not)?;
                    let wanted = apply(self.cx, fun, Rc::from(vec![equal]))?;
                    for fact in &facts {
                        let at = ConvAt {
                            depth,
                            mode: ConvMode::Full,
                            origin: Origin::CHECKER,
                        };
                        let conv = convert_at(
                            self.cx,
                            self.levels,
                            at,
                            fact,
                            &wanted,
                            &mut NoSolving,
                            rec,
                        )?;
                        if conv.is_equal() {
                            return Ok(true);
                        }
                    }
                }
            }
        }
        Ok(false)
    }

    // ---- events ------------------------------------------------------------

    /// A runtime use of a path: a copy reads its cell, a move takes it and
    /// frees every cell behind a `Ptr` among its runtime fields.
    fn use_path(&mut self, term: TermId, origin: Origin, rec: u32) -> Result<(), CoreError> {
        let Some(cell) = self.path_cell(term, rec)? else {
            return Ok(());
        };
        let ty = type_of_at(self.cx, self.levels, &mut self.locals, term, rec)?;
        let class = class_at(self.cx, &self.locals, Written::None, &ty)?;
        let holder = match (&cell.root, cell.steps.is_empty()) {
            (Root::Local(level), true) => Some(*level),
            _ => None,
        };
        match class {
            Class::Zero => Ok(()),
            Class::Many => self.rule(&[cell], Access::Read, origin, holder, rec),
            Class::One => {
                self.rule(&[cell], Access::Write, origin, holder, rec)?;
                let mut freed = Vec::new();
                self.allocations(&ty, &mut freed, rec)?;
                let cells: Vec<Cell> = freed
                    .into_iter()
                    .map(|level| Cell::at(Root::Abstract(level)))
                    .collect();
                self.rule(&cells, Access::Free, origin, holder, rec)
            }
        }
    }

    /// Every allocation behind a `Ptr` among the runtime fields of a type, at
    /// any depth, pointees of pointees included.
    fn allocations(&mut self, ty: &Value, out: &mut Vec<Lvl>, rec: u32) -> Result<(), CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        if let Some(args) = self.ptr_args(ty, next)? {
            if let Some(level) = self.allocation(ty, next)? {
                out.push(level);
            }
            if let Some(pointee) = args.first() {
                self.allocations(pointee, out, next)?;
            }
            return Ok(());
        }
        match force_at(self.cx, ty.clone(), next)? {
            Value::TypeCon(_, args) => {
                for arg in args.iter() {
                    self.allocations(arg, out, next)?;
                }
            }
            Value::Array(parts) => self.allocations(&parts.0, out, next)?,
            Value::TupleTy(closure, _) => {
                let count = self.cx.store().telescope_len(closure.telescope);
                let fresh: Vec<Value> = (0..count).map(|_| Value::var(Lvl(u32::MAX))).collect();
                for binder in open_telescope(self.cx, &closure, &fresh, next)? {
                    if binder.written != Written::Ghost {
                        self.allocations(&binder.ty, out, next)?;
                    }
                }
            }
            _ => {}
        }
        Ok(())
    }

    /// A runtime read of a cell. A read of a `1` content moves it out.
    fn read(
        &mut self,
        term: TermId,
        place: PlaceId,
        origin: Origin,
        rec: u32,
    ) -> Result<(), CoreError> {
        let cells = self.place_cells(place, rec)?;
        let ty = type_of_at(self.cx, self.levels, &mut self.locals, term, rec)?;
        let class = class_at(self.cx, &self.locals, Written::None, &ty)?;
        if class == Class::One {
            self.through_reader(&cells, origin, "cannot be moved out of");
            self.rule(&cells, Access::Write, origin, None, rec)
        } else {
            self.rule(&cells, Access::Read, origin, None, rec)
        }
    }

    /// A write of a cell. A value written into a cell that is not a local of
    /// the frame leaves the frame with it.
    fn write(
        &mut self,
        place: PlaceId,
        value: TermId,
        origin: Origin,
        rec: u32,
    ) -> Result<(), CoreError> {
        let cells = self.place_cells(place, rec)?;
        self.through_reader(&cells, origin, "it cannot be written");
        self.rule(&cells, Access::Write, origin, None, rec)?;
        let start = self.frame().start;
        let local = !cells.is_empty()
            && cells
                .iter()
                .all(|cell| matches!(cell.root, Root::Local(level) if level.0 >= start));
        if !local {
            self.leaves(value, origin, rec)?;
        }
        Ok(())
    }

    /// A lend made here: a `mut` stands in the way of every live lend of the
    /// cell, a `ref` in the way of a live writer.
    fn lend(
        &mut self,
        kind: LendKind,
        place: PlaceId,
        origin: Origin,
        rec: u32,
    ) -> Result<(), CoreError> {
        let cells = self.place_cells(place, rec)?;
        match kind {
            LendKind::Mut => {
                self.through_reader(&cells, origin, "it cannot be lent by `mut`");
                self.rule(&cells, Access::Write, origin, None, rec)
            }
            LendKind::Ref => self.rule(&cells, Access::Read, origin, None, rec),
        }
    }

    /// LUS4010 when a cell is reached through a reader.
    fn through_reader(&mut self, cells: &[Cell], origin: Origin, what: &'static str) {
        if let Some(reader) = cells.iter().find_map(|cell| cell.via_reader) {
            let error = CheckError::new(origin, CheckCode::ReaderWritten)
                .with("reader", Datum::Name(self.name_of(reader)))
                .with("rule", Datum::Text(what));
            self.errors.push(error);
        }
    }

    /// Two lends of one cell in one call beside a `mut` (LUS4009): each
    /// argument that is a lend, a writer or reader passed on, or a path.
    fn one_call(&mut self, args: &[TermId], rec: u32) -> Result<(), CoreError> {
        let mut seen: Vec<(bool, Vec<Cell>, Origin)> = Vec::new();
        for arg in args {
            let origin = self.origin_of(*arg);
            let node = self.cx.store().term(*arg).ok_or(CoreError::BadId)?;
            let found = match node {
                Term::Lend(kind, place) => {
                    Some((kind == LendKind::Mut, self.place_cells(place, rec)?))
                }
                Term::Var(_) | Term::Proj(..) => {
                    let ty = type_of_at(self.cx, self.levels, &mut self.locals, *arg, rec)?;
                    match force_at(self.cx, ty, rec)? {
                        Value::Lent(kind, lent) => {
                            Some((kind == LendKind::Mut, self.value_cells(&lent.1, rec)?))
                        }
                        _ => self.path_cell(*arg, rec)?.map(|cell| (false, vec![cell])),
                    }
                }
                _ => None,
            };
            let Some((writer, cells)) = found else {
                continue;
            };
            let mut clash = false;
            for (other_writer, others, _) in &seen {
                if !(writer || *other_writer) {
                    continue;
                }
                for one in &cells {
                    for other in others {
                        if self.overlap(one, other, rec)? {
                            clash = true;
                        }
                    }
                }
            }
            if clash {
                let cell = cells.first().map(|cell| self.cell_datum(cell));
                let mut error = CheckError::new(origin, CheckCode::LendDoesNotMatch);
                if let Some(cell) = cell {
                    error = error.with("cell", cell);
                }
                self.errors.push(error.note(BESIDE_A_WRITER));
            }
            seen.push((writer, cells, origin));
        }
        Ok(())
    }

    /// LUS4013 when the value of a term that leaves the frame cites a cell of
    /// a local of the frame.
    fn leaves(&mut self, term: TermId, origin: Origin, rec: u32) -> Result<(), CoreError> {
        let start = self.frame().start;
        if self.locals.len() <= start as usize {
            return Ok(());
        }
        let ty = type_of_at(self.cx, self.levels, &mut self.locals, term, rec)?;
        let cited = self.cites(&ty, rec)?;
        let found = cited.into_iter().find(|one| {
            matches!(one.cell.root, Root::Local(level) if level.0 >= start && (level.0 as usize) < self.locals.len())
        });
        if let Some(one) = found {
            let error = CheckError::new(origin, CheckCode::LeavesItsFrame)
                .with("cell", self.cell_datum(&one.cell))
                .note(OUTLIVES);
            self.errors.push(error);
        }
        Ok(())
    }
}

/// The arguments of a spine of calls, in order.
fn spine_args(spine: &[Elim]) -> Vec<Value> {
    spine
        .iter()
        .filter_map(|elim| match elim {
            Elim::App(args) => Some(args.iter().cloned().collect::<Vec<_>>()),
            _ => None,
        })
        .flatten()
        .collect()
}
