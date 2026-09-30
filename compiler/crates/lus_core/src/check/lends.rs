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
//! rooted at that allocation, whatever path reaches the pointer, so a move of
//! the record that holds the `Ptr` is no move of the cell, and a move or a
//! consumption of a value frees every cell behind each `Ptr` among its
//! runtime fields. A cell behind a `Ptr` is in the heap, never in a frame.
//! A place given to a type function that does not unfold is cited as a
//! writer, since nothing says how the type lends it.
//!
//! A loop is one statement: its whole body stays on the rest of the path
//! while the body runs, so a lend used inside it is alive through every
//! turn and dies after it. A lend of a local that leaves its frame, returned,
//! written into a cell that is not the frame's, passed back to the loop by a
//! call of its name, or passed to a tail call of the definition, of one of
//! its cycle or of a local function, which reuses the frame, is LUS4013.

use std::collections::{BTreeMap, HashMap};
use std::rc::Rc;

use super::typing::{
    Locals, callee_binders_at, class_above, class_at, decided_apart, enter_branch_at,
    field_type_at, leave_branch, type_of_at,
};
use super::{CheckCode, CheckError, Datum};
use crate::conv::{ConvAt, ConvMode, NoSolving, convert_at};
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{Cx, Unfolding, eval_at, force_at, force_at_with, open_telescope, place_value};
use crate::ids::{Class, GlobalId, Ix, Lvl, Name, Origin, PlaceId, TermId};
use crate::level::LevelGraph;
use crate::term::{FixData, FixKind, LendKind, Place, Range, Term, Written};
use crate::value::{Elim, Head, MemoryHead, PlaceValue, UnfoldHead, Value};

/// What LUS4012 says of a cell that dies while a value cites it.
const STILL_ALIVE: &str = "a cell dies at `free` or at `}` only when no live value cites it";

/// What LUS4013 says (`lang.md` 4.6).
const OUTLIVES: &str = "a lend of a local never outlives it: it is not returned, stored in what \
     leaves, carried out of the body that made it, or passed to a tail call";

/// What LUS4009 says (`lang.md` 4.6).
const BESIDE_A_WRITER: &str =
    "a `mut` stands alone: no other lend or use of the same cell in the same call";

/// What LUS4013 says of a field that lends a cell an earlier field holds
/// inline (`lang.md` 4.6, "A lend into the same value").
const INLINE: &str = "a field may lend a cell an earlier field holds only behind a `Ptr`, unless \
     the record stays in a cell of the heap: a move would leave the lend at the old place";

/// What LUS4010 says of the cell of a `Mut` parameter (`lang.md` 4.6, "The
/// body").
const CALLERS: &str = "the cell of a `Mut` parameter is the caller's: it is not freed or stored";

/// How many times one type former is opened inside itself at new arguments
/// before its arguments are read as a stuck type's.
const NEW_ARGUMENTS: usize = 4;

/// Checks the lends of the body of one definition, under no binder. The
/// errors come in the order of the walk. Every body is walked: a call that
/// consumes a `Ptr` frees a cell as much as a write does.
pub fn check_body(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    body: TermId,
) -> Result<Vec<CheckError>, CoreError> {
    let mut walk = Walk {
        cx,
        levels,
        locals: Locals::new(),
        names: Vec::new(),
        aliases: BTreeMap::new(),
        lent_on: BTreeMap::new(),
        rest: Vec::new(),
        temps: Vec::new(),
        frames: vec![Frame {
            start: 0,
            self_level: None,
            is_loop: false,
            own: true,
            in_tail: false,
        }],
        params: Vec::new(),
        memo: HashMap::new(),
        classes: HashMap::new(),
        records: Vec::new(),
        fresh_types: BTreeMap::new(),
        opened: Vec::new(),
        fixes: Vec::new(),
        inline: false,
        errors: Vec::new(),
        standing: Origin::CHECKER,
        body,
        own: None,
        mentions: BTreeMap::new(),
        cycle: BTreeMap::new(),
    };
    walk.term(body, true, 0)?;
    Ok(walk.errors)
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
    /// The variable whose cell this is, when it is one: a branch field is
    /// read as the path it was bound from, and still names itself here.
    var: Option<Lvl>,
    /// The reader the path went through, when it went through one.
    via_reader: Option<Lvl>,
    /// The variables that hold a lend the path went through. An access
    /// through a lend is not in conflict with the lend (`lang.md` 4.6, "The
    /// body").
    through: Vec<Lvl>,
    /// Whether the path went behind a `Ptr`.
    in_heap: bool,
}

impl Cell {
    fn at(root: Root) -> Cell {
        Cell {
            root,
            steps: Vec::new(),
            var: None,
            via_reader: None,
            through: Vec::new(),
            in_heap: false,
        }
    }

    fn then(mut self, step: Step) -> Cell {
        self.steps.push(step);
        self.var = None;
        self
    }

    /// The variables that hold the cell, as a lend passed through it sees
    /// them.
    fn holders(&self) -> Vec<Lvl> {
        let mut out = self.through.clone();
        out.extend(self.var);
        if let Root::Local(level) = self.root {
            out.push(level);
        }
        out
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
    /// Whether the body is a loop's, whose call of its name passes the next
    /// state.
    is_loop: bool,
    /// Whether a tail position of the body is one of the body of the
    /// definition checked, where a call of it or of a definition of its
    /// cycle is a jump that reuses its frame (`lang.md` 5 and 2.14).
    own: bool,
    /// Whether the body runs in a tail position of the body around it: a
    /// loop in tail position.
    in_tail: bool,
}

/// A term that runs later on the path, under `depth` binders. Only the
/// variables below `floor` are the ones in scope now.
#[derive(Clone, Copy, Debug)]
struct Later {
    term: TermId,
    depth: u32,
    floor: u32,
}

/// What a run of terms evaluated in order makes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Made {
    /// A call: the terms are its arguments.
    Call,
    /// A tuple or an array: the terms are its fields.
    Value,
}

/// The value of an argument or a field already evaluated, alive until the
/// call or the value is made, and what its type cites.
#[derive(Clone, Debug)]
struct Temp {
    cited: Vec<Cited>,
    made: Made,
    origin: Origin,
}

/// A record whose field types are being read: the levels from `base` stand
/// for the parameters of its type, then for its fields, and `at` is its
/// cell when it is known.
#[derive(Clone, Debug)]
struct Record {
    base: u32,
    params: Vec<Value>,
    names: Vec<Name>,
    at: Option<Cell>,
}

impl Record {
    fn first(&self) -> u32 {
        let params = u32::try_from(self.params.len()).unwrap_or(u32::MAX);
        self.base.saturating_add(params)
    }

    fn end(&self) -> u32 {
        let fields = u32::try_from(self.names.len()).unwrap_or(u32::MAX);
        self.first().saturating_add(fields)
    }
}

struct Walk<'a> {
    cx: &'a mut Cx,
    levels: &'a mut LevelGraph,
    locals: Locals,
    /// The name of each binder in scope, by level.
    names: Vec<Name>,
    /// A field a branch binds from a path is that path's field.
    aliases: BTreeMap<u32, Cell>,
    /// The lend variables a local bound to a lend was lent on through, by
    /// its level. They are kept from the lend as written, since its type,
    /// once evaluated, may name the cell past them (`lang.md` 4.6, "Passing
    /// a lend on").
    lent_on: BTreeMap<u32, Vec<Lvl>>,
    /// The rest of the path, innermost last.
    rest: Vec<Later>,
    /// The arguments and fields evaluated whose call or value is not made
    /// yet, innermost last.
    temps: Vec<Temp>,
    /// The parameters of the functions the walk stands in, by level.
    params: Vec<Lvl>,
    /// The bodies the walk stands in, innermost last.
    frames: Vec<Frame>,
    /// The free runtime variables of each term, by index, each with where it
    /// is first mentioned.
    memo: HashMap<TermId, Rc<BTreeMap<u32, Origin>>>,
    /// The class of each binder of a callee whose type is closed, by the
    /// term of the callee; `None` when it is not read off.
    classes: HashMap<TermId, Option<Rc<Vec<Class>>>>,
    /// The records whose field types are being read, innermost last.
    records: Vec<Record>,
    /// The type of each variable that stands for a field of a record.
    fresh_types: BTreeMap<u32, Value>,
    /// The type formers whose fields are being read, with their arguments,
    /// so that a type that holds itself is read once.
    opened: Vec<(crate::ids::TypeConId, Vec<Value>)>,
    /// The local recursive functions whose bodies are being read.
    fixes: Vec<crate::ids::FixId>,
    /// Whether a field read since the last reset lends a cell an earlier
    /// field holds inline.
    inline: bool,
    errors: Vec<CheckError>,
    standing: Origin,
    /// The body checked, by which the definition it is the body of is found.
    body: TermId,
    /// The definition whose body is checked, once looked for.
    own: Option<Option<GlobalId>>,
    /// The definitions each definition's body mentions, once read.
    mentions: BTreeMap<GlobalId, Rc<Vec<GlobalId>>>,
    /// Whether each definition called in a tail position is in the cycle of
    /// the definition checked, once decided.
    cycle: BTreeMap<GlobalId, bool>,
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
            is_loop: false,
            own: false,
            in_tail: false,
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
        self.lent_on.retain(|level, _| *level < floor);
        self.params.retain(|level| level.0 < floor);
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
                self.in_order(&fields, Made::Value, rec)?;
            }
            Term::Repeat(_, item, _) | Term::Const(_, item) => self.term(item, false, rec)?,
            Term::Let(id) => return self.binding(id, tail, rec),
            Term::Match(id) => return self.match_on(id, tail, rec),
            Term::Lam(telescope, body) => {
                let saved = std::mem::take(&mut self.rest);
                let temps = std::mem::take(&mut self.temps);
                let here = self.locals.len();
                // The function the body of the definition is, and no other
                // lambda: the body of a lambda is never in tail position.
                let own = tail && here == 0 && self.frames.len() == 1 && self.frame().own;
                self.open(telescope, rec)?;
                self.frames.push(Frame {
                    start: u32::try_from(here).unwrap_or(u32::MAX),
                    self_level: None,
                    is_loop: false,
                    own,
                    in_tail: false,
                });
                let walked = self.term(body, true, rec);
                self.frames.pop();
                self.shrink(here);
                self.rest = saved;
                self.temps = temps;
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
            self.leaves(term, origin, "a result", rec)?;
        }
        Ok(())
    }

    /// Walks terms that run one after the other: while one runs, the ones
    /// after it are on the rest of the path, and the ones before it are
    /// temporaries alive until the call or the value is made (`lang.md` 4.6).
    fn in_order(&mut self, terms: &[TermId], made: Made, rec: u32) -> Result<(), CoreError> {
        let depth = self.depth();
        let mark = self.rest.len();
        let held = self.temps.len();
        for later in terms.iter().rev() {
            self.rest.push(Later {
                term: *later,
                depth,
                floor: depth,
            });
        }
        let mut walked = Ok(());
        for term in terms {
            self.rest.pop();
            walked = self
                .term(*term, false, rec)
                .and_then(|()| self.hold(*term, made, rec));
            if walked.is_err() {
                break;
            }
        }
        self.rest.truncate(mark);
        self.temps.truncate(held);
        walked
    }

    /// Keeps the value of a term just evaluated as a temporary, when its
    /// type cites a cell.
    fn hold(&mut self, term: TermId, made: Made, rec: u32) -> Result<(), CoreError> {
        let ty = type_of_at(self.cx, self.levels, &mut self.locals, term, rec)?;
        if class_at(self.cx, &self.locals, Written::None, &ty)? == Class::Zero {
            return Ok(());
        }
        let cited = self.cites(&ty, None, rec)?;
        if !cited.is_empty() {
            let origin = self.origin_of(term);
            self.temps.push(Temp {
                cited,
                made,
                origin,
            });
        }
        Ok(())
    }

    /// Binds the parameters of a function the walk goes into.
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
            let level = Lvl(self.depth());
            self.push_bound(ty, binder.twin_of, binder.name, rec)?;
            self.params.push(level);
            let origin = self.standing;
            self.inside_itself(level, origin, rec)?;
        }
        Ok(())
    }

    /// LUS4013 when the type of a local has a field that lends a cell an
    /// earlier field holds inline, and the local is no cell of the heap
    /// (`lang.md` 4.6, "A lend into the same value").
    fn inside_itself(&mut self, level: Lvl, origin: Origin, rec: u32) -> Result<(), CoreError> {
        let Some(ty) = self.locals.ty(level).cloned() else {
            return Ok(());
        };
        let at = self.local_cell(level);
        self.lends_into_itself(&ty, &at, origin, rec)
    }

    /// LUS4013 when a value of type `ty` stands at `at`, no cell of the
    /// heap, and a field of it lends a cell an earlier field holds inline.
    fn lends_into_itself(
        &mut self,
        ty: &Value,
        at: &Cell,
        origin: Origin,
        rec: u32,
    ) -> Result<(), CoreError> {
        self.inline = false;
        self.cites(ty, Some(at), rec)?;
        if std::mem::take(&mut self.inline) {
            let error = CheckError::new(origin, CheckCode::LeavesItsFrame)
                .with("cell", self.cell_datum(at))
                .with("lent into", Datum::Text("a field of the same record"))
                .note(INLINE);
            self.errors.push(error);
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
        let through = match self.cx.store().term(data.value) {
            Some(Term::Lend(_, place)) if class != Class::Zero => {
                let mut through: Vec<Lvl> = Vec::new();
                for cell in self.place_cells(place, rec)? {
                    through.extend(cell.through);
                }
                through
            }
            _ => Vec::new(),
        };
        let here = self.locals.len();
        self.locals
            .push_defined_twin(self.cx, ty, value, data.twin_of, rec)?;
        self.names.push(data.name);
        if !through.is_empty() {
            let level = self.depth().saturating_sub(1);
            self.lent_on.insert(level, through);
        }
        // A read has been checked where it reads, whole, out of its cell.
        let read = matches!(self.cx.store().term(data.value), Some(Term::Read(_)));
        if class != Class::Zero && !read {
            let level = Lvl(self.depth().saturating_sub(1));
            let origin = self.origin_of(data.value);
            self.inside_itself(level, origin, rec)?;
        }
        let walked = self.term(data.body, tail, rec);
        self.shrink(here);
        walked
    }

    fn match_on(&mut self, id: crate::ids::MatchId, tail: bool, rec: u32) -> Result<(), CoreError> {
        let data = self.cx.store().match_data(id).ok_or(CoreError::BadId)?;
        let scrutinee = self.path_cell(data.scrutinee, rec)?;
        let depth = self.depth();
        let mark = self.rest.len();
        let branches = self.cx.store().branches(data.branches).to_vec();
        // Every branch and the catch-all run after the scrutinee, so what
        // any of them mentions is alive while it runs; a branch mentions
        // its own fields under them.
        for branch in &branches {
            let fields = u32::try_from(self.fields_of(data, branch.body)).unwrap_or(0);
            self.rest.push(Later {
                term: branch.body,
                depth: depth.saturating_add(fields),
                floor: depth,
            });
        }
        if let Some(default) = data.default {
            self.rest.push(Later {
                term: default,
                depth,
                floor: depth,
            });
        }
        // A `match` on a path reads its tag and moves nothing: each field it
        // binds names that path's field, and is moved where it is used.
        let walked = match &scrutinee {
            Some(cell) => {
                let origin = self.origin_of(data.scrutinee);
                let holder: Vec<Lvl> = cell.var.into_iter().collect();
                self.rule(
                    std::slice::from_ref(cell),
                    Access::Read,
                    "read",
                    origin,
                    &holder,
                    rec,
                )
            }
            None => self.term(data.scrutinee, false, rec),
        };
        self.rest.truncate(mark);
        walked?;
        for branch in branches {
            let here = self.locals.len();
            let entered =
                enter_branch_at(self.cx, self.levels, &mut self.locals, data, branch, rec)?;
            let names = self.branch_names(branch);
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
                self.in_order(&args, Made::Call, rec)?;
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
                    is_loop: false,
                    own: false,
                    in_tail: false,
                });
                let walked = self.term(body, true, rec);
                self.frames.pop();
                self.shrink(here);
                walked?;
                if tail {
                    self.leaves(term, origin, "a result", rec)?;
                }
                return Ok(());
            }
            Term::Fix(id) => {
                let data = self.cx.store().fix_data(id).ok_or(CoreError::BadId)?;
                if data.kind == FixKind::Loop {
                    self.in_order(&args, Made::Call, rec)?;
                    return self.fix(&data, tail, term, rec);
                }
            }
            _ => {}
        }
        // The runtime arguments, in order; an erased one runs nothing.
        let runtime = self.runtime_args(fun, &args, rec)?;
        self.in_order(&runtime, Made::Call, rec)?;
        self.one_call(&runtime, rec)?;
        let jump = if tail { self.jump(head)? } else { None };
        if let Some((start, into)) = jump {
            // The next turn of a loop, and a tail call of the function itself
            // or of a definition of its cycle, run in the same frame, so the
            // locals of this one are gone when it starts (`lang.md` 4.6 and
            // 5).
            for arg in runtime {
                let at = self.origin_of(arg);
                self.leaves_from(arg, at, into, start, rec)?;
            }
        } else if tail {
            self.leaves(term, origin, "a result", rec)?;
        }
        Ok(())
    }

    /// Where the frame a call in tail position jumps back into starts, and
    /// what the call is, when it is a jump: a call of the name of a loop or
    /// of a local function the walk stands in, through loops in tail
    /// position, or a call of the definition checked or of one of its cycle
    /// in a tail position of its own body (`lang.md` 5 and 2.14).
    fn jump(&mut self, head: Term) -> Result<Option<(u32, &'static str)>, CoreError> {
        match head {
            Term::Var(ix) => {
                let Some(level) = Lvl::of_index(self.locals.depth(), ix) else {
                    return Ok(None);
                };
                for frame in self.frames.iter().rev() {
                    if frame.self_level == Some(level) {
                        let into = if frame.is_loop {
                            "a loop state"
                        } else {
                            "a tail call"
                        };
                        return Ok(Some((frame.start, into)));
                    }
                    // Only a loop in tail position leaves the tail of its body
                    // in the tail of the body around it.
                    if !(frame.is_loop && frame.in_tail) {
                        return Ok(None);
                    }
                }
                Ok(None)
            }
            Term::Global(id) if self.frame().own => {
                Ok(self.in_cycle(id)?.then_some((0, "a tail call")))
            }
            _ => Ok(None),
        }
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
            Some((
                std::mem::take(&mut self.rest),
                std::mem::take(&mut self.temps),
            ))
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
        // A loop in tail position runs in the frame around it, so the tail
        // positions of its body are those of that frame (`lang.md` 2.14).
        let own = inline && tail && self.frame().own;
        self.frames.push(Frame {
            start,
            self_level: Some(self_level),
            is_loop: inline,
            own,
            in_tail: inline && tail,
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
        if let Some((rest, temps)) = saved {
            self.rest = rest;
            self.temps = temps;
        }
        walked?;
        if inline && tail {
            self.leaves(term, origin, "a result", rec)?;
        }
        Ok(())
    }

    // ---- the cycle ---------------------------------------------------------

    /// Whether `callee` is the definition checked or one of its cycle of
    /// forward declarations: its body mentions the definition checked, at
    /// any depth of mentions (`lang.md` 5). A body that is no definition's
    /// has no cycle.
    fn in_cycle(&mut self, callee: GlobalId) -> Result<bool, CoreError> {
        if let Some(known) = self.cycle.get(&callee) {
            return Ok(*known);
        }
        let own = match self.own {
            Some(own) => own,
            None => {
                let count = self.cx.signature().global_count();
                let found = (0..count).map(GlobalId::new).find(|id| {
                    self.cx
                        .signature()
                        .global(*id)
                        .is_some_and(|decl| decl.body == Some(self.body))
                });
                self.own = Some(found);
                found
            }
        };
        let Some(own) = own else {
            return Ok(false);
        };
        let mut seen = vec![callee];
        let mut todo = vec![callee];
        let mut found = false;
        while let Some(at) = todo.pop() {
            if at == own {
                found = true;
                break;
            }
            for next in self.mentions_of(at)?.iter() {
                if !seen.contains(next) {
                    seen.push(*next);
                    todo.push(*next);
                }
            }
        }
        self.cycle.insert(callee, found);
        Ok(found)
    }

    /// The definitions the body of a definition mentions.
    fn mentions_of(&mut self, id: GlobalId) -> Result<Rc<Vec<GlobalId>>, CoreError> {
        if let Some(known) = self.mentions.get(&id) {
            return Ok(known.clone());
        }
        let body = self.cx.signature().global(id).and_then(|decl| decl.body);
        let found = Rc::new(match body {
            Some(body) => global_mentions(self.cx, body)?,
            None => Vec::new(),
        });
        self.mentions.insert(id, found.clone());
        Ok(found)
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
        let mut cell = match self.aliases.get(&level.0) {
            Some(cell) => cell.clone(),
            None => Cell::at(Root::Local(level)),
        };
        cell.var = Some(level);
        cell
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
        let before = outer.iter().find_map(|cell| cell.via_reader);
        let mut through: Vec<Lvl> = outer.iter().flat_map(|cell| cell.through.clone()).collect();
        match force_at(self.cx, ty.clone(), rec)? {
            Value::Lent(kind, lent) => {
                let mut cells = self.value_cells(&lent.1, rec)?;
                // Whatever holds the lend is its reader when it is a `Ref`,
                // wherever it stands: a variable, a field, an element.
                let reader = match kind {
                    LendKind::Ref => Some(
                        outer
                            .iter()
                            .find_map(|cell| match cell.root {
                                Root::Local(level) | Root::Abstract(level) => {
                                    cell.var.or(Some(level))
                                }
                            })
                            .unwrap_or(Lvl(u32::MAX)),
                    ),
                    LendKind::Mut => None,
                };
                for cell in &outer {
                    for holder in cell.holders() {
                        through.push(holder);
                        if let Some(before) = self.lent_on.get(&holder.0) {
                            through.extend(before.iter().copied());
                        }
                    }
                }
                for cell in &mut cells {
                    cell.via_reader = cell.via_reader.or(before).or(reader);
                    cell.through.extend(through.iter().copied());
                    cell.var = None;
                }
                Ok(cells)
            }
            other => {
                let mut cells = match self.allocation(&other, rec)? {
                    Some(level) => vec![Cell::at(Root::Abstract(level))],
                    None => outer
                        .into_iter()
                        .map(|cell| cell.then(Step::Deref))
                        .collect(),
                };
                for cell in &mut cells {
                    cell.via_reader = cell.via_reader.or(before);
                    cell.through.clone_from(&through);
                    cell.in_heap = true;
                }
                Ok(cells)
            }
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
            PlaceValue::Cell(level) => match self.record_of(level.0, self.records.len()) {
                Some(_) => vec![Cell::at(Root::Local(*level))],
                None => vec![self.local_cell(*level)],
            },
            PlaceValue::Abstract(value) => match force_at(self.cx, value.clone(), next)? {
                Value::Rigid(Head::Var(level), spine) if spine.is_empty() => {
                    vec![Cell::at(Root::Abstract(level))]
                }
                Value::Place(inner) => self.value_cells(&inner, next)?,
                _ => Vec::new(),
            },
            PlaceValue::Val(inner) => {
                let outer = self.value_cells(inner, next)?;
                // The type the cell holds says where it points: the cell
                // behind a `Ptr` that names its allocation is that
                // allocation, whatever path reaches the pointer.
                let held = self.held_at(inner, next)?;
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

    /// The type of what the cell a place value names holds, when the path
    /// to it says it: a variable's type, a field of it, an element of it, or
    /// what a pointer or a lend in it points to.
    fn held_at(&mut self, place: &PlaceValue, rec: u32) -> Result<Option<Value>, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        Ok(match place {
            PlaceValue::Cell(level) => match self.record_of(level.0, self.records.len()) {
                Some(_) => self.fresh_types.get(&level.0).cloned(),
                None => self.locals.ty(*level).cloned(),
            },
            PlaceValue::Proj(inner, field, _) => {
                let Some(ty) = self.held_at(inner, next)? else {
                    return Ok(None);
                };
                // An earlier field stands for its content where a later one
                // depends on it.
                let content = Value::Rigid(
                    Head::Memory(Rc::new(MemoryHead::Read((**inner).clone()))),
                    Vec::new(),
                );
                match field_type_at(self.cx, &content, &ty, *field, next) {
                    Ok((_, ty)) => Some(ty),
                    // A path through a type that has no such field names no
                    // cell the type can tell.
                    Err(CoreError::Malformed) => None,
                    Err(error) => return Err(error),
                }
            }
            PlaceValue::Index(inner, _) => match self.held_at(inner, next)? {
                Some(ty) => match force_at(self.cx, ty, next)? {
                    Value::Array(parts) => Some(parts.0.clone()),
                    _ => None,
                },
                None => None,
            },
            PlaceValue::Val(inner) => match self.held_at(inner, next)? {
                Some(ty) => match force_at(self.cx, ty.clone(), next)? {
                    Value::Lent(_, lent) => Some(lent.0.clone()),
                    _ => self
                        .ptr_args(&ty, next)?
                        .and_then(|args| args.first().cloned()),
                },
                None => None,
            },
            PlaceValue::Abstract(_) | PlaceValue::Term(_) | PlaceValue::Static => None,
        })
    }

    /// The cells a place given by a term names: the place it evaluates to, or
    /// every place a stuck `match` of places may give, read by its branches
    /// without unfolding, as a stuck type is: a function of places that
    /// recurses on a variable would unfold without end.
    fn term_place(&mut self, value: &Value, rec: u32) -> Result<Vec<Cell>, CoreError> {
        match force_at(self.cx, value.clone(), rec)? {
            Value::Place(inner) => self.value_cells(&inner, rec),
            stuck @ Value::Rigid(_, _) if is_stuck(&stuck) => {
                let mut out = Vec::new();
                let mut seen = Vec::new();
                self.stuck_cites(&stuck, &mut out, &mut seen, rec)?;
                Ok(out.into_iter().map(|one| one.cell).collect())
            }
            _ => Ok(Vec::new()),
        }
    }

    /// The value of each branch of a stuck `match`, its fields left unknown.
    /// A branch that gives a place of the scope around the `match`, or a
    /// type that cites one, names it whatever the fields are.
    fn branch_values(
        &mut self,
        id: crate::ids::MatchId,
        env: &crate::value::Env,
        rec: u32,
    ) -> Result<Vec<Value>, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let data = self.cx.store().match_data(id).ok_or(CoreError::BadId)?;
        let mut bodies: Vec<TermId> = self
            .cx
            .store()
            .branches(data.branches)
            .iter()
            .map(|branch| branch.body)
            .collect();
        bodies.extend(data.default);
        let mut values = Vec::new();
        for body in bodies {
            let fields = u32::try_from(self.fields_of(data, body)).unwrap_or(0);
            let env = env.extend((0..fields).map(|_| Value::var(Lvl(u32::MAX))));
            // A branch that cannot be read is an error, not a branch that
            // cites nothing: what it cites would be lost.
            let value = match self.cx.store().term(body) {
                Some(Term::Place(place)) => {
                    let place = self.cx.store().place(place).ok_or(CoreError::BadId)?;
                    Value::Place(Rc::new(place_value(self.cx, &env, place, rec)?))
                }
                _ => eval_at(self.cx, &env, body, rec)?,
            };
            values.push(value);
        }
        Ok(values)
    }

    /// The names of the binders a branch brings in scope: the names its
    /// pattern gives, and past them the declared names of the constructor's
    /// fields, then the hypotheses.
    fn branch_names(&self, branch: crate::term::BranchData) -> Vec<Name> {
        let store = self.cx.store();
        let mut names = store.names(branch.names).to_vec();
        if let Some(ctor) = branch.ctor
            && let Some(decl) = self.cx.signature().ctor(ctor)
            && let Some(fields) = store.telescope(decl.fields)
        {
            names.extend(fields.iter().skip(names.len()).map(|field| field.name));
        }
        if let Some(hypotheses) = store.telescope(branch.hypotheses) {
            names.extend(hypotheses.iter().map(|binder| binder.name));
        }
        names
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

    /// Every cell a type cites, with whether it cites it as a writer. `at` is
    /// the cell a value of the type stands in, when it is known: a field of a
    /// record there that lends an earlier field names that field's cell.
    fn cites(&mut self, ty: &Value, at: Option<&Cell>, rec: u32) -> Result<Vec<Cited>, CoreError> {
        let mut out = Vec::new();
        let mut seen = Vec::new();
        self.cites_into(ty, at, &mut out, &mut seen, rec)?;
        Ok(out)
    }

    fn cites_into(
        &mut self,
        ty: &Value,
        at: Option<&Cell>,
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
                let cells = self.value_cells(&lent.1, next)?;
                self.cites_into(&lent.0, cells.first(), out, seen, next)?;
                for cell in cells {
                    if let Root::Local(level) = cell.root {
                        self.var_cites(level, out, seen, next)?;
                    }
                    self.cite(cell, kind == LendKind::Mut, out, next)?;
                }
            }
            // A type stuck on a `match` is not unfolded: a type function that
            // recurses on a variable would unfold without end.
            stuck @ Value::Rigid(_, _) if is_stuck(&stuck) => {
                self.stuck_cites(&stuck, out, seen, next)?;
            }
            Value::Rigid(head, spine) => {
                match &head {
                    Head::Var(level) => self.var_cites(*level, out, seen, next)?,
                    // A local function that never unfolds is read as a
                    // stuck one is.
                    Head::Fix(id, env) => {
                        self.env_cites(env, out, seen, next)?;
                        self.fix_cites(*id, env, out, seen, next)?;
                    }
                    _ => {}
                }
                let is_ptr = matches!(head, Head::Global(id) if Some(id) == ptr);
                // What a pointer points to stands in the cell behind it.
                let behind = if is_ptr {
                    let rebuilt = Value::Rigid(head, spine.clone());
                    let outer: Vec<Cell> = at.cloned().into_iter().collect();
                    self.pointee(&rebuilt, outer, next)?.into_iter().next()
                } else {
                    None
                };
                for elim in spine.iter() {
                    if let Elim::App(args) = elim {
                        for (number, arg) in args.iter().enumerate() {
                            // A `Ptr`'s allocation names no lend.
                            if is_ptr && number == 3 {
                                continue;
                            }
                            if is_ptr {
                                let cell = behind.as_ref().filter(|_| number == 0);
                                self.cites_into(arg, cell, out, seen, next)?;
                            } else {
                                self.opaque_arg(arg, out, seen, next)?;
                            }
                        }
                    }
                }
            }
            // The arguments of a type former cite nothing by themselves: a
            // lend in a ghost position locks nothing (`lang.md` 2.10). Only
            // the runtime fields, read under the arguments, cite.
            Value::TypeCon(id, args) => self.ctor_fields(id, &args, at, out, seen, next)?,
            Value::Ctor(_, args) => {
                for arg in args.iter() {
                    self.cites_into(arg, None, out, seen, next)?;
                }
            }
            Value::Array(parts) => {
                // An element is at an index nothing decides apart from another.
                let element =
                    at.map(|cell| cell.clone().then(Step::Index(Value::var(Lvl(u32::MAX)))));
                self.cites_into(&parts.0, element.as_ref(), out, seen, next)?;
            }
            Value::TupleTy(closure, _) => {
                // A field stands at the level of its place in the telescope,
                // just past what the type was made under.
                let count = self.cx.store().telescope_len(closure.telescope);
                let base = closure.env.len();
                let fresh: Vec<Value> = (0..count)
                    .map(|k| Value::var(Lvl(base.saturating_add(k))))
                    .collect();
                let opened = open_telescope(self.cx, &closure, &fresh, next)?;
                let record = Record {
                    base,
                    params: Vec::new(),
                    names: Vec::new(),
                    at: at.cloned(),
                };
                self.fields(record, &opened, out, seen, next)?;
            }
            Value::Place(place) => {
                for cell in self.value_cells(&place, next)? {
                    self.cite(cell, false, out, next)?;
                }
            }
            // A function type cites no cell: a lambda captures no lend.
            _ => {}
        }
        Ok(())
    }

    /// What an argument of a type function that does not unfold cites. A
    /// place given to it, or a variable of type `Place`, is cited as a
    /// writer: nothing says how the type lends it, as for a stuck type
    /// (`lang.md` 4.6).
    fn opaque_arg(
        &mut self,
        arg: &Value,
        out: &mut Vec<Cited>,
        seen: &mut Vec<Lvl>,
        rec: u32,
    ) -> Result<(), CoreError> {
        match force_at(self.cx, arg.clone(), rec)? {
            Value::Place(place) => {
                for cell in self.value_cells(&place, rec)? {
                    if let Root::Local(level) = cell.root {
                        self.var_cites(level, out, seen, rec)?;
                    }
                    self.cite(cell, true, out, rec)?;
                }
                Ok(())
            }
            Value::Rigid(Head::Var(level), spine) if spine.is_empty() => {
                self.var_cites(level, out, seen, rec)?;
                if self.names_a_place(level, rec)? {
                    self.cite(Cell::at(Root::Abstract(level)), true, out, rec)?;
                }
                Ok(())
            }
            other => self.cites_into(&other, None, out, seen, rec),
        }
    }

    /// The level past every variable in scope, locals and the parameters and
    /// fields of the records being read.
    fn top(&self) -> u32 {
        self.records
            .iter()
            .map(|record| record.end())
            .fold(self.depth(), u32::max)
    }

    /// The record being read whose parameters or fields a level stands for,
    /// innermost first, among the first `below` records.
    fn record_of(&self, level: u32, below: usize) -> Option<usize> {
        let records = self.records.get(..below)?;
        records
            .iter()
            .rposition(|record| level >= record.base && level < record.end())
    }

    /// The runtime fields of every constructor of the type former `id` at
    /// `args`: a value of the type holds them, so it cites what their types
    /// name, the parameters as the arguments (`lang.md` 2.10).
    fn ctor_fields(
        &mut self,
        id: crate::ids::TypeConId,
        args: &[Value],
        at: Option<&Cell>,
        out: &mut Vec<Cited>,
        seen: &mut Vec<Lvl>,
        rec: u32,
    ) -> Result<(), CoreError> {
        let Some(decl) = self.cx.signature().type_con(id).cloned() else {
            return Err(CoreError::BadId);
        };
        let count = self.cx.store().telescope_len(decl.params) as usize;
        let mut params: Vec<Value> = Vec::with_capacity(count);
        for arg in args.iter().take(count) {
            params.push(force_at(self.cx, arg.clone(), rec)?);
        }
        // A type met again with the same arguments is the type that holds
        // itself: it cites what its first opening cites. Met with other
        // arguments, it is another type, and its fields are read again.
        if self.opened_before(id, &params, rec)? {
            return Ok(());
        }
        // A type that holds itself at ever new arguments would be opened
        // without end: past a few openings, it cites every place its
        // arguments name, as a writer, as a stuck type does.
        let times = self.opened.iter().filter(|(other, _)| *other == id).count();
        if times >= NEW_ARGUMENTS {
            for param in &params {
                self.stuck_cites(param, out, seen, rec)?;
            }
            return Ok(());
        }
        // The fields stand past every variable in scope, so that a level
        // names one of them and nothing else.
        let base = self.top();
        let env = crate::value::Env::empty()
            .extend((0..base).map(|_| Value::var(Lvl(u32::MAX))))
            .extend(params.iter().cloned());
        let first = base.saturating_add(u32::try_from(count).unwrap_or(u32::MAX));
        self.opened.push((id, params.clone()));
        let mut done = Ok(());
        for ctor in &decl.ctors {
            let Some(fields) = self.cx.signature().ctor(*ctor).map(|decl| decl.fields) else {
                done = Err(CoreError::BadId);
                break;
            };
            let Some(body) = self
                .cx
                .store()
                .telescope(fields)
                .and_then(|list| list.first())
                .map(|binder| binder.ty)
            else {
                continue;
            };
            let closure = crate::value::Closure {
                env: env.clone(),
                telescope: fields,
                body,
            };
            let len = self.cx.store().telescope_len(fields);
            let fresh: Vec<Value> = (0..len)
                .map(|k| Value::var(Lvl(first.saturating_add(k))))
                .collect();
            let record = Record {
                base,
                params: params.clone(),
                names: Vec::new(),
                at: at.cloned(),
            };
            done = open_telescope(self.cx, &closure, &fresh, rec)
                .and_then(|opened| self.fields(record, &opened, out, seen, rec));
            if done.is_err() {
                break;
            }
        }
        self.opened.pop();
        done
    }

    /// Whether the type former `id` is being read already at the same
    /// arguments.
    fn opened_before(
        &mut self,
        id: crate::ids::TypeConId,
        params: &[Value],
        rec: u32,
    ) -> Result<bool, CoreError> {
        let depth = Lvl(self.top());
        let at = ConvAt {
            depth,
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        for (other, before) in self.opened.clone() {
            if other != id || before.len() != params.len() {
                continue;
            }
            let mut same = true;
            for (one, two) in params.iter().zip(&before) {
                let answer = convert_at(self.cx, self.levels, at, one, two, &mut NoSolving, rec)?;
                if !answer.is_equal() {
                    same = false;
                    break;
                }
            }
            if same {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// The runtime fields of a record, each field standing as the level just
    /// past the one before it in the types of the fields after it.
    fn fields(
        &mut self,
        mut record: Record,
        opened: &[crate::eval::OpenBinder],
        out: &mut Vec<Cited>,
        seen: &mut Vec<Lvl>,
        rec: u32,
    ) -> Result<(), CoreError> {
        record.names = opened.iter().map(|binder| binder.name).collect();
        let first = record.first();
        let at = record.at.clone();
        let mut types = Vec::with_capacity(opened.len());
        for (k, binder) in opened.iter().enumerate() {
            let level = first.saturating_add(u32::try_from(k).unwrap_or(u32::MAX));
            types.push(self.fresh_types.insert(level, binder.ty.clone()));
        }
        let names = record.names.clone();
        self.records.push(record);
        let mut done = Ok(());
        for (k, binder) in opened.iter().enumerate() {
            // A ghost field, or a proof, holds no lend at runtime and locks
            // nothing.
            let class = class_at(self.cx, &self.locals, binder.written, &binder.ty);
            if matches!(class, Ok(Class::Zero)) {
                continue;
            }
            let number = u32::try_from(k).unwrap_or(u32::MAX);
            let name = names.get(k).copied().unwrap_or(Name(0));
            let cell = at
                .as_ref()
                .map(|cell| cell.clone().then(Step::Field(number, name)));
            done = self.cites_into(&binder.ty, cell.as_ref(), out, seen, rec);
            if done.is_err() {
                break;
            }
        }
        self.records.pop();
        // A record read inside another one may stand at the same levels.
        for (k, before) in types.into_iter().enumerate() {
            let level = first.saturating_add(u32::try_from(k).unwrap_or(u32::MAX));
            match before {
                Some(ty) => self.fresh_types.insert(level, ty),
                None => self.fresh_types.remove(&level),
            };
        }
        done
    }

    /// Adds a cited cell, read back from the records being read: a variable
    /// that stands for a parameter is the argument, and one that stands for
    /// an earlier field is that field's cell in the record. A field that
    /// lends a cell an earlier field holds inline is marked unless the
    /// record stands behind a `Ptr` (`lang.md` 4.6, "A lend into the same
    /// value"); the cell of a record whose place is not known is named by
    /// nothing else, and is left out.
    fn cite(
        &mut self,
        cell: Cell,
        writer: bool,
        out: &mut Vec<Cited>,
        rec: u32,
    ) -> Result<(), CoreError> {
        let mut todo = vec![(cell, self.records.len())];
        let mut budget = MAX_DEPTH;
        while let Some((mut cell, below)) = todo.pop() {
            budget = budget.saturating_sub(1);
            if budget == 0 {
                return Err(CoreError::TooDeep);
            }
            let level = match cell.root {
                Root::Local(level) | Root::Abstract(level) => level.0,
            };
            let Some(index) = self.record_of(level, below) else {
                out.push(Cited { cell, writer });
                continue;
            };
            let Some(record) = self.records.get(index).cloned() else {
                continue;
            };
            let number = level.saturating_sub(record.base) as usize;
            if let Some(arg) = record.params.get(number) {
                // A parameter a cell is rooted at is a `Place`, so a
                // variable given for it is one too.
                let cells = match force_at(self.cx, arg.clone(), rec)? {
                    Value::Rigid(Head::Var(var), spine) if spine.is_empty() => {
                        vec![Cell::at(Root::Abstract(var))]
                    }
                    Value::Place(place) => self.value_cells(&place, rec)?,
                    Value::Lent(_, lent) => self.value_cells(&lent.1, rec)?,
                    _ => Vec::new(),
                };
                for mut found in cells {
                    found.steps.extend(cell.steps.iter().cloned());
                    found.in_heap = found.in_heap || cell.in_heap;
                    todo.push((found, index));
                }
                continue;
            }
            let k = number.saturating_sub(record.params.len());
            let name = record.names.get(k).copied().unwrap_or(Name(0));
            let record_in_heap = record.at.as_ref().is_some_and(|at| at.in_heap);
            if !cell.in_heap && !record_in_heap {
                self.inline = true;
            }
            let Some(at) = record.at else {
                continue;
            };
            let k = u32::try_from(k).unwrap_or(u32::MAX);
            let mut moved = at.then(Step::Field(k, name));
            moved.steps.append(&mut cell.steps);
            moved.in_heap = moved.in_heap || cell.in_heap;
            moved.through = cell.through;
            todo.push((moved, index));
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
        if seen.contains(&level) || self.record_of(level.0, self.records.len()).is_some() {
            return Ok(());
        }
        seen.push(level);
        if let Some(ty) = self.locals.ty(level).cloned() {
            let at = self.local_cell(level);
            self.cites_into(&ty, Some(&at), out, seen, rec)?;
        }
        Ok(())
    }

    /// What a type stuck on a `match` cites, read without unfolding it: a
    /// type function that recurses on a variable would unfold without end.
    /// It cites every place the values in it name, as a writer since nothing
    /// says how the type uses it, every lend written in a branch of it, and
    /// every cell the types of the variables in it cite (`lang.md` 4.6). A
    /// call in it is read as its arguments, and never opened.
    fn stuck_cites(
        &mut self,
        value: &Value,
        out: &mut Vec<Cited>,
        seen: &mut Vec<Lvl>,
        rec: u32,
    ) -> Result<(), CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let ptr = self.cx.signature().builtins().ptr;
        match force_at_with(self.cx, value.clone(), next, Unfolding::No)? {
            Value::Lent(kind, lent) => {
                for cell in self.value_cells(&lent.1, next)? {
                    if let Root::Local(level) = cell.root {
                        self.var_cites(level, out, seen, next)?;
                    }
                    self.cite(cell, kind == LendKind::Mut, out, next)?;
                }
                self.stuck_cites(&lent.0, out, seen, next)?;
            }
            Value::Place(place) => {
                for cell in self.value_cells(&place, next)? {
                    if let Root::Local(level) = cell.root {
                        self.var_cites(level, out, seen, next)?;
                    }
                    self.cite(cell, true, out, next)?;
                }
            }
            Value::Rigid(head, spine) => {
                let is_ptr = matches!(head, Head::Global(id) if Some(id) == ptr);
                match head {
                    Head::Var(level) => {
                        self.var_cites(level, out, seen, next)?;
                        if self.names_a_place(level, next)? {
                            let cell = Cell::at(Root::Abstract(level));
                            self.cite(cell, true, out, next)?;
                        }
                    }
                    Head::Fix(id, env) => {
                        self.env_cites(&env, out, seen, next)?;
                        self.fix_cites(id, &env, out, seen, next)?;
                    }
                    Head::Memory(waits) => {
                        for one in waits.values() {
                            self.stuck_cites(&one, out, seen, next)?;
                        }
                    }
                    Head::Global(_) | Head::Decided(_) => {}
                }
                self.spine_cites(&spine, is_ptr, out, seen, next)?;
            }
            Value::Unfold(head, spine, _) => {
                let is_ptr = matches!(head, UnfoldHead::Global(id) if Some(id) == ptr);
                if let UnfoldHead::Fix(id, env) = &head {
                    self.env_cites(env, out, seen, next)?;
                    self.fix_cites(*id, env, out, seen, next)?;
                }
                self.spine_cites(&spine, is_ptr, out, seen, next)?;
            }
            Value::Flex(_, spine) => self.spine_cites(&spine, false, out, seen, next)?,
            Value::TypeCon(_, args) | Value::Ctor(_, args) | Value::Tuple(_, args) => {
                for arg in args.iter() {
                    self.stuck_cites(arg, out, seen, next)?;
                }
            }
            Value::Array(parts) => {
                self.stuck_cites(&parts.0, out, seen, next)?;
                self.stuck_cites(&parts.1, out, seen, next)?;
            }
            Value::TupleTy(closure, _) => {
                // The fields name nothing a caller holds: they stand as
                // variables nothing is known of.
                let count = self.cx.store().telescope_len(closure.telescope);
                let fresh: Vec<Value> = (0..count).map(|_| Value::var(Lvl(u32::MAX))).collect();
                for binder in open_telescope(self.cx, &closure, &fresh, next)? {
                    self.stuck_cites(&binder.ty, out, seen, next)?;
                }
            }
            // A function type cites no cell: a lambda captures no lend.
            _ => {}
        }
        Ok(())
    }

    /// What the eliminations waiting on a stuck value cite: every argument,
    /// and every branch of a `match`, each as it stands.
    fn spine_cites(
        &mut self,
        spine: &[Elim],
        is_ptr: bool,
        out: &mut Vec<Cited>,
        seen: &mut Vec<Lvl>,
        rec: u32,
    ) -> Result<(), CoreError> {
        for elim in spine {
            match elim {
                Elim::App(args) => {
                    for (number, arg) in args.iter().enumerate() {
                        // A `Ptr`'s allocation names no lend.
                        if is_ptr && number == 3 {
                            continue;
                        }
                        self.stuck_cites(arg, out, seen, rec)?;
                    }
                }
                Elim::Match(id, env) => {
                    for branch in self.branch_values(*id, env, rec)? {
                        self.stuck_cites(&branch, out, seen, rec)?;
                    }
                }
                Elim::Proj(..) => {}
            }
        }
        Ok(())
    }

    /// What the values a local recursive function was made under cite.
    fn env_cites(
        &mut self,
        env: &crate::value::Env,
        out: &mut Vec<Cited>,
        seen: &mut Vec<Lvl>,
        rec: u32,
    ) -> Result<(), CoreError> {
        for k in 0..env.len() {
            if let Some(one) = env.at_level(Lvl(k)).cloned() {
                self.stuck_cites(&one, out, seen, rec)?;
            }
        }
        Ok(())
    }

    /// What the body of a local recursive function cites, read once, its
    /// parameters left unknown: a place it names of a local around it is
    /// cited, not only the values it was made under (`lang.md` 4.6).
    fn fix_cites(
        &mut self,
        id: crate::ids::FixId,
        env: &crate::value::Env,
        out: &mut Vec<Cited>,
        seen: &mut Vec<Lvl>,
        rec: u32,
    ) -> Result<(), CoreError> {
        if self.fixes.contains(&id) {
            return Ok(());
        }
        let data = self.cx.store().fix_data(id).ok_or(CoreError::BadId)?;
        let count = self.cx.store().telescope_len(data.telescope);
        // The function stands for itself as a head that never unfolds, so a
        // call of itself in the body is read as its arguments.
        let itself = Value::Rigid(Head::Fix(id, env.clone()), Vec::new());
        let body_env = env
            .extend((0..count).map(|_| Value::var(Lvl(u32::MAX))))
            .extend([itself]);
        self.fixes.push(id);
        let done = eval_at(self.cx, &body_env, data.body, rec)
            .and_then(|body| self.stuck_cites(&body, out, seen, rec));
        self.fixes.pop();
        done
    }

    /// Whether a variable is a `Place`: a local of that type, a field of a
    /// record being read of that type, or a parameter of one given a place.
    fn names_a_place(&mut self, level: Lvl, rec: u32) -> Result<bool, CoreError> {
        let Some(place) = self.cx.signature().builtins().place else {
            return Ok(false);
        };
        let mut level = level;
        let mut below = self.records.len();
        for _ in rec..MAX_DEPTH {
            let ty = match self.record_of(level.0, below) {
                Some(index) => {
                    let Some(record) = self.records.get(index) else {
                        return Ok(false);
                    };
                    let number = level.0.saturating_sub(record.base) as usize;
                    match record.params.get(number).cloned() {
                        Some(arg) => match force_at(self.cx, arg, rec)? {
                            Value::Place(_) => return Ok(true),
                            Value::Rigid(Head::Var(var), spine) if spine.is_empty() => {
                                level = var;
                                below = index;
                                continue;
                            }
                            _ => return Ok(false),
                        },
                        None => self.fresh_types.get(&level.0).cloned(),
                    }
                }
                None => self.locals.ty(level).cloned(),
            };
            let Some(ty) = ty else {
                return Ok(false);
            };
            return Ok(matches!(
                force_at(self.cx, ty, rec)?,
                Value::Rigid(Head::Global(id), spine) if id == place && spine.is_empty()
            ));
        }
        Err(CoreError::TooDeep)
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
                let args = self.cx.store().terms(args).to_vec();
                let classes = self.closed_classes(fun, args.len(), next);
                for (number, arg) in args.into_iter().enumerate() {
                    // An argument to a binder of class `0` is erased: what it
                    // mentions is no runtime mention (`lang.md` 4.6, "Alive").
                    let erased = classes
                        .as_ref()
                        .is_some_and(|classes| classes.get(number) == Some(&Class::Zero));
                    if erased {
                        continue;
                    }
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

    /// The class of each binder of a callee whose type is closed, a global or
    /// a constructor, called with `count` arguments. `None` when it is not
    /// read off, and then every argument counts as a runtime mention.
    fn closed_classes(&mut self, fun: TermId, count: usize, rec: u32) -> Option<Rc<Vec<Class>>> {
        if let Some(found) = self.classes.get(&fun) {
            return found.clone();
        }
        let found = match self.cx.store().term(fun) {
            Some(Term::Global(_) | Term::Ctor(_)) => {
                self.read_classes(fun, count, rec).ok().flatten()
            }
            _ => None,
        };
        let found = found.map(Rc::new);
        self.classes.insert(fun, found.clone());
        found
    }

    fn read_classes(
        &mut self,
        fun: TermId,
        count: usize,
        rec: u32,
    ) -> Result<Option<Vec<Class>>, CoreError> {
        let mut empty = Locals::new();
        let ty = type_of_at(self.cx, self.levels, &mut empty, fun, rec)?;
        let Value::Pi(closure, _) = force_at(self.cx, ty, rec)? else {
            return Ok(None);
        };
        if self.cx.store().telescope_len(closure.telescope) as usize != count {
            return Ok(None);
        }
        let fresh: Vec<Value> = (0..count)
            .map(|k| Value::var(Lvl(u32::try_from(k).unwrap_or(u32::MAX))))
            .collect();
        let opened = open_telescope(self.cx, &closure, &fresh, rec)?;
        let mut above = Vec::with_capacity(count);
        let mut classes = Vec::with_capacity(count);
        for binder in opened {
            classes.push(class_above(
                self.cx,
                &empty,
                &above,
                binder.written,
                &binder.ty,
            )?);
            above.push(binder.ty);
        }
        Ok(Some(classes))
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

    /// LUS4012 when a live value cites a cell that overlaps one of `cells` in
    /// a way `access` may not reach. `done` says what was done to the cell.
    /// The values in `except`, and the lends the path of each cell went
    /// through, are not in conflict with the access.
    fn rule(
        &mut self,
        cells: &[Cell],
        access: Access,
        done: &'static str,
        origin: Origin,
        except: &[Lvl],
        rec: u32,
    ) -> Result<(), CoreError> {
        if cells.is_empty() {
            return Ok(());
        }
        let mut skip = except.to_vec();
        for cell in cells {
            skip.extend(cell.through.iter().copied());
        }
        let alive = self.alive(rec)?;
        for (level, next) in alive {
            let level = Lvl(level);
            if skip.contains(&level) {
                continue;
            }
            let Some(ty) = self.locals.ty(level).cloned() else {
                continue;
            };
            if class_at(self.cx, &self.locals, Written::None, &ty)? == Class::Zero {
                continue;
            }
            let at = self.local_cell(level);
            let cited = self.cites(&ty, Some(&at), rec)?;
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
                .with("done", Datum::Text(done))
                .with("lent to", Datum::Name(self.name_of(level)))
                .at(next, "still used here");
            if access == Access::Free {
                error = error.note(STILL_ALIVE);
            }
            self.errors.push(error);
            return Ok(());
        }
        self.temporaries(cells, access, done, origin, rec)
    }

    /// The rule against the arguments and fields evaluated before this
    /// point whose call or value is not made yet. In a call, it is two lends
    /// of one cell in one call (LUS4009).
    fn temporaries(
        &mut self,
        cells: &[Cell],
        access: Access,
        done: &'static str,
        origin: Origin,
        rec: u32,
    ) -> Result<(), CoreError> {
        for temp in self.temps.clone().iter().rev() {
            let mut hit = None;
            for one in &temp.cited {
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
            let error = match temp.made {
                Made::Call => CheckError::new(origin, CheckCode::LendDoesNotMatch)
                    .with("cell", self.cell_datum(&cell))
                    .with("done", Datum::Text(done))
                    .at(temp.origin, "an earlier argument lends it")
                    .note(BESIDE_A_WRITER),
                Made::Value => CheckError::new(origin, CheckCode::CellUsedWhileLent)
                    .with("cell", self.cell_datum(&cell))
                    .with("done", Datum::Text(done))
                    .with("lent to", Datum::Text("an earlier field of the same value"))
                    .at(temp.origin, "that field"),
            };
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

    /// Two indices are apart as the typing of places decides it (`lang.md`
    /// 2.10).
    fn apart(&mut self, one: &Value, other: &Value, rec: u32) -> Result<bool, CoreError> {
        decided_apart(self.cx, self.levels, &self.locals, one, other, rec)
    }

    // ---- events ------------------------------------------------------------

    /// A runtime use of a path: a copy reads its cell, a move takes it and
    /// frees every cell behind a `Ptr` among its runtime fields. A value that
    /// holds a lend, used, reaches the cells it lends: a writer writes them
    /// and a reader reads them (`lang.md` 4.6, "Passing a lend on").
    fn use_path(&mut self, term: TermId, origin: Origin, rec: u32) -> Result<(), CoreError> {
        let Some(cell) = self.path_cell(term, rec)? else {
            return Ok(());
        };
        let ty = type_of_at(self.cx, self.levels, &mut self.locals, term, rec)?;
        let class = class_at(self.cx, &self.locals, Written::None, &ty)?;
        let holder: Vec<Lvl> = match self.cx.store().term(term) {
            Some(Term::Var(_)) => cell.var.into_iter().collect(),
            _ => Vec::new(),
        };
        match class {
            Class::Zero => return Ok(()),
            Class::Many => {
                let one = std::slice::from_ref(&cell);
                self.rule(one, Access::Read, "read", origin, &holder, rec)?;
            }
            Class::One => {
                let one = std::slice::from_ref(&cell);
                self.rule(one, Access::Write, "moved", origin, &holder, rec)?;
                let mut freed = Vec::new();
                self.allocations(&ty, &mut freed, rec)?;
                let cells: Vec<Cell> = freed
                    .into_iter()
                    .map(|level| Cell::at(Root::Abstract(level)))
                    .collect();
                self.rule(&cells, Access::Free, "freed", origin, &holder, rec)?;
                self.callers(&cells, origin, "it cannot be freed or stored", rec)?;
            }
        }
        let cited = self.cites(&ty, Some(&cell), rec)?;
        for one in cited {
            let (access, done) = if one.writer {
                (Access::Write, "written")
            } else {
                (Access::Read, "read")
            };
            let cells = std::slice::from_ref(&one.cell);
            self.rule(cells, access, done, origin, &holder, rec)?;
        }
        Ok(())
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
            // A value of a type former holds the runtime fields of its
            // constructors, read under the arguments: an argument in a ghost
            // position holds no allocation by itself (`lang.md` 2.10).
            Value::TypeCon(id, args) => self.ctor_allocations(id, &args, out, next)?,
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

    /// Every allocation behind a `Ptr` among the runtime fields of every
    /// constructor of the type former `id` at `args`, the parameters as the
    /// arguments, as `ctor_fields` reads what they cite.
    fn ctor_allocations(
        &mut self,
        id: crate::ids::TypeConId,
        args: &[Value],
        out: &mut Vec<Lvl>,
        rec: u32,
    ) -> Result<(), CoreError> {
        let Some(decl) = self.cx.signature().type_con(id).cloned() else {
            return Err(CoreError::BadId);
        };
        let count = self.cx.store().telescope_len(decl.params) as usize;
        let mut params: Vec<Value> = Vec::with_capacity(count);
        for arg in args.iter().take(count) {
            params.push(force_at(self.cx, arg.clone(), rec)?);
        }
        // A type met again with the same arguments holds what its first
        // opening holds, and that opening frees it.
        if self.opened_before(id, &params, rec)? {
            return Ok(());
        }
        // A type that holds itself at ever new arguments would be opened
        // without end: past a few openings, every place its arguments name
        // may be an allocation it holds, so each is freed.
        let times = self.opened.iter().filter(|(other, _)| *other == id).count();
        if times >= NEW_ARGUMENTS {
            let mut cited = Vec::new();
            let mut seen = Vec::new();
            for param in &params {
                self.stuck_cites(param, &mut cited, &mut seen, rec)?;
            }
            for one in cited {
                if let Root::Abstract(level) = one.cell.root
                    && !out.contains(&level)
                {
                    out.push(level);
                }
            }
            return Ok(());
        }
        let base = self.top();
        let env = crate::value::Env::empty()
            .extend((0..base).map(|_| Value::var(Lvl(u32::MAX))))
            .extend(params.iter().cloned());
        self.opened.push((id, params));
        let mut done = Ok(());
        for ctor in &decl.ctors {
            let Some(fields) = self.cx.signature().ctor(*ctor).map(|decl| decl.fields) else {
                done = Err(CoreError::BadId);
                break;
            };
            let Some(body) = self
                .cx
                .store()
                .telescope(fields)
                .and_then(|list| list.first())
                .map(|binder| binder.ty)
            else {
                continue;
            };
            let closure = crate::value::Closure {
                env: env.clone(),
                telescope: fields,
                body,
            };
            // A field is known by nothing a pointer can name, as in a tuple.
            let len = self.cx.store().telescope_len(fields);
            let fresh: Vec<Value> = (0..len).map(|_| Value::var(Lvl(u32::MAX))).collect();
            done = open_telescope(self.cx, &closure, &fresh, rec).and_then(|opened| {
                for binder in opened {
                    if binder.written != Written::Ghost {
                        self.allocations(&binder.ty, out, rec)?;
                    }
                }
                Ok(())
            });
            if done.is_err() {
                break;
            }
        }
        self.opened.pop();
        done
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
        // The value read whole leaves its cell: it stands in no cell of the
        // heap, whatever it is bound to or passed to (`lang.md` 4.6, "A lend
        // into the same value").
        if let Some(cell) = cells.first().filter(|_| class != Class::Zero) {
            let mut at = cell.clone();
            at.in_heap = false;
            self.lends_into_itself(&ty, &at, origin, rec)?;
        }
        if class == Class::One {
            self.through_reader(&cells, origin, "cannot be moved out of");
            self.rule(&cells, Access::Write, "moved", origin, &[], rec)
        } else {
            self.rule(&cells, Access::Read, "read", origin, &[], rec)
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
        self.rule(&cells, Access::Write, "written", origin, &[], rec)?;
        // A cell behind a pointer is in the heap, not in the frame, whatever
        // path reaches it.
        let start = self.frame().start;
        let local = !cells.is_empty()
            && cells.iter().all(|cell| {
                !cell.in_heap
                    && !cell.steps.iter().any(|step| matches!(step, Step::Deref))
                    && matches!(cell.root, Root::Local(level) if level.0 >= start)
            });
        if !local {
            self.leaves(value, origin, "a field", rec)?;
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
                self.rule(&cells, Access::Write, "lent by `mut`", origin, &[], rec)
            }
            LendKind::Ref => self.rule(&cells, Access::Read, "lent by `ref`", origin, &[], rec),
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

    /// LUS4010 when one of `cells` overlaps the cell a `Mut` parameter of a
    /// function the walk stands in lends: that cell is the caller's, and the
    /// body neither frees it nor stores it (`lang.md` 4.6, "The body").
    fn callers(
        &mut self,
        cells: &[Cell],
        origin: Origin,
        what: &'static str,
        rec: u32,
    ) -> Result<(), CoreError> {
        if cells.is_empty() {
            return Ok(());
        }
        for param in self.params.clone() {
            let Some(ty) = self.locals.ty(param).cloned() else {
                continue;
            };
            let Value::Lent(LendKind::Mut, lent) = force_at(self.cx, ty, rec)? else {
                continue;
            };
            let lent = self.value_cells(&lent.1, rec)?;
            let mut hit = false;
            for one in &lent {
                for cell in cells {
                    hit = hit || self.overlap(one, cell, rec)?;
                }
            }
            if hit {
                let error = CheckError::new(origin, CheckCode::ReaderWritten)
                    .with("parameter", Datum::Name(self.name_of(param)))
                    .with("rule", Datum::Text(what))
                    .note(CALLERS);
                self.errors.push(error);
                return Ok(());
            }
        }
        Ok(())
    }

    /// Two lends of one cell in one call beside a `mut` (LUS4009): each
    /// argument that is a lend, a writer or reader passed on, a path, or a
    /// read of a cell.
    fn one_call(&mut self, args: &[TermId], rec: u32) -> Result<(), CoreError> {
        let mut seen: Vec<(bool, Vec<Cell>, Origin)> = Vec::new();
        for arg in args {
            let origin = self.origin_of(*arg);
            let node = self.cx.store().term(*arg).ok_or(CoreError::BadId)?;
            let found = match node {
                Term::Lend(kind, place) => {
                    Some((kind == LendKind::Mut, self.place_cells(place, rec)?))
                }
                Term::Read(place) => Some((false, self.place_cells(place, rec)?)),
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
            // The rule may have seen it already, against a temporary.
            let told = self
                .errors
                .iter()
                .any(|error| error.code == CheckCode::LendDoesNotMatch && error.origin == origin);
            if clash && !told {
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
    /// a local of the frame; `into` says where it goes. LUS4010 when it holds
    /// a `Ptr` to the cell of a lend parameter, which stays the caller's.
    fn leaves(
        &mut self,
        term: TermId,
        origin: Origin,
        into: &'static str,
        rec: u32,
    ) -> Result<(), CoreError> {
        let start = self.frame().start;
        self.leaves_from(term, origin, into, start, rec)
    }

    /// As `leaves`, for a frame whose locals start at `start`. A cell behind
    /// a `Ptr` is in the heap, and outlives every local (`lang.md` 4.6).
    fn leaves_from(
        &mut self,
        term: TermId,
        origin: Origin,
        into: &'static str,
        start: u32,
        rec: u32,
    ) -> Result<(), CoreError> {
        let ty = type_of_at(self.cx, self.levels, &mut self.locals, term, rec)?;
        // A path that leaves is moved, which `use_path` sees already.
        if self.path_cell(term, rec)?.is_none() {
            let mut stored = Vec::new();
            self.allocations(&ty, &mut stored, rec)?;
            let stored: Vec<Cell> = stored
                .into_iter()
                .map(|level| Cell::at(Root::Abstract(level)))
                .collect();
            self.callers(&stored, origin, "it cannot be stored", rec)?;
        }
        if self.locals.len() <= start as usize {
            return Ok(());
        }
        let cited = self.cites(&ty, None, rec)?;
        let found = cited.into_iter().find(|one| {
            !one.cell.in_heap
                && matches!(one.cell.root, Root::Local(level) if level.0 >= start && (level.0 as usize) < self.locals.len())
        });
        if let Some(one) = found {
            let error = CheckError::new(origin, CheckCode::LeavesItsFrame)
                .with("cell", self.cell_datum(&one.cell))
                .with("lent into", Datum::Text(into))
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

/// Whether a value is stuck on a `match` that waits on it.
fn is_stuck(value: &Value) -> bool {
    matches!(value, Value::Rigid(_, spine) if spine.iter().any(|elim| matches!(elim, Elim::Match(..))))
}

/// Every definition a term mentions, in a type or at runtime, as the cycles
/// of forward declarations are found. The walk keeps its own stack, so a deep
/// term is no deep recursion.
fn global_mentions(cx: &Cx, term: TermId) -> Result<Vec<GlobalId>, CoreError> {
    let store = cx.store();
    let mut found = Vec::new();
    let mut seen = std::collections::BTreeSet::new();
    let mut todo = vec![term];
    let telescope = |id, todo: &mut Vec<TermId>| -> Result<(), CoreError> {
        for binder in store.telescope(id).ok_or(CoreError::BadId)? {
            todo.push(binder.ty);
            todo.extend(binder.default);
        }
        Ok(())
    };
    while let Some(term) = todo.pop() {
        if !seen.insert(term) {
            continue;
        }
        let node = store.term(term).ok_or(CoreError::BadId)?;
        match node {
            // A memory term or a `const` binds nothing: what it mentions is
            // what its parts mention.
            Term::Array(..)
            | Term::Ref(..)
            | Term::Mut(..)
            | Term::Lend(..)
            | Term::Read(_)
            | Term::Write(..)
            | Term::Val(_)
            | Term::Place(_)
            | Term::List(..)
            | Term::Repeat(..)
            | Term::Const(..) => todo.extend(store.flat_parts(node).unwrap_or_default()),
            Term::Global(id) => {
                if !found.contains(&id) {
                    found.push(id);
                }
            }
            Term::Var(_)
            | Term::TypeCon(_)
            | Term::Ctor(_)
            | Term::Meta(_)
            | Term::Sort(..)
            | Term::Nat(_)
            | Term::U64(_)
            | Term::Str(_) => {}
            Term::Decided(id) => {
                todo.push(store.decided(id).ok_or(CoreError::BadId)?.goal);
            }
            Term::Pi(tele, body, _) | Term::Lam(tele, body) => {
                telescope(tele, &mut todo)?;
                todo.push(body);
            }
            Term::App(fun, args) => {
                todo.push(fun);
                todo.extend_from_slice(store.terms(args));
            }
            Term::Let(id) => {
                let data = store.let_data(id).ok_or(CoreError::BadId)?;
                todo.extend([data.ty, data.value, data.body]);
            }
            Term::TupleTy(tele, _) => telescope(tele, &mut todo)?,
            Term::Tuple(ty, fields) => {
                todo.push(ty);
                todo.extend_from_slice(store.terms(fields));
            }
            Term::Proj(base, ..) => todo.push(base),
            Term::Match(id) => {
                let data = store.match_data(id).ok_or(CoreError::BadId)?;
                todo.extend([data.scrutinee, data.motive]);
                for branch in store.branches(data.branches) {
                    telescope(branch.hypotheses, &mut todo)?;
                    todo.push(branch.body);
                }
                todo.extend(data.default);
            }
            Term::Fix(id) => {
                let data = store.fix_data(id).ok_or(CoreError::BadId)?;
                telescope(data.telescope, &mut todo)?;
                todo.extend([data.result, data.body]);
            }
        }
    }
    Ok(found)
}
