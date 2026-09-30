//! Usage (`lang.md` 1.1): every variable is used at runtime as many times as
//! the class of its type says. Nothing is inferred (`lang.md` 1.2): a
//! parameter, a field, a binding and the state of a loop each count at the
//! class of their type at the instance where they stand (`lang.md` 1.3, rule
//! 2), with `0 T` counting as `0`, `1 T` as `1`, and a class that is not known
//! as `1`.
//!
//! [`check_body`] walks the body of one definition once, keeping for each
//! variable in scope a [`Tree`] of what the walk has counted. A position has a
//! scale, the product of the classes of the positions around it; at `0`
//! nothing is counted and the term is only read for what may not end
//! (`lang.md` 2.8). A variable that goes out of scope is checked leaf by leaf
//! against the class of its path (`lang.md` 2.10), and what does not fit is
//! LUS4001.
//!
//! Three of the errors mean "this only works erased" (`lang.md` 1.2). They
//! carry an [`ErasedKind`], because they are dropped when the whole
//! definition is found to be erased and reported when it is not.
//!
//! A lambda or a local function captures erased variables only (`lang.md`
//! 2.5): a runtime mention in its body of a variable of class `1` or `*`
//! bound outside it is LUS4004. A `loop` is neither: its body runs where it
//! is written, and a capture there is counted as used many times.
//!
//! The class of each binding and of each state of a loop is also written to
//! [`CheckInfo`], as the mark it stands for, for the code that reads it there.
//!
//! A read of a cell that is a variable's own, reached through no `Val`, is a
//! use of that variable at the class of what the cell holds (`lang.md`
//! 2.10). A read, a write or a lend of the cell a pointer or a lend points to
//! uses no value of the variable, whose content its twin carries; it is a
//! runtime mention of it all the same. A writer, `mut T`, is used at most
//! once whole and may die unused (`lang.md` 4.6).
//!
//! Nothing here changes a term. Types come from `check::typing`, which adds
//! the nodes it has to write, and one depth count goes through the walk and
//! through every call into `typing` and `ends`, so a term nested past
//! `MAX_DEPTH` is `CoreError::TooDeep` and never a deep stack.

use super::count::{Count, How, Limit, Tree, Uses, class_times};
use super::ends::{global_may_not_end, runtime_may_not_end_at, term_may_not_end_at};
use super::erased::is_zero_function;
use super::nosize::{is_hypothesis, no_size_at};
use super::typing::type_of_at;
use super::typing::{
    Locals, callee_binders_at, class_at, enter_branch_at, field_type_at, leave_branch,
};
use super::{CheckCode, CheckError, CheckInfo, Datum};
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{Cx, eval_at, force_at, open_telescope, project_at};
use crate::ids::{Class, FixId, GlobalId, Ix, LetId, Lvl, Mark, MatchId, Name, Origin, PlaceId};
use crate::ids::{TelescopeId, TermId};
use crate::level::LevelGraph;
use crate::term::{BranchData, FixData, FixKind, LendKind, MatchData, PiClass, Place, Range};
use crate::term::{Term, Written};
use crate::value::{Env, Value};

/// The three errors that only mean "this definition is erased" (`lang.md` 1.2).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum ErasedKind {
    /// A runtime `match` on an erased value outside rule 5 of `lang.md`
    /// 1.3. Reported as LUS4003.
    MatchOnErased,
    /// A runtime mention of an erased definition, or of a `0 function`
    /// as a value. Reported as LUS4002.
    ErasedDefinition,
    /// A runtime use of a path of class `0`. Reported as LUS4001.
    ErasedPath,
}

/// One thing the pass refuses, with whether it is a reason for the definition
/// to be erased instead.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct UsageError {
    /// What is refused.
    pub error: CheckError,
    /// Which erased kind it is, or `None` when it is an error whatever the
    /// definition turns out to be.
    pub kind: Option<ErasedKind>,
}

impl UsageError {
    /// The name this error is about when it is a mention of an erased
    /// definition, which is the next link of the chain that says why that
    /// definition is erased (`lang.md` 1.2).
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

/// What LUS4002 says of a `0 function` used as a value (`lang.md` 2.2).
const NO_ADDRESS: &str = "a `0 function` produces no code, so it has no address to be a value \
     at runtime";

/// What LUS4003 says of an owned value of a type with no size (`lang.md` 1.3
/// rule 5).
const NO_TAG: &str = "a value of a type with no size has no tag to tell its constructors \
     apart: runtime code may take it apart only where one constructor fits its type";

/// What LUS4004 says (`lang.md` 2.5 and 4.5).
const PASS_AS_STATE: &str = "a function value is a code address and holds nothing: pass it as \
     state, an argument the function takes and gives back";

/// What LUS4001 says of a writer used twice whole (`lang.md` 4.6).
const UNIQUE: &str = "a `mut` is unique: it is stored, returned or passed on at most once whole";

/// What LUS4004 calls the function that captures.
const CAPTURED_BY: &str = "the function that captures it";

/// Counts the body of one definition, under no binder, at scale `*`.
///
/// It reads `erased` and `may_not_end` as they stand and writes `let_marks`
/// and `loop_marks` from the classes it finds, growing both to the ids it
/// meets. The errors come in the order of the walk; the driver sorts them by
/// span.
pub fn check_body(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    info: &mut CheckInfo,
    body: TermId,
) -> Result<Vec<UsageError>, CoreError> {
    check_definition(cx, levels, info, &[], body)
}

/// Counts the body of a definition, as [`check_body`] does. `cycle` is the
/// definition and the others of its cycle of forward declarations, which
/// the rule of lends reads: a tail call of one of them reuses the frame
/// (`lang.md` 5). A body that is no definition's has an empty cycle.
pub fn check_definition(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    info: &mut CheckInfo,
    cycle: &[GlobalId],
    body: TermId,
) -> Result<Vec<UsageError>, CoreError> {
    let mut walk = Walk::new(cx, levels, info);
    walk.count(body, Class::Many, 0)?;
    let mut errors = walk.errors;
    // The rule of lends reads the uses as counted, so it runs on a body whose
    // count holds (`lang.md` 4.6).
    if errors.is_empty() {
        for error in super::lends::check_body(cx, levels, cycle, body)? {
            errors.push(UsageError { error, kind: None });
        }
    }
    Ok(errors)
}

// ---- what the walk carries ---------------------------------------------------

/// One variable in scope, with what the walk has counted for it.
#[derive(Clone, Debug)]
struct Slot {
    /// What the walk has counted, by path.
    tree: Tree,
    /// The class it counts at: the class of its type where it is bound.
    class: Class,
    /// Its name, for the path an error shows.
    name: Name,
    /// Where it is bound, which is where an error about a count of `Zero`
    /// goes.
    origin: Origin,
    /// Whether it is the name a local function calls itself by: a code
    /// address, which a lambda inside may mention (`lang.md` 2.5).
    code: bool,
    /// Whether its type is a `mut T`: a writer is used at most once whole,
    /// and may die unused (`lang.md` 4.6).
    writer: bool,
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

/// One leaf of the tree of a variable: a path, the classes of the fields on
/// the way multiplied together, and what the walk counted there.
#[derive(Clone, Debug)]
struct Leaf {
    /// The fields of the path, by name, for the error.
    names: Vec<Name>,
    /// The classes of those fields, multiplied.
    fields_class: Class,
    /// What was counted there.
    uses: Uses,
}

/// One walk over the body of one definition.
struct Walk<'a> {
    cx: &'a mut Cx,
    levels: &'a mut LevelGraph,
    info: &'a mut CheckInfo,
    /// The binders in scope, for the types the walk asks `typing` for.
    locals: Locals,
    /// What has been counted, one for each level of `locals`.
    slots: Vec<Slot>,
    /// What the walk refuses, in the order it found it.
    errors: Vec<UsageError>,
    /// The nearest place the source wrote around where the walk stands. An
    /// error about a term the checker wrote again points here.
    standing: Origin,
    /// One frame for each loop whose body the walk stands in, innermost
    /// last: where its binders start, and the captures of variables bound
    /// outside it that a function in its body made. Those are counted once,
    /// after the loop's body is multiplied by `*`, and not with it.
    loops: Vec<(usize, Vec<Capture>)>,
}

impl<'a> Walk<'a> {
    /// A walk that has counted nothing yet.
    fn new(cx: &'a mut Cx, levels: &'a mut LevelGraph, info: &'a mut CheckInfo) -> Walk<'a> {
        Walk {
            cx,
            levels,
            info,
            locals: Locals::new(),
            slots: Vec::new(),
            errors: Vec::new(),
            standing: Origin::CHECKER,
            loops: Vec::new(),
        }
    }

    // ---- the scope ---------------------------------------------------------

    /// Brings a variable into scope at its class, as the twin of a place when
    /// it is one. `slots` and `locals` grow together, so the index of a slot
    /// is the level of its binder.
    fn push_binder(
        &mut self,
        ty: Value,
        twin_of: Option<Place>,
        (class, name, origin): (Class, Name, Origin),
        rec: u32,
    ) -> Result<Lvl, CoreError> {
        let writer = is_writer(self.cx, &ty, rec)?;
        let level = self.locals.push_bound_twin(self.cx, ty, twin_of, rec)?;
        self.slots.push(Slot {
            tree: Tree::new(),
            class,
            name,
            origin,
            code: false,
            writer,
        });
        Ok(level)
    }

    /// Brings a transparent binding into scope at its class, as the twin of a
    /// place when it is one.
    fn push_binding(
        &mut self,
        (ty, value): (Value, Value),
        twin_of: Option<Place>,
        (class, name, origin): (Class, Name, Origin),
        rec: u32,
    ) -> Result<Lvl, CoreError> {
        let writer = is_writer(self.cx, &ty, rec)?;
        let level = self
            .locals
            .push_defined_twin(self.cx, ty, value, twin_of, rec)?;
        self.slots.push(Slot {
            tree: Tree::new(),
            class,
            name,
            origin,
            code: false,
            writer,
        });
        Ok(level)
    }

    /// Leaves a scope, in both lists at once.
    fn shrink(&mut self, len: usize) {
        self.locals.truncate(len);
        self.slots.truncate(len);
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
        // The nearest place the source wrote, which is where an error about
        // something the checker wrote again points.
        let before = self.standing;
        let origin = self.origin_of(term);
        if !origin.is_checker() {
            self.standing = origin;
        }
        let flow = self.counted(term, scale, rec);
        self.standing = before;
        flow
    }

    /// The walk itself, under the place [`Walk::count`] remembered.
    fn counted(&mut self, term: TermId, scale: Class, rec: u32) -> Result<Flow, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        if scale == Class::Zero {
            self.erased_position(term, next)?;
            return Ok(Flow::Normal);
        }
        let node = self.cx.store().term(term).ok_or(CoreError::BadId)?;
        let origin = self.origin_of(term);
        match node {
            Term::Read(place) => {
                self.read(term, place, origin, scale, next)?;
                Ok(Flow::Normal)
            }
            // A write uses the value it writes (`lang.md` 2.10), and the cell
            // it writes is no value of its head.
            Term::Write(place, value) => {
                self.touch_place(place, origin, scale, next)?;
                self.count(value, scale, next)?;
                Ok(Flow::Normal)
            }
            // A lend is the address of the cell: it moves nothing out of it
            // (`lang.md` 4.6).
            Term::Lend(_, place) => {
                self.touch_place(place, origin, scale, next)?;
                Ok(Flow::Normal)
            }
            // The erased content of a cell is a `Content(T)` or a `List(Content(T))`,
            // of class `0`: at runtime it is a use of an erased path, which
            // only an erased definition may make (`lang.md` 1.2).
            Term::Val(place) => {
                self.erased_content(place, origin, next)?;
                Ok(Flow::Normal)
            }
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
                self.erased_position(written, next)?;
                self.count(value, scale, next)
            }
            Term::Var(_) | Term::Proj(_, _, _) => {
                self.use_path(term, scale, next)?;
                Ok(Flow::Normal)
            }
            Term::Global(id) => {
                self.mention(id, scale, origin);
                self.no_address(id, scale, origin)?;
                Ok(Flow::Normal)
            }
            // A constructor with no field, a type former, a literal, a
            // decided hole (its goal is a type, an erased position): nothing
            // to count.
            Term::TypeCon(_)
            | Term::Ctor(_)
            | Term::Nat(_)
            | Term::U64(_)
            | Term::Str(_)
            | Term::Decided(_) => Ok(Flow::Normal),
            // No metavariable should reach the core.
            Term::Meta(_) => Err(CoreError::BadId),
            // A type is an erased position wherever it stands (`lang.md` 1.3).
            Term::Sort(..)
            | Term::Pi(_, _, _)
            | Term::TupleTy(_, _)
            | Term::Array(..)
            | Term::Ref(..)
            | Term::Mut(..)
            | Term::Place(_) => {
                self.erased_position(term, next)?;
                Ok(Flow::Normal)
            }
            Term::App(fun, args) => self.app(fun, args, scale, next),
            Term::Tuple(ty, fields) => {
                self.tuple(ty, fields, scale, next)?;
                Ok(Flow::Normal)
            }
            Term::Let(id) => self.binding(id, origin, scale, next),
            Term::Match(id) => self.match_on(id, origin, scale, next),
            Term::Lam(telescope, body) => {
                self.lam(telescope, body, origin, scale, next)?;
                Ok(Flow::Normal)
            }
            Term::Fix(id) => {
                self.local_function(id, origin, scale, next)?;
                Ok(Flow::Normal)
            }
        }
    }

    /// A term at scale `0`: nothing is counted, and it is only read for what
    /// may not end, which is LUS5003 (`lang.md` 2.8).
    fn erased_position(&mut self, term: TermId, rec: u32) -> Result<(), CoreError> {
        let at = self.origin_of(term);
        let at = match at.is_checker() {
            true => self.standing,
            false => at,
        };
        self.erased_position_at(term, at, rec)
    }

    /// The same, with the place to point at when the loop inside has none of
    /// its own. The declared type of a binding is written again by the
    /// checker, so nothing in it stands anywhere a reader could look; the
    /// error then points at the binding that holds it.
    fn erased_position_at(
        &mut self,
        term: TermId,
        fallback: Origin,
        rec: u32,
    ) -> Result<(), CoreError> {
        let found = term_may_not_end_at(self.cx.store(), self.info, term, rec)?;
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
            Term::Global(id) => Ok(Some(Path {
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

    /// Adds one use at `scale` at the node of the tree the path names.
    fn add_use(&mut self, path: &Path, scale: Class, rec: u32) -> Result<(), CoreError> {
        match path.base {
            Base::Global(id) => {
                self.mention(id, scale, path.base_origin);
                Ok(())
            }
            Base::Var(level) => {
                let uses = Uses::once(Count::of(scale), path.origin, &[]);
                let fields: Vec<u32> = path.fields.iter().map(|(number, _)| *number).collect();
                match self.slots.get_mut(level.0 as usize) {
                    Some(slot) => slot.tree.add_at(&fields, &uses, rec),
                    None => Err(CoreError::BadId),
                }
            }
        }
    }

    /// The class of a path: the class of its base times the class of every
    /// field on the way, each at the instance the path reaches it at
    /// (`lang.md` 2.4). A top-level name is unrestricted (`lang.md` 2.2).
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
                let head = self.cx.store_mut().add(Term::Global(id), Origin::CHECKER);
                let value = eval_at(self.cx, &Env::empty(), head, rec)?;
                (Class::Many, value, ty)
            }
        };
        for (field, name) in &path.fields {
            let (written, field_ty) = field_type_at(self.cx, &value, &ty, *field, rec)?;
            let field_class = class_at(self.cx, &self.locals, written, &field_ty)?;
            class = class_times(class, field_class);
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
    /// checker has already found to be erased is an `ErasedDefinition` (`lang.md` 1.2).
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

    /// A `0 function` that stands as a value in a runtime position: it has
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
    fn app(
        &mut self,
        fun: TermId,
        args: Range<TermId>,
        scale: Class,
        rec: u32,
    ) -> Result<Flow, CoreError> {
        let args = self.cx.store().terms(args).to_vec();
        // A top-level callee is a call and no value: a `0 function` may be
        // called where its sizes allow it (`lang.md` 2.2).
        match self.cx.store().term(fun).ok_or(CoreError::BadId)? {
            Term::Global(id) => {
                let origin = self.origin_of(fun);
                self.mention(id, scale, origin);
            }
            _ => {
                self.count(fun, scale, rec)?;
            }
        }
        // A call with no argument has no binder to read: a function of no
        // parameter, or a loop of no state, which is called where it is
        // written and whose name stands for its result.
        if args.is_empty() {
            return Ok(Flow::Normal);
        }
        let ty = type_of_at(self.cx, self.levels, &mut self.locals, fun, rec)?;
        let env = self.locals.env().clone();
        let mut values = Vec::with_capacity(args.len());
        for arg in &args {
            values.push(eval_at(self.cx, &env, *arg, rec)?);
        }
        // The type was found under the binders this walk stands in, so the
        // force inside it counts from here and is not a walk of its own.
        let classes = callee_binders_at(self.cx, &self.locals, &ty, &values, rec)?;
        if classes.len() != args.len() {
            return Err(CoreError::Arity);
        }
        for (arg, class) in args.iter().zip(classes) {
            self.count(*arg, class_times(scale, class), rec)?;
        }
        Ok(Flow::Normal)
    }

    /// A tuple value: its type term is a type, and field `i` stands at the
    /// scale times its class in that type, at the values the fields before
    /// it are given.
    fn tuple(
        &mut self,
        ty: TermId,
        fields: Range<TermId>,
        scale: Class,
        rec: u32,
    ) -> Result<(), CoreError> {
        self.erased_position(ty, rec)?;
        let env = self.locals.env().clone();
        let value = eval_at(self.cx, &env, ty, rec)?;
        let Value::TupleTy(closure, _) = force_at(self.cx, value, rec)? else {
            return Err(CoreError::Malformed);
        };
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
            let class = class_at(self.cx, &self.locals, binder.written, &binder.ty)?;
            self.count(*field, class_times(scale, class), rec)?;
        }
        Ok(())
    }

    // ---- places ------------------------------------------------------------

    /// A runtime read of the cell at a place (`lang.md` 2.10).
    ///
    /// A cell of the head's own, reached through no `Val`, is part of the
    /// head: the read is a use of the head, on the path of the fields it
    /// names, at the class of what the cell holds, so a `*` content is copied
    /// and a `1` content moved. A cell reached through a `Val` is the one a
    /// pointer or a lend points to, whose content its twin carries: the read
    /// uses no value of the head and only mentions it, as a writer is used
    /// any number of times through its paths (`lang.md` 4.6).
    fn read(
        &mut self,
        term: TermId,
        place: PlaceId,
        origin: Origin,
        scale: Class,
        rec: u32,
    ) -> Result<(), CoreError> {
        let reached = self.walk_place(place, scale, rec)?;
        let Some(head) = reached.head else {
            // A variable of type `Place` names no cell to read.
            return Err(CoreError::Malformed);
        };
        if !reached.own {
            return self.touch(head, origin);
        }
        let ty = type_of_at(self.cx, self.levels, &mut self.locals, term, rec)?;
        let content = class_at(self.cx, &self.locals, Written::None, &ty)?;
        let uses = Uses::once(Count::of(class_times(scale, content)), origin, &[]);
        match self.slots.get_mut(head.0 as usize) {
            Some(slot) => slot.tree.add_at(&reached.fields, &uses, rec),
            None => Err(CoreError::BadId),
        }
    }

    /// A write or a lend of the cell at a place: its indices run, and its
    /// head is mentioned at runtime, which uses no value of it.
    fn touch_place(
        &mut self,
        place: PlaceId,
        origin: Origin,
        scale: Class,
        rec: u32,
    ) -> Result<(), CoreError> {
        let reached = self.walk_place(place, scale, rec)?;
        match reached.head {
            Some(head) => self.touch(head, origin),
            None => Ok(()),
        }
    }

    /// Notes a runtime mention of a variable that uses no value of it. A
    /// variable of class `0` has no bits, so nothing at runtime reaches a cell
    /// through it: that is the error of a runtime use of an erased path
    /// (`lang.md` 1.2).
    fn touch(&mut self, head: Lvl, origin: Origin) -> Result<(), CoreError> {
        let slot = self
            .slots
            .get_mut(head.0 as usize)
            .ok_or(CoreError::BadId)?;
        slot.tree.touch(origin);
        if slot.class != Class::Zero {
            return Ok(());
        }
        let error = CheckError::new(origin, CheckCode::Usage)
            .with("path", Datum::Path(slot.name, Vec::new()))
            .with("mark", Datum::Mark(Mark::Erased))
            .with("count", Datum::Text(Count::One.text()));
        self.push_error(UsageError {
            error,
            kind: Some(ErasedKind::ErasedPath),
        });
        Ok(())
    }

    /// The erased content of a cell standing where a value runs: the error of
    /// a runtime use of an erased path, on the variable the place stands on.
    fn erased_content(
        &mut self,
        place: PlaceId,
        origin: Origin,
        rec: u32,
    ) -> Result<(), CoreError> {
        let head = place_head(self.cx, place, rec)?;
        let name = Lvl::of_index(self.locals.depth(), head)
            .and_then(|level| self.slots.get(level.0 as usize))
            .map_or(Name(0), |slot| slot.name);
        let error = CheckError::new(origin, CheckCode::Usage)
            .with("path", Datum::Path(name, Vec::new()))
            .with("mark", Datum::Mark(Mark::Erased))
            .with("count", Datum::Text(Count::One.text()));
        self.push_error(UsageError {
            error,
            kind: Some(ErasedKind::ErasedPath),
        });
        Ok(())
    }

    /// Walks a place from its head outwards: each index runs at the scale of
    /// the place, and what comes back is the variable the place stands on,
    /// whether the cell is one of that variable's own, and the fields of the
    /// variable the place names on the way.
    fn walk_place(&mut self, id: PlaceId, scale: Class, rec: u32) -> Result<Reached, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let place = self.cx.store().place(id).ok_or(CoreError::BadId)?;
        match place {
            Place::Cell(ix) => {
                let level = Lvl::of_index(self.locals.depth(), ix).ok_or(CoreError::BadId)?;
                Ok(Reached {
                    head: Some(level),
                    own: true,
                    fields: Vec::new(),
                    indexed: false,
                })
            }
            // An identity nothing writes, a place of static data and a place a
            // `match` gives are all erased: no variable of the program is read
            // to reach them.
            Place::Abstract(_) | Place::Static | Place::Term(_) => Ok(Reached {
                head: None,
                own: false,
                fields: Vec::new(),
                indexed: false,
            }),
            Place::Val(inner) => {
                let mut reached = self.walk_place(inner, scale, next)?;
                reached.own = false;
                Ok(reached)
            }
            Place::Proj(inner, field, _) => {
                let mut reached = self.walk_place(inner, scale, next)?;
                if reached.own && !reached.indexed {
                    reached.fields.push(field);
                }
                Ok(reached)
            }
            Place::Index(inner, index) => {
                let mut reached = self.walk_place(inner, scale, next)?;
                self.count(index, scale, next)?;
                reached.indexed = true;
                // A cell of an array has a twin, as a pointee has: reading
                // it mentions the head and uses no value of it, and whether
                // it empties the cell is the content's (`lang.md` 2.10).
                reached.own = false;
                Ok(reached)
            }
        }
    }

    // ---- bindings ----------------------------------------------------------

    /// A `Let`: the binding counts at the class of its type (`lang.md` 1.2),
    /// and an owned one that the body does not use is the error of `lang.md`
    /// 1.1 at the binding.
    ///
    /// Its value runs once where it is written and is counted once, or not at
    /// all when the binding is of class `0` (`lang.md` 2.7). A path does not
    /// run but flows into the binder, and is counted at its class by the
    /// tables of `lang.md` 1.1, so that `y: u64 = z` with `z: 1 u64` is two
    /// uses of `z` when `y` is copied (`lang.md` 2.7). A lambda or a local
    /// function captures nothing at runtime (LUS4004), so it is counted once
    /// like any other value.
    ///
    /// A value that may not end runs whatever the class (`lang.md` 2.8) and
    /// is counted once then too. When the binding is written `0` and the
    /// class of its type is `1`, the owned value that value returns is
    /// dropped, which is the error of `lang.md` 1.1 at the binding
    /// (`lang.md` 2.7).
    fn binding(
        &mut self,
        id: LetId,
        origin: Origin,
        scale: Class,
        rec: u32,
    ) -> Result<Flow, CoreError> {
        let data = self.cx.store().let_data(id).ok_or(CoreError::BadId)?;
        self.erased_position_at(data.ty, origin, rec)?;
        let env = self.locals.env().clone();
        let ty = eval_at(self.cx, &env, data.ty, rec)?;
        let value = eval_at(self.cx, &env, data.value, rec)?;
        let class = class_at(self.cx, &self.locals, data.written, &ty)?;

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
            true => class_at(self.cx, &self.locals, Written::None, &ty)? == Class::One,
            false => false,
        };
        let flows = self.flows_into_binder(data.value, rec)?;
        let (at, kept) = match (runs_erased, flows) {
            (true, _) => (Class::One, Class::One),
            (false, true) => (class, class),
            (false, false) if class == Class::Zero => (Class::Zero, class),
            (false, false) => (Class::One, class),
        };

        let here = self.locals.len();
        self.push_binding((ty, value), data.twin_of, (class, data.name, origin), rec)?;
        let flow = self.count(data.body, scale, rec)?;
        // A binding the rest of the block never reaches is dropped in a body
        // control never gets past, which `lang.md` 2.6 excuses.
        self.check_binder(here, class, flow, rec)?;
        self.shrink(here);

        set_let_mark(self.info, id, mark_of(kept));
        self.count(data.value, class_times(scale, at), rec)?;
        if dropped {
            self.push_error(UsageError {
                error: CheckError::new(origin, CheckCode::Usage)
                    .with("path", Datum::Path(data.name, Vec::new()))
                    .with("mark", Datum::Mark(Mark::One))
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
            Term::Var(_) | Term::Global(_) | Term::Proj(_, _, _) => {
                Ok(self.read_path(value, rec)?.is_some())
            }
            _ => Ok(false),
        }
    }

    // ---- what a variable owes ----------------------------------------------

    /// Every leaf of the tree of a variable, with the classes of the fields on
    /// the way multiplied together. A field of a record that no path reached
    /// is a leaf too when another field of the same record was reached
    /// (`lang.md` 2.10).
    fn leaves_of(
        &mut self,
        tree: &Tree,
        level: Lvl,
        ty: &Value,
        rec: u32,
    ) -> Result<Vec<Leaf>, CoreError> {
        let mut out = Vec::new();
        let mut names = Vec::new();
        self.walk_leaves(
            tree,
            &Value::var(level),
            ty,
            Class::One,
            &mut names,
            &mut out,
            rec,
        )?;
        Ok(out)
    }

    /// The walk of [`Walk::leaves_of`], reading the tree against the type so
    /// that each field is met at its class at this instance. A field of class
    /// `0` that no path named weighs nothing: only a runtime read of the path
    /// itself is a use of it (`lang.md` 1.2).
    #[allow(clippy::too_many_arguments)]
    fn walk_leaves(
        &mut self,
        tree: &Tree,
        base: &Value,
        ty: &Value,
        fields_class: Class,
        names: &mut Vec<Name>,
        out: &mut Vec<Leaf>,
        rec: u32,
    ) -> Result<(), CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        if tree.fields().is_empty() {
            out.push(Leaf {
                names: names.clone(),
                fields_class,
                uses: tree.rest().clone(),
            });
            return Ok(());
        }
        let fields = self.record_fields(ty, next)?;
        for (at, name) in fields.iter().enumerate() {
            let number = u32::try_from(at).unwrap_or(u32::MAX);
            let sub = tree.field(number);
            let (written, field_ty) = field_type_at(self.cx, base, ty, number, next)?;
            let field_class = class_at(self.cx, &self.locals, written, &field_ty)?;
            let here = class_times(fields_class, field_class);
            names.push(*name);
            match sub {
                Some(sub) => {
                    let field_base = project_at(self.cx, base.clone(), number, *name, next)?;
                    self.walk_leaves(sub, &field_base, &field_ty, here, names, out, next)?;
                }
                // A use of the record as a whole is one use of every field of
                // it (`lang.md` 2.10), and a field of class `0` has nothing
                // there to be used (`lang.md` 1.2): moving the record reads
                // none of them. What reads one is a path that names it, and
                // such a path reaches the tree, so it is the branch above.
                _ => out.push(Leaf {
                    names: names.clone(),
                    fields_class: here,
                    uses: match here {
                        Class::Zero => Uses::none(),
                        _ => tree.rest().clone(),
                    },
                }),
            }
            names.pop();
        }
        Ok(())
    }

    /// The name of each field of a record type, a tuple or a type with one
    /// constructor that refines no index (`lang.md` 2.10).
    fn record_fields(&mut self, ty: &Value, rec: u32) -> Result<Vec<Name>, CoreError> {
        let forced = force_at(self.cx, ty.clone(), rec)?;
        let telescope = match forced {
            Value::TupleTy(closure, _) => closure.telescope,
            Value::TypeCon(id, _) => {
                let decl = self.cx.signature().type_con(id).ok_or(CoreError::BadId)?;
                let [only] = decl.ctors.as_slice() else {
                    return Err(CoreError::Malformed);
                };
                let ctor = *self.cx.signature().ctor(*only).ok_or(CoreError::BadId)?;
                if !ctor.result_indices.is_empty() {
                    return Err(CoreError::Malformed);
                }
                ctor.fields
            }
            _ => return Err(CoreError::Malformed),
        };
        Ok(self
            .cx
            .store()
            .telescope(telescope)
            .ok_or(CoreError::BadId)?
            .iter()
            .map(|binder| binder.name)
            .collect())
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
        flow: Flow,
        rec: u32,
    ) -> Result<(), CoreError> {
        let slot = self.slots.get(at).cloned().ok_or(CoreError::BadId)?;
        let level = Lvl(u32::try_from(at).unwrap_or(u32::MAX));
        let ty = self.locals.ty(level).cloned().ok_or(CoreError::BadId)?;
        let leaves = self.leaves_of(&slot.tree, level, &ty, rec)?;
        let leaves = keep_of(leaves, flow);
        self.report_leaves(&slot, &leaves, class);
        Ok(())
    }

    /// Reports every leaf that does not fit the class of its path.
    fn report_leaves(&mut self, slot: &Slot, leaves: &[Leaf], class: Class) {
        for leaf in leaves {
            let want = class_times(class, leaf.fields_class);
            // A writer is used at most once whole, and unlike another `1` it
            // may die unused (`lang.md` 4.6).
            let limit = match (slot.writer, want) {
                (true, Class::One) => Limit::AtMostOne,
                _ => Limit::from(want),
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
            if limit == Limit::AtMostOne {
                error = error.note(UNIQUE);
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
    fn lam(
        &mut self,
        telescope: TelescopeId,
        body: TermId,
        origin: Origin,
        scale: Class,
        rec: u32,
    ) -> Result<(), CoreError> {
        let here = self.locals.len();
        let classes = self.open_telescope(telescope, origin, rec)?;
        let saved = self.take_trees(here);
        let flow = self.count(body, Class::One, rec)?;
        for (at, class) in (here..).zip(classes) {
            self.check_binder(at, class, flow, rec)?;
        }
        self.shrink(here);
        let delta = self.take_trees(here);
        self.put_trees(saved);
        let (delta, captured) = self.captures(delta, origin, rec)?;
        self.merge(delta, scale, rec)?;
        self.count_captures(&captured, rec)
    }

    /// Counts each capture LUS4004 reported as one use of the variable,
    /// whatever the scale of the function that holds it and of the loops
    /// around that function: the one mistake is reported once, and not again
    /// as a count that does not fit. A capture of a variable bound outside the
    /// innermost loop waits for that loop's body to be multiplied by `*`.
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
    /// that its body mentions at runtime, at a path of class `1` or `*`
    /// (`lang.md` 2.5). `delta` is what the body used of each binder outside,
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
            if slot.code || slot.class == Class::Zero {
                continue;
            }
            let level = Lvl(count(at));
            let ty = self.locals.ty(level).cloned().ok_or(CoreError::BadId)?;
            let leaves = self.leaves_of(tree, level, &ty, rec)?;
            let used = leaves.iter().find(|leaf| {
                class_times(slot.class, leaf.fields_class) != Class::Zero
                    && !matches!(leaf.uses.count, Count::Zero | Count::Excused)
            });
            // A read, a write or a lend through a variable outside is a
            // runtime mention of it too, although it uses no value of it: it
            // is reported, and there is no use to count for it.
            let (stands, names, counted) = match (used, tree.touched()) {
                (Some(leaf), _) => (leaf.uses.first.unwrap_or(origin), leaf.names.clone(), true),
                (None, Some(at)) => (at, Vec::new(), false),
                (None, None) => continue,
            };
            // A lambda inside another one reported this use already, and the
            // outer one meets it again as its own.
            let seen = self.errors.iter().any(|found| {
                found.error.code == CheckCode::CapturesARuntimeVariable
                    && found.error.origin == stands
            });
            if !seen {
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
            if counted {
                captured.push((at, stands));
            }
        }
        Ok((delta, captured))
    }

    /// Brings the binders of a telescope into scope, each at the class of its
    /// type where it stands, and gives those classes. Every binder type is an
    /// erased position.
    fn open_telescope(
        &mut self,
        telescope: TelescopeId,
        origin: Origin,
        rec: u32,
    ) -> Result<Vec<Class>, CoreError> {
        let binders = self
            .cx
            .store()
            .telescope(telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let mut classes = Vec::with_capacity(binders.len());
        for binder in &binders {
            self.erased_position(binder.ty, rec)?;
            let env = self.locals.env().clone();
            let ty = eval_at(self.cx, &env, binder.ty, rec)?;
            let class = class_at(self.cx, &self.locals, binder.written, &ty)?;
            let stands = self.binder_origin(binder.ty, origin);
            self.push_binder(ty, binder.twin_of, (class, binder.name, stands), rec)?;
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
        let classes = self.fix_body(&data, origin, scale, rec)?;
        if data.kind == FixKind::Loop {
            set_loop_marks(self.info, id, classes.into_iter().map(mark_of).collect());
        }
        Ok(())
    }

    /// The type of the name a local function calls itself by, where the `Fix`
    /// stands. A function of no binder is called where it is written
    /// (`lang.md` 2.5), so its name stands for its result.
    fn self_type(&mut self, data: &FixData, rec: u32) -> Result<Value, CoreError> {
        let env = self.locals.env().clone();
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
    /// what it uses outside is multiplied by `*` first (`lang.md` 1.1). It
    /// gives the class of each binder.
    fn fix_body(
        &mut self,
        data: &FixData,
        origin: Origin,
        scale: Class,
        rec: u32,
    ) -> Result<Vec<Class>, CoreError> {
        self.erased_position(data.result, rec)?;
        let self_ty = self.self_type(data, rec)?;
        let here = self.locals.len();
        let classes = self.open_telescope(data.telescope, origin, rec)?;
        let self_level = self.push_binder(self_ty, None, (Class::Many, data.name, origin), rec)?;
        if let Some(slot) = self.slots.get_mut(self_level.0 as usize) {
            slot.code = true;
        }
        let saved = self.take_trees(here);
        if data.kind == FixKind::Loop {
            self.loops.push((here, Vec::new()));
        }
        let counted = self.count(data.body, Class::One, rec);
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
            self.check_binder(at, class, flow, rec)?;
        }
        self.shrink(here);
        let delta = self.take_trees(here);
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
        let data = self.cx.store().match_data(id).ok_or(CoreError::BadId)?;
        self.erased_position(data.motive, rec)?;
        let Some(path) = self.read_path(data.scrutinee, rec)? else {
            return Err(CoreError::Malformed);
        };
        let class = self.path_class(&path, rec)?;
        // A top-level name is never counted, but an erased one may not be
        // mentioned at runtime at all (`lang.md` 2.2).
        if let Base::Global(global) = path.base {
            self.mention(global, scale, path.base_origin);
        }
        self.branches(&data, &path, class, origin, scale, rec)
    }

    /// The branches of a `match`, once its scrutinee is read.
    fn branches(
        &mut self,
        data: &MatchData,
        path: &Path,
        class: Class,
        origin: Origin,
        scale: Class,
        rec: u32,
    ) -> Result<Flow, CoreError> {
        // A runtime `match` on a runtime value is a use of it, whatever its
        // constructors (`lang.md` 2.6). Rule 5 of `lang.md` 1.3 is about an
        // erased value only: a `match` on it where at most one constructor
        // fits binds the fields of that one as ghosts, whatever their class,
        // and compiles to the branch body, so it reads nothing. An erased
        // scrutinee is never counted, so a `match` outside the rule is the
        // one error and not two.
        let reads = class != Class::Zero || !at_most_one_fits(data);
        // The other half of the rule: an owned value of a type with no size
        // has no tag, so runtime code may take it apart only where one
        // constructor fits (`lang.md` 1.3 rule 5, 3.3). It is no reason for
        // the definition to be erased: the value is not.
        if class != Class::Zero && !at_most_one_fits(data) && self.no_tag(data, rec)? {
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
                error: error.note(NO_TAG),
                kind: None,
            });
        }
        if class == Class::Zero && reads {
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
        if u32::try_from(written.len()).unwrap_or(u32::MAX) != data.branches.len() {
            return Err(CoreError::BadId);
        }
        let width = self.slots.len();
        let mut joined: Option<(Vec<Tree>, Origin)> = None;
        // Control gets past the `match` when it gets past one branch of it.
        let mut flows = Flow::Neutral;
        for branch in &written {
            let stands = self.origin_of(branch.body);
            let taking = Taking {
                path,
                class,
                reads,
                origin,
            };
            let (delta, flow) = self.branch(data, branch, &taking, scale, rec)?;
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
            let flow = self.count(default, scale, rec)?;
            let delta = self.take_trees(width);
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
    /// scrutinee when it is a runtime value (`lang.md` 2.6); its fields come into scope at the class of the scrutinee times
    /// their own class at the instance the scrutinee's type gives, and each
    /// is checked on the way out. The error of a field that nothing uses
    /// points at the `match`, since the type it is declared with is written
    /// somewhere else. The hypotheses of the branch come after the fields,
    /// erased: each is a binder at `0`, owed nothing, and its type is an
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
        let entered = enter_branch_at(self.cx, self.levels, &mut self.locals, *data, *branch, rec)?;
        for (at, (level, field_class)) in entered.fields.iter().enumerate() {
            let ty = self.locals.ty(*level).cloned().ok_or(CoreError::BadId)?;
            let writer = is_writer(self.cx, &ty, rec)?;
            self.slots.push(Slot {
                tree: Tree::new(),
                class: class_times(taking.class, *field_class),
                name: names.get(at).copied().unwrap_or(Name(0)),
                origin: taking.origin,
                code: false,
                writer,
            });
        }
        let hypotheses = self
            .cx
            .store()
            .telescope(branch.hypotheses)
            .ok_or(CoreError::BadId)?
            .to_vec();
        for binder in &hypotheses {
            self.erased_position(binder.ty, rec)?;
            self.slots.push(Slot {
                tree: Tree::new(),
                class: Class::Zero,
                name: binder.name,
                origin: taking.origin,
                code: false,
                writer: false,
            });
        }
        if taking.reads && taking.class != Class::Zero {
            self.add_use(taking.path, scale, rec)?;
        }
        let flow = self.count(branch.body, scale, rec)?;
        for at in width..self.slots.len() {
            let class = self
                .slots
                .get(at)
                .map(|slot| slot.class)
                .ok_or(CoreError::BadId)?;
            self.check_binder(at, class, flow, rec)?;
        }
        self.slots.truncate(width);
        leave_branch(self.cx, &mut self.locals, entered);
        let delta = self.take_trees(width);
        self.put_trees(saved);
        Ok((delta, flow))
    }

    /// Whether the scrutinee of a `match` has a type with no size (`lang.md`
    /// 3.3), with every hypothesis in scope counted, so that nothing at
    /// runtime tells its constructors apart.
    fn no_tag(&mut self, data: &MatchData, rec: u32) -> Result<bool, CoreError> {
        let ty = type_of_at(self.cx, self.levels, &mut self.locals, data.scrutinee, rec)?;
        let mut known = Vec::new();
        for at in 0..self.locals.len() {
            let Some(bound) = self.locals.ty(Lvl(count(at))).cloned() else {
                continue;
            };
            let bound = force_at(self.cx, bound, rec)?;
            if is_hypothesis(self.cx, &bound, rec)? {
                known.push(bound);
            }
        }
        let depth = self.locals.depth();
        Ok(no_size_at(self.cx, self.levels, depth, &ty, &[], &known, rec)?.is_yes())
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
            .fields;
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
}

/// What walking a place found (`lang.md` 2.10).
struct Reached {
    /// The variable it stands on, or `None` for a variable of type `Place`.
    head: Option<Lvl>,
    /// Whether the cell is one of the variable's own, reached through no
    /// `Val`.
    own: bool,
    /// The fields of the variable it names, while the cell is its own and no
    /// index came before them.
    fields: Vec<u32>,
    /// Whether an index stands on the way.
    indexed: bool,
}

/// The index of the variable a place stands on, read without running
/// anything.
fn place_head(cx: &Cx, id: PlaceId, rec: u32) -> Result<Ix, CoreError> {
    let mut current = id;
    for _ in rec..MAX_DEPTH {
        match cx.store().place(current).ok_or(CoreError::BadId)? {
            Place::Cell(ix) | Place::Abstract(ix) => return Ok(ix),
            Place::Val(inner) | Place::Proj(inner, ..) | Place::Index(inner, _) => current = inner,
            // Neither stands on one variable.
            Place::Static | Place::Term(_) => return Err(CoreError::Malformed),
        }
    }
    Err(CoreError::TooDeep)
}

/// Whether a type is a `mut T`, a writer (`lang.md` 4.6).
fn is_writer(cx: &Cx, ty: &Value, rec: u32) -> Result<bool, CoreError> {
    Ok(matches!(
        force_at(cx, ty.clone(), rec)?,
        Value::Lent(LendKind::Mut, _)
    ))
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
    info.erased
        .get(id.index() as usize)
        .copied()
        .unwrap_or(false)
}

/// The mark a class stands for in the tables of [`CheckInfo`] and in what an
/// error shows: `0`, `1` or `*`.
fn mark_of(class: Class) -> Mark {
    match class {
        Class::Zero => Mark::Erased,
        Class::One => Mark::One,
        Class::Many => Mark::Many,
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

/// The leaves a check reads. When control never gets past the body, one thing
/// is excused and nothing else: a value the body did not use, which is a count
/// of `Zero` against a class of `1` (`lang.md` 2.6). A leaf that was used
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

/// A length as a `u32`. No term holds more of anything than that.
fn count(length: usize) -> u32 {
    u32::try_from(length).unwrap_or(u32::MAX)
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
        let mut cx = Cx::default();
        let mut levels = LevelGraph::new();
        let mut info = CheckInfo::default();
        assert_eq!(
            check_body(&mut cx, &mut levels, &mut info, TermId::new(0)),
            Err(CoreError::BadId)
        );
    }
}
