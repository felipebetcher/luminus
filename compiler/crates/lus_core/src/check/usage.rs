//! Usage (`lang.md` 1.1): every binder is used as many times as its mark
//! says, and the marks a body does not write — those of a `Let` and those of
//! the state of a `loop` — are inferred (`lang.md` 1.2).
//!
//! [`check_body`] walks the body of one definition once, keeping for each
//! variable in scope a [`Tree`] of what the walk has counted. A position has a
//! scale, the product of the marks around it; at `Erased` nothing is counted
//! and the term is only read for what may not end (`lang.md` 2.8). A binder
//! that goes out of scope is checked leaf by leaf against the mark of its path
//! (`lang.md` 2.10), and what does not fit is LUS4001.
//!
//! Three of the errors mean "this only works erased" (`lang.md` 1.2). They
//! carry an [`ErasedKind`], because they are dropped when the whole
//! definition is found to be erased and reported when it is not.
//!
//! Nothing here changes a term. Types come from `check::typing`, which adds
//! the nodes it has to write, and one depth count goes through the walk and
//! through every call into `typing` and `ends`, so a term nested past
//! `MAX_DEPTH` is `CoreError::TooDeep` and never a deep stack.

use super::count::{Blame, Count, How, Made, Tree, Uses, mark_times};
use super::ends::{runtime_may_not_end_at, term_may_not_end_at};
use super::memory;
use super::typing::type_of_at;
use super::typing::{
    Entered, Locals, callee_binders_at, enter_branch_at, field_type_at, leave_branch,
};
use super::{CheckCode, CheckError, CheckInfo, Datum};
use crate::error::{CoreError, MAX_DEPTH};
use crate::eval::{Cx, eval_at, force_at, project_at};
use crate::ids::{FixId, GlobalId, JoinId, LetId, Lvl, Mark, MatchId, Name, Origin};
use crate::ids::{TelescopeId, TermId};
use crate::level::LevelGraph;
use crate::store::TermStore;
use crate::term::{BranchData, FixData, FixKind, MatchData, PiClass, Range, Term};
use crate::value::{Env, Value};

/// The three errors that only mean "this definition is erased" (`lang.md` 1.2).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum ErasedKind {
    /// E1: a runtime `match` on an erased value outside rule 5 of `lang.md`
    /// 1.3. Reported as LUS4003.
    MatchOnErased,
    /// E2: a runtime mention of an erased definition or axiom. Reported as
    /// LUS4002.
    ErasedDefinition,
    /// E3: a runtime use of a path whose mark is `Erased`. Reported as
    /// LUS4001.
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

/// What an error calls the binding whose mark asked for the uses it refuses
/// (`lang.md` 1.2).
const THE_BINDING: &str = "the binding";

/// What an error calls the field of a pattern that asked for that mark: where
/// it was used more than once, or the `match` that left it unused
/// (`lang.md` 2.6).
const THE_FIELD: &str = "the field";

/// Counts the body of one definition, under no binder, at scale `Many`.
///
/// It reads `erased` and `may_not_end` as they stand and writes `let_marks`
/// and `loop_marks`, growing both to the ids it meets. The errors come in the
/// order of the walk; the driver sorts them by span.
///
/// A definition is counted again when a state variable of a loop in it that
/// is only passed on turns out to be `One` (`lang.md` 1.2), at most once for
/// each state variable, and the second count writes over the marks of the
/// first. Every other mark of a state is decided inside the loop, in one
/// count.
pub fn check_body(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    info: &mut CheckInfo,
    body: TermId,
) -> Result<Vec<UsageError>, CoreError> {
    let states = loop_states(cx.store(), body, 0)?;
    // The state variables that are only passed on and start at `One`,
    // since their first value would be left unconsumed otherwise.
    let mut forced: Vec<(FixId, u32)> = Vec::new();
    let mut errors = Vec::new();
    // Each count past the first forces one more state variable to `One`, and
    // none is forced twice, so `states` counts past the first is the whole of
    // it.
    for _ in 0..=states {
        let mut walk = Walk::new(cx, levels, info, &forced);
        walk.count(body, Mark::Many, 0)?;
        let again = walk.recount.filter(|which| !forced.contains(which));
        errors = walk.errors;
        match again {
            Some(which) => forced.push(which),
            None => return Ok(errors),
        }
    }
    Ok(errors)
}

// ---- what the walk carries ---------------------------------------------------

/// One binder in scope, with what the walk has counted for it.
#[derive(Clone, Debug)]
struct Slot {
    /// What the walk has counted, by path.
    tree: Tree,
    /// How many times it may be used at runtime. A `Let` starts at `Erased`
    /// and usage inference determines it when the binding goes out of scope
    /// (`lang.md` 1.2).
    mark: Mark,
    /// Its name, for the path an error shows.
    name: Name,
    /// Where the binder stands, which is where an error about a count of
    /// `Zero` goes.
    origin: Origin,
    /// Uses that the first value of a loop would make (`lang.md` 2.14).
    pending: Vec<Pending>,
    /// The mark its constructor declares, when this binder is a field of a
    /// value whose mark is not inferred yet. The field is then a path of that
    /// value, its uses decide the mark of the value, and it is not checked on
    /// its own (`lang.md` 2.6).
    part_of: Option<Mark>,
    /// Where a field that a `match` took out of this value asked for it to be
    /// `*`, which an error about a name inside its value names (`lang.md` 2.6).
    asked: Option<Origin>,
    /// The value of a binding, which is counted at the mark the binding gets
    /// (`lang.md` 1.2).
    value: Option<TermId>,
    /// The value this field is a path of, when `part_of` says it is one: the
    /// level of its base and the fields on the way (`lang.md` 2.6).
    whole: Option<(Lvl, Vec<u32>)>,
}

/// The uses the first value of a state variable that is only passed on would
/// make, kept until the binder it mentions is checked (`lang.md` 2.14).
#[derive(Clone, Debug)]
struct Pending {
    /// The loop the state variable belongs to.
    fix: FixId,
    /// Which state variable it is.
    index: u32,
    /// What its first value would use of this binder.
    tree: Tree,
}

/// A loop whose body the walk is inside, so that a call of its name counts
/// each argument at the mark of the state variable that receives it.
#[derive(Clone, Debug)]
struct ActiveLoop {
    /// The level of its name inside its body.
    self_level: Lvl,
    /// The marks of its state, as this fixed-point iteration has them.
    marks: Vec<Mark>,
    /// Whether this iteration still raises the marks, or checks them.
    joining: Joining,
    /// Whether the marks of this iteration are the ones decided, so that what
    /// is counted inside it is what the program does.
    settled: bool,
    /// The state variables whose values this iteration counts at `Many`, to
    /// learn whether they may be `*` (`lang.md` 1.2).
    probed: Vec<bool>,
    /// Those of them whose values, counted so, need something that is not
    /// there any number of times.
    failed: Vec<bool>,
}

/// What one iteration over the body of a loop is for (`lang.md` 1.2 and
/// 2.14).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Pass<'p> {
    /// Raises each mark until it covers the uses on every path.
    Raise,
    /// Finds the state variables at `One` that are not used exactly once on
    /// every path.
    Find,
    /// Counts the values of the state variables it marks at `Many`, with
    /// those at `Many`, and says which of them do not fit.
    Probe(&'p [bool]),
    /// Checks every state variable against the mark decided for it, and is
    /// the one iteration whose errors are reported.
    Settle,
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

/// How the branches of a `match` are put together.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Joining {
    /// Two branches that disagree give `Many`, which is the real rule.
    Join,
    /// The greater of the two, which is what "on every path" asks for while
    /// the marks of a loop are raised (`lang.md` 2.14).
    Greater,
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

/// One leaf of the tree of a binder: a path, the marks of the fields on the
/// way multiplied together, and what the walk counted there.
#[derive(Clone, Debug)]
struct Leaf {
    /// The fields of the path, by number.
    path: Vec<u32>,
    /// The same, by name, for the error.
    names: Vec<Name>,
    /// The marks of those fields, multiplied.
    fields_mark: Mark,
    /// What was counted there.
    uses: Uses,
}

/// What one fixed-point iteration over the body of a loop found.
struct Round {
    /// True when a mark of the state was raised.
    raised: bool,
    /// What the body used of the binders outside it: its captures.
    delta: Vec<Tree>,
    /// In `Pass::Find`, the state variables at `One` that are not used
    /// exactly once on every path.
    misfits: Vec<bool>,
    /// In `Pass::Probe`, the state variables whose values at `Many` do not
    /// fit.
    failed: Vec<bool>,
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
    /// The loops the walk is inside, the outermost first.
    loops: Vec<ActiveLoop>,
    /// What the walk refuses, in the order it found it.
    errors: Vec<UsageError>,
    /// False in an iteration whose errors are thrown away: the fixed point of
    /// `lang.md` 2.14, and the shadow count for its repeated first value.
    report: bool,
    /// The nearest place the source wrote around where the walk stands. An
    /// error about a term the checker wrote again points here.
    standing: Origin,
    /// How the branches of a `match` are put together here.
    joining: Joining,
    /// The binding whose value is counted at `Many`, which an error about a
    /// name inside that value names (`lang.md` 1.2).
    binding_origin: Option<Origin>,
    /// Where a field of that binding asked for `Many`, when one did.
    binding_field: Option<Origin>,
    /// Where the uses of a binding whose value is a path stand, so that the
    /// error about the path stands at the use of the name (`lang.md` 1.2).
    alias_blame: Option<Blame>,
    /// The state variables this count starts at `One` (`lang.md` 2.14).
    forced: Vec<(FixId, u32)>,
    /// The state variable that asks for the definition to be counted again.
    recount: Option<(FixId, u32)>,
}

impl<'a> Walk<'a> {
    /// A walk that has counted nothing yet.
    fn new(
        cx: &'a mut Cx,
        levels: &'a mut LevelGraph,
        info: &'a mut CheckInfo,
        forced: &[(FixId, u32)],
    ) -> Walk<'a> {
        Walk {
            cx,
            levels,
            info,
            locals: Locals::new(),
            slots: Vec::new(),
            loops: Vec::new(),
            errors: Vec::new(),
            report: true,
            standing: Origin::CHECKER,
            joining: Joining::Join,
            binding_origin: None,
            binding_field: None,
            alias_blame: None,
            forced: forced.to_vec(),
            recount: None,
        }
    }

    // ---- the scope ---------------------------------------------------------

    /// Brings a variable into scope at its mark. `slots` and `locals` grow
    /// together, so the index of a slot is the level of its binder.
    fn push_binder(&mut self, ty: Value, mark: Mark, name: Name, origin: Origin) -> Lvl {
        let level = self.locals.push_bound(ty, mark);
        self.slots.push(Slot {
            tree: Tree::new(),
            mark,
            name,
            origin,
            pending: Vec::new(),
            part_of: None,
            asked: None,
            value: None,
            whole: None,
        });
        level
    }

    /// Brings a transparent binding into scope, with no mark yet. `written`
    /// is its value as a term, counted once its mark is known.
    fn push_binding(
        &mut self,
        ty: Value,
        value: Value,
        written: TermId,
        name: Name,
        origin: Origin,
    ) -> Lvl {
        let level = self.locals.push_defined(ty, value);
        self.slots.push(Slot {
            tree: Tree::new(),
            mark: Mark::Erased,
            name,
            origin,
            pending: Vec::new(),
            part_of: None,
            asked: None,
            value: Some(written),
            whole: None,
        });
        level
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
    fn merge(&mut self, delta: Vec<Tree>, factor: Mark, rec: u32) -> Result<(), CoreError> {
        let notes = self.notes();
        for (slot, tree) in self.slots.iter_mut().zip(delta) {
            let scaled = tree.times(factor, &notes, rec)?;
            slot.tree = slot.tree.combine(&scaled, How::Add, rec)?;
        }
        Ok(())
    }

    /// Counts a term with everything around it set aside, and gives what it
    /// used of the binders in scope. Nothing it refuses is reported.
    fn count_apart(&mut self, term: TermId, scale: Mark, rec: u32) -> Result<Vec<Tree>, CoreError> {
        let width = self.slots.len();
        let saved = self.take_trees(width);
        let before = self.report;
        self.report = false;
        let answer = self.count(term, scale, rec);
        self.report = before;
        answer?;
        let delta = self.take_trees(width);
        self.put_trees(saved);
        Ok(delta)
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

    /// Keeps an error, unless this iteration throws its errors away.
    fn push_error(&mut self, error: UsageError) {
        if self.report {
            self.errors.push(error);
        }
    }

    /// How two branches are put together here.
    fn how(&self, left: Origin, right: Origin) -> How {
        match self.joining {
            Joining::Join => How::Join { left, right },
            Joining::Greater => How::Greater,
        }
    }

    // ---- the walk ----------------------------------------------------------

    /// Counts one term at a scale, the product of the marks of the positions
    /// around it (`lang.md` 1.1).
    fn count(&mut self, term: TermId, scale: Mark, rec: u32) -> Result<Flow, CoreError> {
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
    fn counted(&mut self, term: TermId, scale: Mark, rec: u32) -> Result<Flow, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        if scale == Mark::Erased {
            self.erased_position(term, next)?;
            return Ok(Flow::Normal);
        }
        let node = self.cx.store().term(term).ok_or(CoreError::BadId)?;
        let origin = self.origin_of(term);
        match node {
            Term::Var(_) | Term::Proj(_, _, _) => {
                self.use_path(term, scale, next)?;
                Ok(Flow::Normal)
            }
            Term::Global(id) => {
                self.mention(id, scale, origin);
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
            Term::Sort(..) | Term::Pi(_, _, _) | Term::TupleTy(_, _) => {
                self.erased_position(term, next)?;
                Ok(Flow::Normal)
            }
            Term::App(fun, args) => self.app(fun, args, scale, next),
            Term::Tuple(ty, fields) => {
                self.tuple(ty, fields, scale, next)?;
                Ok(Flow::Normal)
            }
            Term::Join(id) => {
                self.join(id, scale, next)?;
                Ok(Flow::Normal)
            }
            Term::Let(id) => self.binding(id, origin, scale, next),
            Term::Match(id) => self.match_on(id, origin, scale, next),
            Term::Lam(telescope, body) => {
                self.lam(telescope, body, origin, scale, next)?;
                Ok(Flow::Normal)
            }
            Term::Fix(id) => {
                self.local_function(id, None, origin, scale, next)?;
                Ok(Flow::Normal)
            }
        }
    }

    /// A term at scale `Erased`: nothing is counted, and it is only read for
    /// what may not end, which is LUS5003 (`lang.md` 2.8).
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
    fn use_path(&mut self, term: TermId, scale: Mark, rec: u32) -> Result<(), CoreError> {
        let Some(path) = self.read_path(term, rec)? else {
            return Err(CoreError::Malformed);
        };
        self.add_use(&path, scale, rec)
    }

    /// Adds `scale` at the node of the tree the path names.
    fn add_use(&mut self, path: &Path, scale: Mark, rec: u32) -> Result<(), CoreError> {
        match path.base {
            Base::Global(id) => {
                self.mention(id, scale, path.base_origin);
                Ok(())
            }
            Base::Var(level) => {
                let uses = self.one_use(path, Count::of(scale));
                let fields: Vec<u32> = path.fields.iter().map(|(number, _)| *number).collect();
                match self.slots.get_mut(level.0 as usize) {
                    Some(slot) => slot.tree.add_at(&fields, &uses, rec),
                    None => Err(CoreError::BadId),
                }
            }
        }
    }

    /// Adds uses already counted at the node of the tree the path names.
    fn add_uses(&mut self, path: &Path, uses: &Uses, rec: u32) -> Result<(), CoreError> {
        let Base::Var(level) = path.base else {
            return Ok(());
        };
        let fields: Vec<u32> = path.fields.iter().map(|(number, _)| *number).collect();
        match self.slots.get_mut(level.0 as usize) {
            Some(slot) => slot.tree.add_at(&fields, uses, rec),
            None => Err(CoreError::BadId),
        }
    }

    /// The places an error about a name inside the value of a binding counted
    /// at `Many` names: the binding, and the field that asked for that mark
    /// when one did (`lang.md` 1.2 and 2.6).
    fn notes(&self) -> Vec<(Origin, &'static str)> {
        let mut notes = Vec::new();
        if let Some(at) = self.binding_origin {
            notes.push((at, THE_BINDING));
            if let Some(field) = self.binding_field
                && field != at
            {
                notes.push((field, THE_FIELD));
            }
        }
        notes
    }

    /// One use of a path, with where an error about it stands.
    ///
    /// The value of a binding whose value is a path is read exactly as often
    /// as the name is, and the catch-all name of a `match` is such a binding
    /// (`lang.md` 2.6). So the error stands at the use of the name, which is
    /// what the source has, and not at the value the elaborator wrote.
    fn one_use(&self, path: &Path, count: Count) -> Uses {
        let notes = self.notes();
        let Some(alias) = self.alias_blame.as_ref().filter(|_| count == Count::Many) else {
            return Uses::once(count, path.origin, &notes);
        };
        let mut related = alias.related.clone();
        // One binding is named, the innermost: it is the one whose name was
        // used too often, and the aliases around it only pass that on.
        let named = related.iter().any(|(_, what)| *what == THE_BINDING);
        if !named {
            for note in notes {
                if note.0 != alias.at && !related.iter().any(|(had, _)| *had == note.0) {
                    related.push(note);
                }
            }
        }
        Uses {
            count,
            first: Some(path.origin),
            blame: Some(Blame {
                at: alias.at,
                made: alias.made,
                related,
            }),
        }
    }

    /// The mark of a path: the mark of its base times the mark of every field
    /// on the way (`lang.md` 2.4).
    ///
    /// A binding carries no mark until usage inference determines one
    /// (`lang.md` 1.2), and this use is
    /// one of the uses that inference reads. So a binding stands at `unknown`,
    /// the scale of the position it is used in, which is what the use adds to
    /// its tree and therefore a lower bound on the mark it will get.
    fn path_mark(&mut self, path: &Path, unknown: Mark, rec: u32) -> Result<Mark, CoreError> {
        let (mut mark, mut value, mut ty) = match path.base {
            Base::Var(level) => {
                let mark = match self.locals.mark(level) {
                    Some(_) => self
                        .slots
                        .get(level.0 as usize)
                        .map(|slot| slot.mark)
                        .ok_or(CoreError::BadId)?,
                    None => unknown,
                };
                let ty = self.locals.ty(level).cloned().ok_or(CoreError::BadId)?;
                (mark, Value::var(level), ty)
            }
            // A top-level name is unrestricted (`lang.md` 2.2).
            Base::Global(id) => {
                let declared = self.cx.signature().global(id).ok_or(CoreError::BadId)?.ty;
                let ty = eval_at(self.cx, &Env::empty(), declared, rec)?;
                let head = self.cx.store_mut().add(Term::Global(id), Origin::CHECKER);
                let value = eval_at(self.cx, &Env::empty(), head, rec)?;
                (Mark::Many, value, ty)
            }
        };
        for (field, name) in &path.fields {
            let (field_mark, field_ty) = field_type_at(self.cx, &value, &ty, *field, rec)?;
            mark = mark_times(mark, field_mark);
            value = project_at(self.cx, value, *field, *name, rec)?;
            ty = field_ty;
        }
        Ok(mark)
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
    /// checker has already found to be erased is kind E2 (`lang.md` 1.2).
    fn mention(&mut self, id: GlobalId, scale: Mark, origin: Origin) {
        if scale == Mark::Erased || !erased_global(self.info, id) {
            return;
        }
        self.push_error(UsageError {
            error: CheckError::new(origin, CheckCode::ErasedDefinitionAtRuntime)
                .with(DEFINITION, Datum::Global(id)),
            kind: Some(ErasedKind::ErasedDefinition),
        });
    }

    // ---- calls, tuples -----------------------------------------------------

    /// A call. The callee stands at the scale of the call, and argument `i` at
    /// that scale times the mark of binder `i` of the callee's type.
    fn app(
        &mut self,
        fun: TermId,
        args: Range<TermId>,
        scale: Mark,
        rec: u32,
    ) -> Result<Flow, CoreError> {
        let args = self.cx.store().terms(args).to_vec();
        // A `loop` is a `Fix` applied where it is written (`lang.md` 2.14).
        if let Some(Term::Fix(id)) = self.cx.store().term(fun) {
            let kind = self.cx.store().fix_data(id).ok_or(CoreError::BadId)?.kind;
            if kind == FixKind::Loop {
                let origin = self.origin_of(fun);
                self.local_function(id, Some(&args), origin, scale, rec)?;
                return Ok(Flow::Normal);
            }
        }
        // A call of the name of a loop that is being counted.
        if let Some(which) = self.loop_call(fun)? {
            let marks = self
                .loops
                .get(which)
                .map(|active| active.marks.clone())
                .ok_or(CoreError::BadId)?;
            if marks.len() != args.len() {
                return Err(CoreError::Arity);
            }
            self.probe_values(which, &args, rec)?;
            for (at, arg) in args.iter().enumerate() {
                let mark = marks.get(at).copied().ok_or(CoreError::Arity)?;
                self.count(*arg, mark_times(scale, mark), rec)?;
            }
            return Ok(Flow::Normal);
        }
        self.count(fun, scale, rec)?;
        let ty = type_of_at(self.cx, self.levels, &mut self.locals, fun, rec)?;
        // The type was found under the binders this walk stands in, so the
        // force inside it counts from here and is not a walk of its own.
        let binders = callee_binders_at(self.cx, &ty, rec)?;
        if binders.len() != args.len() {
            return Err(CoreError::Arity);
        }
        for (at, arg) in args.iter().enumerate() {
            let mark = binders.get(at).copied().unwrap_or(Mark::Many);
            self.count(*arg, mark_times(scale, mark), rec)?;
        }
        Ok(Flow::Normal)
    }

    /// Where in `loops` stands the loop a term is the name of, when it is one.
    fn loop_call(&self, fun: TermId) -> Result<Option<usize>, CoreError> {
        let Some(Term::Var(ix)) = self.cx.store().term(fun) else {
            return Ok(None);
        };
        let level = Lvl::of_index(self.locals.depth(), ix).ok_or(CoreError::BadId)?;
        Ok(self.loops.iter().rposition(|one| one.self_level == level))
    }

    /// Counts at `Many` each argument of a call of a loop that stands at the
    /// position of a state variable whose values are being tried at `*`, and
    /// notes the ones that do not fit (`lang.md` 1.2: an argument counts at
    /// the mark of the state variable that receives it).
    ///
    /// Only a call counted at the marks decided for every loop between it and
    /// the loop it calls says what the program does, so a call inside a loop
    /// whose marks are still being found is left to the last iteration of
    /// that loop.
    fn probe_values(&mut self, which: usize, args: &[TermId], rec: u32) -> Result<(), CoreError> {
        let active = self.loops.get(which).ok_or(CoreError::BadId)?;
        let inside = which.saturating_add(1);
        if !self.loops.iter().skip(inside).all(|inner| inner.settled) {
            return Ok(());
        }
        let asked: Vec<usize> = active
            .probed
            .iter()
            .zip(&active.failed)
            .enumerate()
            .filter(|(_, (probed, failed))| **probed && !**failed)
            .map(|(at, _)| at)
            .collect();
        for at in asked {
            let arg = *args.get(at).ok_or(CoreError::Arity)?;
            let delta = self.count_apart(arg, Mark::Many, rec)?;
            if self.fit_many(delta, rec)? {
                continue;
            }
            if let Some(failed) = self
                .loops
                .get_mut(which)
                .and_then(|active| active.failed.get_mut(at))
            {
                *failed = true;
            }
        }
        Ok(())
    }

    /// Whether what a value counted at `Many` used of the binders in scope
    /// fits: each of them is there any number of times (`lang.md` 1.2: at
    /// `*` an owned name inside the value fails).
    fn fit_many(&mut self, delta: Vec<Tree>, rec: u32) -> Result<bool, CoreError> {
        for (at, tree) in delta.iter().enumerate() {
            if tree.is_empty() {
                continue;
            }
            if !self.slot_fits_many(at, tree, rec)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether the uses of one binder that a value counted at `Many` made fit
    /// that binder.
    ///
    /// A binder with a mark fits when every path used is `*`. A binding has no
    /// mark yet: a path of it that is `1` asks it to be `*`, and then its own
    /// value is counted at `Many` too (`lang.md` 1.2). A field of a value
    /// whose mark is not inferred yet asks the same of that value, unless the
    /// field is `*` by its constructor (`lang.md` 2.6).
    fn slot_fits_many(&mut self, at: usize, tree: &Tree, rec: u32) -> Result<bool, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let slot = self.slots.get(at).cloned().ok_or(CoreError::BadId)?;
        let level = Lvl(u32::try_from(at).unwrap_or(u32::MAX));
        let ty = self.locals.ty(level).cloned().ok_or(CoreError::BadId)?;
        let leaves = self.leaves_of(tree, level, &ty, next)?;
        let used: Vec<Mark> = leaves
            .iter()
            .filter(|leaf| !leaf.uses.count.is_none())
            .map(|leaf| leaf.fields_mark)
            .collect();
        if used.is_empty() {
            return Ok(true);
        }
        let unmarked = self.locals.mark(level).is_none();
        let (own, asks_whole) = match (slot.part_of, &slot.whole) {
            (Some(own), Some(_)) => (own, true),
            _ if unmarked => (Mark::One, false),
            _ => {
                let fits = used
                    .iter()
                    .all(|fields| mark_times(slot.mark, *fields) == Mark::Many);
                return Ok(fits);
            }
        };
        let mut asks = false;
        for fields in used {
            match mark_times(own, fields) {
                Mark::Erased => return Ok(false),
                Mark::One => asks = true,
                Mark::Many => {}
            }
        }
        if !asks {
            return Ok(true);
        }
        if asks_whole {
            let Some((base, path)) = slot.whole else {
                return Ok(false);
            };
            let mut whole = Tree::new();
            whole.add_at(&path, &Uses::once(Count::Many, slot.origin, &[]), next)?;
            return self.slot_fits_many(base.0 as usize, &whole, next);
        }
        match slot.value {
            Some(value) => self.value_fits_many(at, value, next),
            None => Ok(false),
        }
    }

    /// Whether the value of the binding at a level fits when it is counted at
    /// `Many`. It is counted where it stands, with only the binders before it
    /// in scope, and everything is put back after.
    fn value_fits_many(&mut self, at: usize, value: TermId, rec: u32) -> Result<bool, CoreError> {
        let locals = self.locals.clone();
        let slots = self.slots.clone();
        let loops = self.loops.clone();
        self.shrink(at);
        self.loops
            .retain(|active| (active.self_level.0 as usize) < at);
        let answer = match self.count_apart(value, Mark::Many, rec) {
            Ok(delta) => self.fit_many(delta, rec),
            Err(error) => Err(error),
        };
        self.locals = locals;
        self.slots = slots;
        self.loops = loops;
        answer
    }

    /// A tuple value: its type term is a type, and field `i` stands at the
    /// scale times its mark in that type.
    fn tuple(
        &mut self,
        ty: TermId,
        fields: Range<TermId>,
        scale: Mark,
        rec: u32,
    ) -> Result<(), CoreError> {
        self.erased_position(ty, rec)?;
        let env = self.locals.env().clone();
        let value = eval_at(self.cx, &env, ty, rec)?;
        let Value::TupleTy(closure, _) = force_at(self.cx, value, rec)? else {
            return Err(CoreError::Malformed);
        };
        let marks: Vec<Mark> = self
            .cx
            .store()
            .telescope(closure.telescope)
            .ok_or(CoreError::BadId)?
            .iter()
            .map(|binder| binder.mark_shim())
            .collect();
        let written = self.cx.store().terms(fields).to_vec();
        if marks.len() != written.len() {
            return Err(CoreError::Malformed);
        }
        for (at, field) in written.iter().enumerate() {
            let mark = marks.get(at).copied().unwrap_or(Mark::Many);
            self.count(*field, mark_times(scale, mark), rec)?;
        }
        Ok(())
    }

    /// A permission over a record, from the permissions over its fields
    /// (`lang.md` 2.10): each of them is used where the whole is. The record,
    /// the address and the state say what the permission is over, which is a
    /// type and an erased position.
    fn join(&mut self, id: JoinId, scale: Mark, rec: u32) -> Result<(), CoreError> {
        let data = self.cx.store().join_data(id).ok_or(CoreError::BadId)?;
        for part in [data.record, data.ptr, data.state] {
            self.erased_position(part, rec)?;
        }
        for perm in self.cx.store().terms(data.perms).to_vec() {
            self.count(perm, scale, rec)?;
        }
        Ok(())
    }

    // ---- bindings ----------------------------------------------------------

    /// A `Let` (`lang.md` 1.2): the body is counted first with the binding in
    /// scope and no mark, the smallest mark under which every leaf fits is the
    /// mark of the binding, and then its value is counted at the scale times
    /// that mark.
    fn binding(
        &mut self,
        id: LetId,
        origin: Origin,
        scale: Mark,
        rec: u32,
    ) -> Result<Flow, CoreError> {
        let data = self.cx.store().let_data(id).ok_or(CoreError::BadId)?;
        self.erased_position_at(data.ty, origin, rec)?;
        let env = self.locals.env().clone();
        let ty = eval_at(self.cx, &env, data.ty, rec)?;
        let value = eval_at(self.cx, &env, data.value, rec)?;
        let here = self.locals.len();
        let level = self.push_binding(ty.clone(), value, data.value, data.name, origin);
        let flow = self.count(data.body, scale, rec)?;
        let slot = self.slots.get(here).cloned().ok_or(CoreError::BadId)?;
        self.shrink(here);

        let leaves = self.leaves_of(&slot.tree, level, &ty, rec)?;
        let mut mark = smallest_mark(&leaves);
        // Where the name of the binding was used too often, kept before the
        // leaves are read against the mark.
        let alias = first_blame(&leaves);
        // A value that may not end runs where it is written, so the binding is
        // never erased away (`lang.md` 2.8). Only what runs counts: a loop in
        // an erased position of the value is LUS5003, found when the value
        // is counted, and not a reason to keep the binding.
        if mark == Mark::Erased
            && runtime_may_not_end_at(
                self.cx.store(),
                self.cx.signature(),
                self.info,
                data.value,
                rec,
            )?
            .is_some()
        {
            mark = Mark::One;
        }
        // A binding the rest of the block never reaches is dropped in a body
        // control never gets past, which `lang.md` 2.6 excuses.
        let reported = keep_of(leaves, flow);
        self.report_leaves(&slot, &reported, mark);
        set_let_mark(self.info, id, mark);

        let before = self.binding_origin;
        let before_field = self.binding_field;
        let before_alias = self.alias_blame.clone();
        if mark == Mark::Many {
            self.binding_origin = Some(origin);
            self.binding_field = slot.asked;
            // A value that is a path is read where the name is read, so the
            // error about the path stands at the use of the name. This is
            // where the catch-all name of a `match` is read (`lang.md` 2.6).
            self.alias_blame = match self.read_path(data.value, rec)? {
                Some(_) => alias,
                None => None,
            };
        }
        self.count(data.value, mark_times(scale, mark), rec)?;
        self.binding_origin = before;
        self.binding_field = before_field;
        self.alias_blame = before_alias;
        Ok(flow)
    }

    // ---- what a binder owes ------------------------------------------------

    /// Every leaf of the tree of a binder, with the marks of the fields on the
    /// way multiplied together. A field of a record that no path reached is a
    /// leaf too when another field of the same record was reached
    /// (`lang.md` 2.10).
    fn leaves_of(
        &mut self,
        tree: &Tree,
        level: Lvl,
        ty: &Value,
        rec: u32,
    ) -> Result<Vec<Leaf>, CoreError> {
        let mut out = Vec::new();
        let mut path = Vec::new();
        let mut names = Vec::new();
        self.walk_leaves(
            tree,
            &Value::var(level),
            ty,
            Mark::One,
            &mut path,
            &mut names,
            &mut out,
            rec,
        )?;
        Ok(out)
    }

    /// The walk of [`Walk::leaves_of`], reading the tree against the type so
    /// that each field is met at the mark its record declares. An erased field
    /// that no path named weighs nothing: only a runtime read of the path
    /// itself is a use of it (`lang.md` 1.2).
    #[allow(clippy::too_many_arguments)]
    fn walk_leaves(
        &mut self,
        tree: &Tree,
        base: &Value,
        ty: &Value,
        fields_mark: Mark,
        path: &mut Vec<u32>,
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
                path: path.clone(),
                names: names.clone(),
                fields_mark,
                uses: tree.rest().clone(),
            });
            return Ok(());
        }
        let binders = self.record_binders(ty, next)?;
        for (at, (name, mark)) in binders.iter().enumerate() {
            let number = u32::try_from(at).unwrap_or(u32::MAX);
            let here = mark_times(fields_mark, *mark);
            path.push(number);
            names.push(*name);
            match tree.field(number) {
                Some(sub) => {
                    let (_, field_ty) = field_type_at(self.cx, base, ty, number, next)?;
                    let field_base = project_at(self.cx, base.clone(), number, *name, next)?;
                    self.walk_leaves(sub, &field_base, &field_ty, here, path, names, out, next)?;
                }
                // A use of the record as a whole is one use of every field of
                // it (`lang.md` 2.10), and an erased field has nothing there
                // to be used (`lang.md` 1.2): moving the record reads none of
                // them. What reads one is a path that names it, and such a
                // path reaches the tree, so it is the branch above.
                None => out.push(Leaf {
                    path: path.clone(),
                    names: names.clone(),
                    fields_mark: here,
                    uses: match here {
                        Mark::Erased => Uses::none(),
                        _ => tree.rest().clone(),
                    },
                }),
            }
            path.pop();
            names.pop();
        }
        Ok(())
    }

    /// The name and the mark of each field of a record type: a tuple, or a
    /// type with one constructor that refines no index (`lang.md` 2.10).
    fn record_binders(&mut self, ty: &Value, rec: u32) -> Result<Vec<(Name, Mark)>, CoreError> {
        let forced = force_at(self.cx, ty.clone(), rec)?;
        // A record in memory is its fields in memory (`lang.md` 2.10): the
        // fields of an address and of a permission are the fields of the
        // record in the cell, each at what a path on it stands at.
        if let Some(found) = memory::memory_of(self.cx, &forced) {
            let record = memory::record_of(&found).clone();
            let mark = memory::mark_of(&found);
            let depth = self.locals.depth();
            let fields = memory::fields_of(self.cx, self.levels, depth, &record, rec)?
                .ok_or(CoreError::Malformed)?;
            return Ok(fields
                .into_iter()
                .map(|field| {
                    // A field that is erased or whose type has no size
                    // occupies no cell: it is part of the stored value and has
                    // no path in memory (`lang.md` 2.10). Nothing of it is
                    // there to be used, so it weighs nothing in the usage of
                    // an address or of a permission.
                    let here = if field.cell { mark } else { Mark::Erased };
                    (field.name, here)
                })
                .collect());
        }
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
            .map(|binder| (binder.name, binder.mark_shim()))
            .collect())
    }

    /// Checks one binder on its way out of scope (`lang.md` 1.1 and 1.2).
    ///
    /// A body that control never gets past satisfies the check for a value it
    /// drops (`lang.md` 2.6), but not for one it used twice: the code before
    /// the empty `match` is what runs if the axiom that made the `Empty` was
    /// wrong.
    fn check_binder(
        &mut self,
        at: usize,
        mark: Mark,
        flow: Flow,
        rec: u32,
    ) -> Result<(), CoreError> {
        let slot = self.slots.get(at).cloned().ok_or(CoreError::BadId)?;
        let level = Lvl(u32::try_from(at).unwrap_or(u32::MAX));
        let ty = self.locals.ty(level).cloned().ok_or(CoreError::BadId)?;
        let leaves = self.leaves_of(&slot.tree, level, &ty, rec)?;
        let leaves = keep_of(leaves, flow);
        self.report_leaves(&slot, &leaves, mark);
        Ok(())
    }

    /// Reports every leaf that does not fit the mark of its path.
    fn report_leaves(&mut self, slot: &Slot, leaves: &[Leaf], mark: Mark) {
        for leaf in leaves {
            let want = mark_times(mark, leaf.fields_mark);
            if leaf.uses.count.fits(want) {
                continue;
            }
            // The first value of a loop may be what consumes this path
            // (`lang.md` 2.14).
            if leaf.uses.count == Count::Zero && self.ask_again(slot, leaf) {
                continue;
            }
            let erased_path = want == Mark::Erased && leaf.uses.count != Count::Zero;
            // The count shown is the one where the error stands: on a path
            // that does not use the value, that is `Zero` (`lang.md` 1.2).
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
                .with("mark", Datum::Mark(want))
                .with("count", Datum::Text(count.text()));
            for (origin, what) in related {
                error = error.at(origin, what);
            }
            self.push_error(UsageError {
                error,
                kind: erased_path.then_some(ErasedKind::ErasedPath),
            });
        }
    }

    /// Whether a leaf that nothing used is what the first value of a loop
    /// would have consumed. The definition is then counted again with that
    /// state variable at `One` (`lang.md` 2.14).
    fn ask_again(&mut self, slot: &Slot, leaf: &Leaf) -> bool {
        if !self.report {
            return false;
        }
        for pending in &slot.pending {
            if pending.tree.total_at(&leaf.path) == Count::Zero {
                continue;
            }
            if self.recount.is_none() {
                self.recount = Some((pending.fix, pending.index));
            }
            return true;
        }
        false
    }

    // ---- functions ---------------------------------------------------------

    /// A lambda: its body is counted apart with the binders at the marks of
    /// its telescope, each binder is checked, and what the body used of the
    /// binders outside is added times the scale (`lang.md` 1.1).
    fn lam(
        &mut self,
        telescope: TelescopeId,
        body: TermId,
        origin: Origin,
        scale: Mark,
        rec: u32,
    ) -> Result<(), CoreError> {
        let here = self.locals.len();
        let binders = self.open_telescope(telescope, origin, &[], rec)?;
        let saved = self.take_trees(here);
        let flow = self.count(body, Mark::One, rec)?;
        for at in here..here.saturating_add(binders) {
            let mark = self
                .slots
                .get(at)
                .map(|slot| slot.mark)
                .unwrap_or(Mark::Many);
            self.check_binder(at, mark, flow, rec)?;
        }
        self.shrink(here);
        let delta = self.take_trees(here);
        self.put_trees(saved);
        self.merge(delta, scale, rec)
    }

    /// Brings the binders of a telescope into scope, each at its own mark or
    /// at the mark `marks` gives it, and gives how many there were. Every
    /// binder type is an erased position.
    fn open_telescope(
        &mut self,
        telescope: TelescopeId,
        origin: Origin,
        marks: &[Mark],
        rec: u32,
    ) -> Result<usize, CoreError> {
        let binders = self
            .cx
            .store()
            .telescope(telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        for (at, binder) in binders.iter().enumerate() {
            self.erased_position(binder.ty, rec)?;
            let env = self.locals.env().clone();
            let ty = eval_at(self.cx, &env, binder.ty, rec)?;
            let mark = marks.get(at).copied().unwrap_or(binder.mark_shim());
            let stands = self.binder_origin(binder.ty, origin);
            self.push_binder(ty, mark, binder.name, stands);
        }
        Ok(binders.len())
    }

    /// A local function or a loop. `firsts` are the arguments a loop is
    /// applied to where it is written (`lang.md` 2.14).
    fn local_function(
        &mut self,
        id: FixId,
        firsts: Option<&[TermId]>,
        origin: Origin,
        scale: Mark,
        rec: u32,
    ) -> Result<(), CoreError> {
        let data = self.cx.store().fix_data(id).ok_or(CoreError::BadId)?;
        match data.kind {
            FixKind::Function => self.fix_function(&data, origin, scale, rec),
            FixKind::Loop => self.fix_loop(id, &data, firsts, origin, scale, rec),
        }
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

    /// A local function: a lambda that also has its own name in scope. A body
    /// that calls itself runs many times, so its captures are multiplied by
    /// `Many` first (`lang.md` 1.1).
    fn fix_function(
        &mut self,
        data: &FixData,
        origin: Origin,
        scale: Mark,
        rec: u32,
    ) -> Result<(), CoreError> {
        self.erased_position(data.result, rec)?;
        let self_ty = self.self_type(data, rec)?;
        let here = self.locals.len();
        let binders = self.open_telescope(data.telescope, origin, &[], rec)?;
        let self_level = self.push_binder(self_ty, Mark::Many, data.name, origin);
        let saved = self.take_trees(here);
        let flow = self.count(data.body, Mark::One, rec)?;
        let repeats = self
            .slots
            .get(self_level.0 as usize)
            .map(|slot| !slot.tree.is_empty())
            .unwrap_or(false);
        for at in here..here.saturating_add(binders) {
            let mark = self
                .slots
                .get(at)
                .map(|slot| slot.mark)
                .unwrap_or(Mark::Many);
            self.check_binder(at, mark, flow, rec)?;
        }
        self.shrink(here);
        let delta = self.take_trees(here);
        self.put_trees(saved);
        let factor = if repeats {
            mark_times(Mark::Many, scale)
        } else {
            scale
        };
        self.merge(delta, factor, rec)
    }

    /// A loop (`lang.md` 2.14). The marks of its state start at `Erased` and are
    /// raised until each covers the uses on every path; then the state
    /// variables at `One` that are not used exactly once on every path are
    /// decided (`lang.md` 1.2), and the body is counted once more at the marks
    /// decided, with the branches joined as they really are. Only that count
    /// reports.
    fn fix_loop(
        &mut self,
        id: FixId,
        data: &FixData,
        firsts: Option<&[TermId]>,
        origin: Origin,
        scale: Mark,
        rec: u32,
    ) -> Result<(), CoreError> {
        let arity = self.cx.store().telescope_len(data.telescope) as usize;
        // A loop is a `Fix` applied where it is written, and an `App` of the
        // wrong number of arguments is `CoreError::Arity` like any other.
        if let Some(firsts) = firsts
            && firsts.len() != arity
        {
            return Err(CoreError::Arity);
        }
        let mut marks = vec![Mark::Erased; arity];
        // A state variable an earlier count already found to be `One`
        // (`lang.md` 2.14).
        for (fix, index) in self.forced.clone() {
            if fix == id
                && let Some(mark) = marks.get_mut(index as usize)
            {
                *mark = Mark::One;
            }
        }
        // Each iteration raises at least one mark, and a mark rises at most
        // twice, so two iterations for each state variable and one that raises
        // nothing is the whole of the fixed point.
        let rounds = arity.saturating_mul(2).saturating_add(1);
        for _ in 0..rounds {
            let round = self.round(data, &mut marks, origin, Pass::Raise, rec)?;
            if !round.raised {
                break;
            }
        }
        let marks = self.decide(data, marks, firsts, origin, rec)?;
        let round = self.round(data, &mut marks.clone(), origin, Pass::Settle, rec)?;
        // The body runs many times, so its captures do too.
        self.merge(round.delta, mark_times(Mark::Many, scale), rec)?;

        if let Some(firsts) = firsts {
            self.keep_pending(id, &marks, firsts, arity, rec)?;
            for (at, first) in firsts.iter().enumerate() {
                let mark = marks.get(at).copied().ok_or(CoreError::Arity)?;
                self.count(*first, mark_times(scale, mark), rec)?;
            }
        }
        set_loop_marks(self.info, id, marks);
        Ok(())
    }

    /// Decides the state variables that the raised marks leave at `One` and
    /// that are not used exactly once on every path (`lang.md` 1.2).
    ///
    /// Such a state is counted like a binding: anything but one use on every
    /// path gives `*`, and at `*` a name inside its value that is not there
    /// any number of times fails. Its values are its first value and every
    /// argument at its position in a call of the loop, and an argument that
    /// is another state variable is counted at the mark of that one. So they
    /// are decided together, by a greatest fixed point: every one starts at
    /// `Many`, one whose values do not fit `Many` goes back to `One`, and the
    /// others are tried again with it there. A mark only goes from `Many` to
    /// `One`, so there is at most one iteration for each of them and one that
    /// changes nothing. Those left at `One` keep the error that names the
    /// path.
    fn decide(
        &mut self,
        data: &FixData,
        marks: Vec<Mark>,
        firsts: Option<&[TermId]>,
        origin: Origin,
        rec: u32,
    ) -> Result<Vec<Mark>, CoreError> {
        if !marks.contains(&Mark::One) {
            return Ok(marks);
        }
        let found = self.round(data, &mut marks.clone(), origin, Pass::Find, rec)?;
        let mut probed = found.misfits;
        // A first value stands outside the loop, so no mark of the state
        // changes what it needs, and it is counted once.
        if let Some(firsts) = firsts {
            for (asked, first) in probed.iter_mut().zip(firsts) {
                if !*asked {
                    continue;
                }
                let delta = self.count_apart(*first, Mark::Many, rec)?;
                if !self.fit_many(delta, rec)? {
                    *asked = false;
                }
            }
        }
        while probed.contains(&true) {
            let mut trial = marks.clone();
            for (mark, asked) in trial.iter_mut().zip(&probed) {
                if *asked {
                    *mark = Mark::Many;
                }
            }
            let tried = self.round(data, &mut trial.clone(), origin, Pass::Probe(&probed), rec)?;
            if !tried.failed.contains(&true) {
                return Ok(trial);
            }
            for (asked, failed) in probed.iter_mut().zip(&tried.failed) {
                if *failed {
                    *asked = false;
                }
            }
        }
        Ok(marks)
    }

    /// Brings the state of a loop and its own name into scope, and gives where
    /// the scope began, how many state variables there are and the level of
    /// the name.
    fn open_loop(
        &mut self,
        data: &FixData,
        marks: &[Mark],
        origin: Origin,
        rec: u32,
    ) -> Result<(usize, usize, Lvl), CoreError> {
        self.erased_position(data.result, rec)?;
        let self_ty = self.self_type(data, rec)?;
        let here = self.locals.len();
        let arity = self.open_telescope(data.telescope, origin, marks, rec)?;
        let self_level = self.push_binder(self_ty, Mark::Many, data.name, origin);
        Ok((here, arity, self_level))
    }

    /// One iteration over the body of a loop, with the state at the marks it
    /// has so far. `Pass::Raise` raises a mark that the uses do not fit;
    /// `Pass::Find` and `Pass::Probe` read the body with the branches joined as
    /// they are, and `Pass::Settle` checks every state variable against the
    /// mark decided for it.
    fn round(
        &mut self,
        data: &FixData,
        marks: &mut [Mark],
        origin: Origin,
        pass: Pass<'_>,
        rec: u32,
    ) -> Result<Round, CoreError> {
        let joining = match pass {
            Pass::Raise => Joining::Greater,
            _ => Joining::Join,
        };
        // Only the iteration at the decided marks says something a reader
        // should see: the others walk the same body with other marks.
        let before_join = self.joining;
        let before_report = self.report;
        self.joining = joining;
        self.report = self.report && pass == Pass::Settle;
        let opened = self.open_loop(data, marks, origin, rec);
        let (here, arity, self_level) = match opened {
            Ok(opened) => opened,
            Err(error) => {
                self.joining = before_join;
                self.report = before_report;
                return Err(error);
            }
        };
        let probed = match pass {
            Pass::Probe(probed) => probed.to_vec(),
            _ => Vec::new(),
        };
        self.loops.push(ActiveLoop {
            self_level,
            marks: marks.to_vec(),
            joining,
            settled: pass == Pass::Settle,
            probed,
            failed: vec![false; arity],
        });
        let saved = self.take_trees(here);
        let flow = self.count(data.body, Mark::One, rec);
        self.joining = before_join;
        self.report = before_report;
        let failed = self
            .loops
            .pop()
            .map(|active| active.failed)
            .unwrap_or_default();
        let flow = flow?;

        let mut raised = false;
        let mut misfits = vec![false; arity];
        for at in 0..arity {
            let slot_at = here.saturating_add(at);
            let mark = marks.get(at).copied().unwrap_or(Mark::Erased);
            match pass {
                Pass::Settle => {
                    self.check_binder(slot_at, mark, flow, rec)?;
                    continue;
                }
                Pass::Find => {
                    if mark == Mark::One
                        && !self.used_once(slot_at, flow, rec)?
                        && let Some(misfit) = misfits.get_mut(at)
                    {
                        *misfit = true;
                    }
                    continue;
                }
                Pass::Probe(_) => continue,
                Pass::Raise => {}
            }
            let slot = self.slots.get(slot_at).cloned().ok_or(CoreError::BadId)?;
            let level = Lvl(u32::try_from(slot_at).unwrap_or(u32::MAX));
            let ty = self.locals.ty(level).cloned().ok_or(CoreError::BadId)?;
            let leaves = self.leaves_of(&slot.tree, level, &ty, rec)?;
            if leaves
                .iter()
                .all(|leaf| leaf.uses.count.fits(mark_times(mark, leaf.fields_mark)))
            {
                continue;
            }
            // `One` when every leaf is `Zero` or `One` on every path, `Many`
            // when not. Marks only rise, so this ends.
            let cover = if leaves.iter().all(|leaf| leaf.uses.count != Count::Many) {
                Mark::One
            } else {
                Mark::Many
            };
            let higher = if cover > mark { cover } else { mark };
            if higher != mark
                && let Some(slot) = marks.get_mut(at)
            {
                *slot = higher;
                raised = true;
            }
        }
        self.shrink(here);
        let delta = self.take_trees(here);
        self.put_trees(saved);
        Ok(Round {
            raised,
            delta,
            misfits,
            failed,
        })
    }

    /// Whether a state variable at `One` is used exactly once on every path.
    /// A path of it that nothing used but that the first value of an inner
    /// loop would consume is left to that loop (`lang.md` 1.2), as the check
    /// of the binder does.
    fn used_once(&mut self, at: usize, flow: Flow, rec: u32) -> Result<bool, CoreError> {
        let slot = self.slots.get(at).cloned().ok_or(CoreError::BadId)?;
        let level = Lvl(u32::try_from(at).unwrap_or(u32::MAX));
        let ty = self.locals.ty(level).cloned().ok_or(CoreError::BadId)?;
        let leaves = self.leaves_of(&slot.tree, level, &ty, rec)?;
        let leaves = keep_of(leaves, flow);
        Ok(leaves.iter().all(|leaf| {
            let pending = leaf.uses.count == Count::Zero
                && slot
                    .pending
                    .iter()
                    .any(|pending| pending.tree.total_at(&leaf.path) != Count::Zero);
            mark_times(Mark::One, leaf.fields_mark) != Mark::One
                || leaf.uses.count.fits(Mark::One)
                || pending
        }))
    }

    /// Keeps the uses the first value of each state variable that is only
    /// passed on would make (`lang.md` 2.14).
    ///
    /// Only passed on is read off the count alone: a state variable that ends
    /// the fixed point at `Erased` has no use to count (`lang.md` 1.2),
    /// whatever its occurrences look like. A use that is only read at the mark
    /// of the variable itself — an argument of its own position, or the value
    /// of a binding whose mark that argument decides — counts nothing while
    /// the variable is erased, so there is nothing else to ask.
    fn keep_pending(
        &mut self,
        id: FixId,
        marks: &[Mark],
        firsts: &[TermId],
        arity: usize,
        rec: u32,
    ) -> Result<(), CoreError> {
        for at in 0..arity {
            if marks.get(at).copied() != Some(Mark::Erased) {
                continue;
            }
            let first = *firsts.get(at).ok_or(CoreError::Arity)?;
            let index = u32::try_from(at).unwrap_or(u32::MAX);
            let pending = self.count_apart(first, Mark::One, rec)?;
            for (slot, tree) in self.slots.iter_mut().zip(pending) {
                if tree.is_empty() {
                    continue;
                }
                slot.pending.push(Pending {
                    fix: id,
                    index,
                    tree,
                });
            }
        }
        Ok(())
    }

    // ---- `match` -----------------------------------------------------------

    /// A `match` (`lang.md` 1.2 and 2.6). Each branch is counted apart and the
    /// branches are joined leaf by leaf; a branch that control never gets past
    /// joins what it used, and what it left unused is the identity of the
    /// join.
    fn match_on(
        &mut self,
        id: MatchId,
        origin: Origin,
        scale: Mark,
        rec: u32,
    ) -> Result<Flow, CoreError> {
        let data = self.cx.store().match_data(id).ok_or(CoreError::BadId)?;
        self.erased_position(data.motive, rec)?;
        let Some(path) = self.read_path(data.scrutinee, rec)? else {
            return Err(CoreError::Malformed);
        };
        let mark = self.path_mark(&path, scale, rec)?;
        // A top-level name is never counted, but an erased one may not be
        // mentioned at runtime at all (`lang.md` 2.2).
        if let Base::Global(global) = path.base {
            self.mention(global, scale, path.base_origin);
        }
        self.branches(&data, &path, mark, origin, scale, rec)
    }

    /// The branches of a `match`, once its scrutinee is read.
    fn branches(
        &mut self,
        data: &MatchData,
        path: &Path,
        mark: Mark,
        origin: Origin,
        scale: Mark,
        rec: u32,
    ) -> Result<Flow, CoreError> {
        // Rule 5 of `lang.md` 1.3. A `match` on a subsingleton binds nothing
        // at runtime and compiles to the branch body, so it reads nothing and
        // is no use of the value. An erased scrutinee is never counted, so a
        // `match` outside the rule is the one error and not two.
        let reads = !self.subsingleton(data, rec)?;
        if mark == Mark::Erased && reads {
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
            let (delta, flow) = self.branch(data, branch, path, mark, reads, origin, scale, rec)?;
            let delta = excuse(delta, flow, rec)?;
            joined = Some(self.fold(joined, delta, stands, rec)?);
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
            joined = Some(self.fold(joined, delta, stands, rec)?);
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

    /// Joins one more branch into what the branches before it gave.
    fn fold(
        &mut self,
        joined: Option<(Vec<Tree>, Origin)>,
        delta: Vec<Tree>,
        stands: Origin,
        rec: u32,
    ) -> Result<(Vec<Tree>, Origin), CoreError> {
        let Some((left, at)) = joined else {
            return Ok((delta, stands));
        };
        let how = self.how(at, stands);
        let mut out = Vec::with_capacity(left.len());
        for (one, other) in left.iter().zip(delta.iter()) {
            out.push(one.combine(other, how, rec)?);
        }
        Ok((out, at))
    }

    /// One branch of a constructor: taking the value apart is one use of the
    /// scrutinee, unless the type is a subsingleton and there is nothing to
    /// read; its fields come into scope at the mark of the scrutinee times
    /// their own, and each is checked on the way out.
    ///
    /// A scrutinee whose mark is not inferred yet is taken apart at the mark
    /// its fields ask for (`lang.md` 2.6): each field is a path of it, and
    /// what the branch does with the fields is what this branch adds to the
    /// scrutinee, in place of the one use.
    #[allow(clippy::too_many_arguments)]
    fn branch(
        &mut self,
        data: &MatchData,
        branch: &BranchData,
        path: &Path,
        mark: Mark,
        reads: bool,
        origin: Origin,
        scale: Mark,
        rec: u32,
    ) -> Result<(Vec<Tree>, Flow), CoreError> {
        let width = self.slots.len();
        let names = self.branch_names(branch)?;
        let saved = self.take_trees(width);
        let entered = enter_branch_at(self.cx, self.levels, &mut self.locals, *data, *branch, rec)?;
        let unmarked = self.unmarked(path);
        let whole = match path.base {
            Base::Var(level) if unmarked => Some((
                level,
                path.fields.iter().map(|(number, _)| *number).collect(),
            )),
            _ => None,
        };
        self.open_fields(&entered, &names, mark, origin, whole);
        // A state of a loop starts erased and is raised by what the body uses
        // of it (`lang.md` 1.2), and a `match` that reads its tag is one of
        // those uses. It counts while the marks are being raised, so that the
        // mark rises; once they are fixed, an erased scrutinee is the one
        // error above and not a use as well.
        let takes = reads && (mark != Mark::Erased || self.state_being_raised(path));
        if takes && !unmarked {
            self.add_use(path, scale, rec)?;
        }
        let flow = self.count(branch.body, scale, rec)?;
        let mut parts = Vec::new();
        for at in width..self.slots.len() {
            let slot = self.slots.get(at).ok_or(CoreError::BadId)?;
            match slot.part_of {
                Some(own) => {
                    let found = self.part_uses(at, own, flow, rec)?;
                    parts.extend(found);
                }
                None => {
                    let field_mark = slot.mark;
                    self.check_binder(at, field_mark, flow, rec)?;
                }
            }
        }
        if takes && unmarked {
            let take = self.one_use(path, Count::of(scale));
            let asked = match take.count {
                Count::Many => None,
                _ => asked_by(&parts, self.joining),
            };
            let uses = demand(take, &parts, self.joining, origin);
            self.add_uses(path, &uses, rec)?;
            if let Base::Var(level) = path.base
                && let Some(slot) = self.slots.get_mut(level.0 as usize)
                && slot.asked.is_none()
            {
                slot.asked = asked;
            }
        }
        self.slots.truncate(width);
        leave_branch(self.cx, &mut self.locals, entered);
        let delta = self.take_trees(width);
        self.put_trees(saved);
        Ok((delta, flow))
    }

    /// Whether a path stands on a value whose mark is not inferred yet: a
    /// binding, or a field that a `match` took out of one (`lang.md` 1.2 and
    /// 2.6).
    fn unmarked(&self, path: &Path) -> bool {
        let Base::Var(level) = path.base else {
            return false;
        };
        self.locals.mark(level).is_none()
            || self
                .slots
                .get(level.0 as usize)
                .is_some_and(|slot| slot.part_of.is_some())
    }

    /// What a field of a value whose mark is not inferred yet asks of that
    /// mark, one entry for each leaf of the field: a count that fits the mark
    /// of the value exactly when the leaf fits the mark of its path, with
    /// where a count of `Zero` stands (`lang.md` 1.1 and 2.6).
    ///
    /// A leaf whose own path is erased asks nothing of the value, since
    /// nothing times `0` is more than `0`, so it is checked here against its
    /// binder, as any field is.
    fn part_uses(
        &mut self,
        at: usize,
        own: Mark,
        flow: Flow,
        rec: u32,
    ) -> Result<Vec<(Uses, Origin)>, CoreError> {
        let slot = self.slots.get(at).cloned().ok_or(CoreError::BadId)?;
        let level = Lvl(u32::try_from(at).unwrap_or(u32::MAX));
        let ty = self.locals.ty(level).cloned().ok_or(CoreError::BadId)?;
        let leaves = self.leaves_of(&slot.tree, level, &ty, rec)?;
        let leaves = keep_of(leaves, flow);
        let mut parts = Vec::new();
        let mut erased = Vec::new();
        for leaf in leaves {
            match mark_times(own, leaf.fields_mark) {
                Mark::Erased => erased.push(leaf),
                // A `*` path takes any count, once the value is there at all:
                // a use of it asks the value for `1` or more.
                Mark::Many => {
                    if !matches!(leaf.uses.count, Count::Zero | Count::Excused) {
                        parts.push((
                            Uses {
                                count: Count::One,
                                first: leaf.uses.first,
                                blame: None,
                            },
                            slot.origin,
                        ));
                    }
                }
                // The first value of a loop may be what consumes this path
                // (`lang.md` 2.14), and then the count is taken again.
                Mark::One => {
                    if leaf.uses.count == Count::Zero && self.ask_again(&slot, &leaf) {
                        continue;
                    }
                    parts.push((leaf.uses, slot.origin));
                }
            }
        }
        self.report_leaves(&slot, &erased, slot.mark);
        Ok(parts)
    }

    /// Whether the base of a path is a state variable of a loop whose marks
    /// are still being raised.
    fn state_being_raised(&self, path: &Path) -> bool {
        let Base::Var(level) = path.base else {
            return false;
        };
        self.loops.iter().any(|active| {
            let arity = u32::try_from(active.marks.len()).unwrap_or(u32::MAX);
            active.joining == Joining::Greater
                && level.0 < active.self_level.0
                && level.0 >= active.self_level.0.saturating_sub(arity)
        })
    }

    /// Gives a slot to each field a branch brought into scope. A field stands
    /// at the mark of the scrutinee times its own (`lang.md` 2.4), and the
    /// error of one that nothing uses points at the `match`, since the type it
    /// is declared with is written somewhere else. When the mark of the
    /// scrutinee is not inferred yet, a field that is not erased is a path of
    /// it and waits for that mark (`lang.md` 2.6); `whole` is then that
    /// scrutinee, as a level and the fields on the way.
    fn open_fields(
        &mut self,
        entered: &Entered,
        names: &[Name],
        mark: Mark,
        origin: Origin,
        whole: Option<(Lvl, Vec<u32>)>,
    ) {
        for (at, (_, field_mark)) in entered.fields.iter().enumerate() {
            let here = mark_times(mark, *field_mark);
            let part = whole.as_ref().filter(|_| here != Mark::Erased);
            self.slots.push(Slot {
                tree: Tree::new(),
                mark: here,
                name: names.get(at).copied().unwrap_or(Name(0)),
                origin,
                pending: Vec::new(),
                part_of: part.map(|_| *field_mark),
                asked: None,
                value: None,
                whole: part.cloned(),
            });
        }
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

    /// Whether the type of a scrutinee has at most one constructor with every
    /// field erased, which is what rule 5 of `lang.md` 1.3 allows a runtime
    /// `match` on an erased value to be.
    ///
    /// A `match` with no branch and no catch-all is a refutation: it looks at
    /// nothing, so nothing of the value is read and the rule is met whatever
    /// the type has. The other half of rule 5, a type with no size whose
    /// constructors the checker has to count, waits on `lang.md` 3.3.
    fn subsingleton(&mut self, data: &MatchData, rec: u32) -> Result<bool, CoreError> {
        if data.branches.is_empty() && data.default.is_none() {
            return Ok(true);
        }
        let ty = type_of_at(self.cx, self.levels, &mut self.locals, data.scrutinee, rec)?;
        let telescope = match force_at(self.cx, ty, rec)? {
            Value::TupleTy(closure, _) => closure.telescope,
            Value::TypeCon(id, _) => {
                let decl = self.cx.signature().type_con(id).ok_or(CoreError::BadId)?;
                match decl.ctors.as_slice() {
                    [] => return Ok(true),
                    [only] => {
                        self.cx
                            .signature()
                            .ctor(*only)
                            .ok_or(CoreError::BadId)?
                            .fields
                    }
                    _ => return Ok(false),
                }
            }
            _ => return Err(CoreError::Malformed),
        };
        Ok(self
            .cx
            .store()
            .telescope(telescope)
            .ok_or(CoreError::BadId)?
            .iter()
            .all(|binder| binder.mark_shim() == Mark::Erased))
    }
}

// ---- the tables the pass writes and reads ------------------------------------

/// Whether the checker has already found this definition to be erased.
fn erased_global(info: &CheckInfo, id: GlobalId) -> bool {
    info.erased
        .get(id.index() as usize)
        .copied()
        .unwrap_or(false)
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
/// of `Zero` against a mark of `One` (`lang.md` 2.6). A leaf that was used
/// stands as it would anywhere, because the code before the empty `match` is
/// what runs if the axiom that made the `Empty` was wrong (`lang.md` 2.6).
fn keep_of(leaves: Vec<Leaf>, flow: Flow) -> Vec<Leaf> {
    match flow {
        Flow::Normal => leaves,
        Flow::Neutral => leaves
            .into_iter()
            .filter(|leaf| leaf.uses.count != Count::Zero)
            .collect(),
    }
}

/// What one branch that takes apart a value whose mark is not inferred yet
/// adds to it (`lang.md` 2.6). `take` is the one use of taking it apart, and
/// each part is a count a field asks of the value's mark, with where the field
/// stands. The value fits a mark when every one of them does, and that is the
/// join of `lang.md` 1.1: `1` when each is used exactly once, `*` otherwise.
/// A disagreement stands at the field that was left unused, and a count of
/// more than once keeps the place its own uses gave it.
///
/// While the marks of a loop are raised, a field its state has not reached
/// yet is left unused only for now, so the greater count is taken instead,
/// as for the branches (`lang.md` 2.14).
fn demand(take: Uses, parts: &[(Uses, Origin)], joining: Joining, origin: Origin) -> Uses {
    parts.iter().fold(take, |joined, (part, at)| match joining {
        Joining::Join => joined.join(part, origin, *at),
        Joining::Greater => joined.greater(part),
    })
}

/// Where the first field that asks a value for `*` stands: its use past the
/// first when it is used more than once, else the `match` that left it unused.
/// While the marks of a loop are raised, a field left unused asks nothing yet
/// (`lang.md` 2.14).
///
/// A use that is too many because a binding around it is `*` names the field
/// that asked for that, and that field is the one named here too: it is where
/// the program would change, however many bindings stand in between.
fn asked_by(parts: &[(Uses, Origin)], joining: Joining) -> Option<Origin> {
    let many = parts
        .iter()
        .find(|(part, _)| part.count == Count::Many)
        .map(|(part, at)| match &part.blame {
            Some(blame) => blame
                .related
                .iter()
                .find(|(_, what)| *what == THE_FIELD)
                .map_or(blame.at, |(field, _)| *field),
            None => part.first.unwrap_or(*at),
        });
    let unused = || {
        parts
            .iter()
            .find(|(part, _)| part.count == Count::Zero)
            .map(|(_, at)| *at)
            .filter(|_| joining == Joining::Join)
    };
    many.or_else(unused)
}

/// The smallest of `Erased`, `One` and `Many` under which every leaf fits, the
/// mark of a leaf being that mark times the marks of its fields
/// (`lang.md` 1.2 and 2.10).
///
/// When no mark fits, a leaf whose own fields multiply to `Erased` is used
/// anyway. `Many` is what then lets the binder check report that use as kind
/// E3, which is the usage error described by `lang.md` 1.1.
fn smallest_mark(leaves: &[Leaf]) -> Mark {
    for mark in [Mark::Erased, Mark::One, Mark::Many] {
        let fits = leaves
            .iter()
            .all(|leaf| leaf.uses.count.fits(mark_times(mark, leaf.fields_mark)));
        if fits {
            return mark;
        }
    }
    Mark::Many
}

/// Where the first leaf that was used more than once on one path says the
/// error about it stands. A binding used that often is `Many`, and its value
/// carries that place (`lang.md` 1.2).
///
/// A leaf that two branches disagree on is `Many` too, but its place is the
/// branch that does not use the value, which says nothing about how often the
/// value of the binding is read. Such a blame says who made it, and it is left
/// where it is.
fn first_blame(leaves: &[Leaf]) -> Option<Blame> {
    leaves
        .iter()
        .filter(|leaf| leaf.uses.count == Count::Many)
        .find_map(|leaf| {
            leaf.uses
                .blame
                .clone()
                .filter(|blame| blame.made == Made::Use)
        })
}

// ---- two readings of a term --------------------------------------------------

/// How many state variables the loops of a term have together, which bounds
/// how often the loop rule can ask for the definition to be counted again
/// (`lang.md` 2.14).
fn loop_states(store: &TermStore, term: TermId, rec: u32) -> Result<u32, CoreError> {
    let mut found = 0u32;
    let mut stack = vec![(term, rec)];
    while let Some((term, rec)) = stack.pop() {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let node = store.term(term).ok_or(CoreError::BadId)?;
        if let Term::Fix(id) = node {
            let data = store.fix_data(id).ok_or(CoreError::BadId)?;
            if data.kind == FixKind::Loop {
                found = found.saturating_add(store.telescope_len(data.telescope));
            }
        }
        for part in children(store, node)? {
            stack.push((part, next));
        }
    }
    Ok(found)
}

/// Every term one node holds, in the order it is written.
fn children(store: &TermStore, node: Term) -> Result<Vec<TermId>, CoreError> {
    let telescope = |id| -> Result<Vec<TermId>, CoreError> {
        Ok(store
            .telescope(id)
            .ok_or(CoreError::BadId)?
            .iter()
            .map(|binder| binder.ty)
            .collect())
    };
    let terms = |range: Range<TermId>| -> Result<Vec<TermId>, CoreError> {
        let written = store.terms(range);
        if u32::try_from(written.len()).unwrap_or(u32::MAX) != range.len() {
            return Err(CoreError::BadId);
        }
        Ok(written.to_vec())
    };
    let mut parts = Vec::new();
    match node {
        Term::Var(_)
        | Term::Global(_)
        | Term::TypeCon(_)
        | Term::Ctor(_)
        | Term::Meta(_)
        | Term::Sort(..)
        | Term::Nat(_)
        | Term::U64(_)
        | Term::Str(_)
        | Term::Decided(_) => {}
        Term::Pi(id, result, _) => {
            parts.extend(telescope(id)?);
            parts.push(result);
        }
        Term::Lam(id, body) => {
            parts.extend(telescope(id)?);
            parts.push(body);
        }
        Term::App(fun, args) => {
            parts.push(fun);
            parts.extend(terms(args)?);
        }
        Term::Let(id) => {
            let data = store.let_data(id).ok_or(CoreError::BadId)?;
            parts.extend([data.ty, data.value, data.body]);
        }
        Term::TupleTy(id, _) => parts.extend(telescope(id)?),
        Term::Tuple(ty, fields) => {
            parts.push(ty);
            parts.extend(terms(fields)?);
        }
        Term::Proj(base, _, _) => parts.push(base),
        Term::Join(id) => {
            let data = store.join_data(id).ok_or(CoreError::BadId)?;
            parts.extend([data.record, data.ptr, data.state]);
            parts.extend(terms(data.perms)?);
        }
        Term::Match(id) => {
            let data = store.match_data(id).ok_or(CoreError::BadId)?;
            parts.extend([data.scrutinee, data.motive]);
            let branches = store.branches(data.branches);
            if u32::try_from(branches.len()).unwrap_or(u32::MAX) != data.branches.len() {
                return Err(CoreError::BadId);
            }
            parts.extend(branches.iter().map(|branch| branch.body));
            parts.extend(data.default);
        }
        Term::Fix(id) => {
            let data = store.fix_data(id).ok_or(CoreError::BadId)?;
            parts.extend(telescope(data.telescope)?);
            parts.extend([data.result, data.body]);
        }
    }
    Ok(parts)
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
    fn the_smallest_mark_is_the_first_one_every_leaf_fits() {
        let leaf = |count: Count, fields_mark: Mark| Leaf {
            path: Vec::new(),
            names: Vec::new(),
            fields_mark,
            uses: Uses::once(count, Origin(1), &[]),
        };
        assert_eq!(smallest_mark(&[leaf(Count::Zero, Mark::One)]), Mark::Erased);
        assert_eq!(smallest_mark(&[leaf(Count::One, Mark::One)]), Mark::One);
        assert_eq!(smallest_mark(&[leaf(Count::Many, Mark::One)]), Mark::Many);
        // One field used once and one that nothing reached: only `Many` takes
        // both.
        assert_eq!(
            smallest_mark(&[leaf(Count::One, Mark::One), leaf(Count::Zero, Mark::One)]),
            Mark::Many
        );
        // A leaf whose fields are erased and that is used anyway: no mark
        // fits, and `Many` is what reports it.
        assert_eq!(smallest_mark(&[leaf(Count::One, Mark::Erased)]), Mark::Many);
    }

    /// What one branch adds to a value whose mark is not inferred yet: `1`
    /// when every owned field is used once, `*` when one is used more or not
    /// at all (`lang.md` 2.6), and while the marks of a loop are raised a
    /// field left unused asks nothing yet (`lang.md` 2.14).
    #[test]
    fn a_field_asks_its_value_for_one_when_used_once_and_for_many_otherwise() {
        let take = Uses::once(Count::One, Origin(1), &[]);
        let part = |count: Count, at: u32| (Uses::once(count, Origin(at), &[]), Origin(9));
        let excused = Uses {
            count: Count::Excused,
            first: None,
            blame: None,
        };
        let asked = |parts: &[(Uses, Origin)], joining: Joining| {
            demand(take.clone(), parts, joining, Origin(8)).count
        };
        assert_eq!(asked(&[], Joining::Join), Count::One);
        assert_eq!(asked(&[part(Count::One, 5)], Joining::Join), Count::One);
        assert_eq!(asked(&[part(Count::Zero, 5)], Joining::Join), Count::Many);
        assert_eq!(asked(&[part(Count::Many, 5)], Joining::Join), Count::Many);
        assert_eq!(asked(&[(excused, Origin(9))], Joining::Join), Count::One);
        assert_eq!(asked(&[part(Count::Zero, 5)], Joining::Greater), Count::One);
        assert_eq!(
            asked(&[part(Count::Many, 5)], Joining::Greater),
            Count::Many
        );
        // A field left unused stands at the `match` that binds it, and one
        // used too often keeps the place its own uses gave it.
        let dropped = demand(
            take.clone(),
            &[part(Count::One, 5), part(Count::Zero, 6)],
            Joining::Join,
            Origin(8),
        );
        assert_eq!(
            dropped.blame.map(|blame| (blame.at, blame.made)),
            Some((Origin(9), Made::Join))
        );
        let heavy = demand(
            take.clone(),
            &[part(Count::Many, 5)],
            Joining::Join,
            Origin(8),
        );
        assert_eq!(
            heavy.blame.map(|blame| (blame.at, blame.made)),
            Some((Origin(5), Made::Use))
        );
    }

    /// The field an error names is the first that asked for `*`, and through
    /// a binding in between, the field that asked that binding for it.
    #[test]
    fn the_field_named_is_the_first_that_asked_for_many() {
        let zero = (Uses::none(), Origin(9));
        let many = (Uses::once(Count::Many, Origin(5), &[]), Origin(9));
        let through = (
            Uses::once(Count::Many, Origin(5), &[(Origin(7), THE_FIELD)]),
            Origin(9),
        );
        assert_eq!(asked_by(&[], Joining::Join), None);
        assert_eq!(
            asked_by(std::slice::from_ref(&zero), Joining::Join),
            Some(Origin(9))
        );
        assert_eq!(
            asked_by(std::slice::from_ref(&zero), Joining::Greater),
            None
        );
        assert_eq!(asked_by(&[zero, many], Joining::Join), Some(Origin(5)));
        assert_eq!(asked_by(&[through], Joining::Join), Some(Origin(7)));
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
