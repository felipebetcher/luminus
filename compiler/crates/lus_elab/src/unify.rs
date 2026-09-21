//! Unification (m2.md B5): conversion with a handler that solves
//! metavariables, and the equations that wait.
//!
//! This file is the stub the orchestrator wrote before wave B-1. The types and
//! the signatures are final. The bodies are the least that is true: nothing is
//! solved, an equation that meets a meta waits, and the end of a definition
//! reports what is left. M2.5 replaces the bodies.

use std::rc::Rc;

use lus_core::conv::{Conv, ConvAt, ConvMode, NoSolving, Step, convert};
use lus_core::error::CoreError;
use lus_core::eval::{Cx, SavedDefs};
use lus_core::ids::{Lvl, MetaId, Name, Origin};
use lus_core::level::LevelGraph;
use lus_core::value::Value;

/// Where an equation was made: the place in the source, and the names of the
/// locals by level. The depth of the context is the number of names.
#[derive(Clone, Debug)]
pub struct UnifyAt {
    /// The use that made the equation.
    pub origin: Origin,
    /// The names of the locals in scope, outermost first.
    pub names: Rc<[Name]>,
}

impl UnifyAt {
    /// How many binders the two values stand under.
    pub fn depth(&self) -> Lvl {
        Lvl(u32::try_from(self.names.len()).unwrap_or(u32::MAX))
    }
}

/// An equation that cannot hold: what LUS2001 is made of.
#[derive(Clone)]
pub struct Mismatch {
    /// Where the equation was made.
    pub at: UnifyAt,
    /// What was found.
    pub left: Value,
    /// What was expected.
    pub right: Value,
    /// The sub-values where the difference is, and the path to them, when the
    /// comparison got that far.
    pub found: Option<(Value, Value, Vec<Step>)>,
    /// The local definitions the values are to be forced and printed under.
    pub defs: SavedDefs,
}

/// What `unify` fails with.
pub enum UnifyError {
    /// The two values are different.
    Mismatch(Box<Mismatch>),
    /// The core gave up: a term too deep, or an id nobody holds.
    Core(CoreError),
}

/// What the end of a definition fails with. Only the first is reported.
pub enum EndError {
    /// An equation that waited to the end, or that failed when it was tried
    /// again.
    Mismatch(Box<Mismatch>),
    /// A meta nothing solved: LUS2002.
    Unsolved(MetaId),
    /// The core gave up.
    Core(CoreError),
}

impl From<CoreError> for UnifyError {
    fn from(error: CoreError) -> Self {
        UnifyError::Core(error)
    }
}

impl From<CoreError> for EndError {
    fn from(error: CoreError) -> Self {
        EndError::Core(error)
    }
}

/// What decides a hole that unification left open (`lang.md` section 3). M4
/// has the real one.
pub trait HoleSolver {
    /// Tries to solve this meta, and says whether it did.
    fn solve(
        &mut self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        meta: MetaId,
    ) -> Result<bool, CoreError>;
}

/// The solver that decides nothing.
pub struct NoHoles;

impl HoleSolver for NoHoles {
    fn solve(
        &mut self,
        _cx: &mut Cx,
        _levels: &mut LevelGraph,
        _meta: MetaId,
    ) -> Result<bool, CoreError> {
        Ok(false)
    }
}

/// An equation that waits for a meta to be solved.
struct Postponed {
    at: UnifyAt,
    left: Value,
    right: Value,
    defs: SavedDefs,
}

/// The equations of one definition at a time.
#[derive(Default)]
pub struct Unifier {
    postponed: Vec<Postponed>,
    /// The number of metas there were when the definition began.
    first_meta: u32,
}

impl Unifier {
    /// A unifier with nothing waiting.
    pub fn new() -> Unifier {
        Unifier::default()
    }

    /// Marks the start of a definition: the metas made from here on are its
    /// own.
    pub fn begin_definition(&mut self, cx: &Cx) {
        self.first_meta = cx.metas().count();
        self.postponed.clear();
    }

    /// Makes `left`, what was found, equal to `right`, what was expected. `Ok`
    /// means they are equal or the equation waits.
    pub fn unify(
        &mut self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        at: UnifyAt,
        left: &Value,
        right: &Value,
    ) -> Result<(), UnifyError> {
        let conv_at = ConvAt {
            depth: at.depth(),
            mode: ConvMode::Full,
            origin: at.origin,
        };
        match convert(cx, levels, conv_at, left, right, &mut NoSolving)? {
            Conv::Equal => Ok(()),
            Conv::Stuck(_) => {
                self.postponed.push(Postponed {
                    at,
                    left: left.clone(),
                    right: right.clone(),
                    defs: cx.save_defs(),
                });
                Ok(())
            }
            Conv::Different {
                left: found_left,
                right: found_right,
                path,
            } => Err(UnifyError::Mismatch(Box::new(Mismatch {
                at,
                left: left.clone(),
                right: right.clone(),
                found: Some((found_left, found_right, path)),
                defs: cx.save_defs(),
            }))),
        }
    }

    /// Ends a definition: the pinned step, the holes, then the first error
    /// among what is left.
    pub fn end_of_definition(
        &mut self,
        cx: &mut Cx,
        _levels: &mut LevelGraph,
        _holes: &mut dyn HoleSolver,
    ) -> Result<(), EndError> {
        if let Some(first) = self.postponed.drain(..).next() {
            return Err(EndError::Mismatch(Box::new(Mismatch {
                at: first.at,
                left: first.left,
                right: first.right,
                found: None,
                defs: first.defs,
            })));
        }
        for index in self.first_meta..cx.metas().count() {
            let meta = MetaId::new(index);
            if !cx.metas().is_solved(meta) {
                return Err(EndError::Unsolved(meta));
            }
        }
        Ok(())
    }

    /// How many equations wait.
    pub fn postponed(&self) -> usize {
        self.postponed.len()
    }
}
