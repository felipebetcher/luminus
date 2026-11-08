//! A function type read one `Pi` at a time, through every `Pi` of a curried
//! type. The kind of a definition, whether a function is an action by its
//! type, and the sizes a `ghost function` hands over are each a question asked
//! of this one reading (`lang.md` 1.2, 2.2 and rule 6 of 1.3).

use crate::class::{self, Class4, class_of};
use crate::count;
use crate::eval::{Cx, OpenBinder, close_body, force_at, open_telescope};
use crate::value::Value;
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{Lvl, Mark, TermId};
use lus_term::term::{Binder, PiClass, Written};

use super::erased::used_once_under;

/// One step of a reading.
pub(crate) enum Step<'r> {
    /// A `Pi`: its binders as they are written, their types opened under
    /// fresh variables, the term of its result, and its class.
    Function {
        binders: Vec<Binder>,
        open: Vec<OpenBinder<'r>>,
        result: TermId,
        class: PiClass,
    },
    /// What the last `Pi` gives, or the whole type when it is no function
    /// type, forced.
    Done(Value<'r>),
}

/// A reading of a function type. Its binders are opened past `base`
/// variables, whose types `outer` gives, and each binder the reader enters
/// counts as a variable after those, of the type the reader gives it.
///
/// # Invariants
///
/// `types` has one entry per binder entered, so the next binder takes level
/// `base + types.len()`. `steps` is the number of [`Reading::next`] calls that
/// opened a `Pi`, and is the depth every evaluation of the reading counts from.
/// `rest` is the result of the last `Pi` opened, as a closure that has not been
/// forced since.
pub(crate) struct Reading<'a, 'r> {
    base: Lvl,
    outer: &'a dyn Fn(Lvl) -> Option<Value<'r>>,
    /// The types of the binders entered so far.
    types: Vec<Value<'r>>,
    /// What is left to read: the result of the last `Pi` opened.
    rest: Value<'r>,
    /// How many `Pi`s were opened.
    steps: u32,
}

impl<'a, 'r> Reading<'a, 'r> {
    /// A reading of the type `ty`, which stands under `base` variables.
    ///
    /// # Cost
    ///
    /// Constant: it stores its arguments and allocates nothing.
    ///
    pub(crate) fn new(
        base: Lvl,
        outer: &'a dyn Fn(Lvl) -> Option<Value<'r>>,
        ty: Value<'r>,
    ) -> Self {
        Reading {
            base,
            outer,
            types: Vec::new(),
            rest: ty,
            steps: 0,
        }
    }

    /// A reading of the closed type `ty`, whose binders are opened past
    /// `base` variables that have no type.
    ///
    pub(crate) fn closed(base: Lvl, ty: Value<'r>) -> Self {
        Reading::new(base, &no_local, ty)
    }

    /// The next `Pi`, opened under fresh variables after the binders
    /// entered so far, or what is left when it is no `Pi`. A type nested
    /// past `MAX_DEPTH` is one no source wrote, and `TooDeep`.
    ///
    /// # Cost
    ///
    /// Reads one `Pi` and no more. It forces `rest` once with [`force_at`],
    /// copies the binders of the telescope (the vector is cloned), calls
    /// [`open_telescope`] once, which evaluates the type of each binder, and
    /// evaluates the result term once with [`close_body`]. The work is linear
    /// in the width of the one `Pi` plus what those evaluations cost; a caller
    /// that reads a curried type of `n` `Pi`s calls it `n` times, and the
    /// reading as a whole is linear in the number of binders. It stops at
    /// [`MAX_DEPTH`] `Pi`s.
    ///
    /// # Invariants
    ///
    /// Never forces the result past the `Pi` it opens: the result is left in
    /// `rest` for the next call. Does not enter the binders; the caller does,
    /// with [`Reading::enter`].
    ///
    /// # Called by
    ///
    /// [`crate::check::action::acts_by_type`],
    /// `crate::check::ends::first_call_counts`,
    /// `crate::check::action::erased_arguments`,
    /// `crate::check::erased::by_type_written`,
    /// `crate::check::erased::unmarked`,
    /// `crate::check::erased::result_runs`,
    /// `crate::check::erased::declared_size`.
    pub(crate) fn next(&mut self, cx: &Cx<'r>) -> Result<Step<'r>, CoreError> {
        if self.steps >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let depth = self.steps;
        self.steps = self.steps.saturating_add(1);
        let forced = force_at(cx, self.rest, depth)?;
        let Value::Pi(closure, class) = forced else {
            self.rest = forced;
            return Ok(Step::Done(forced));
        };
        let binders = cx
            .store()
            .telescope(closure.telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let from = self.level().0;
        let vars: Vec<Value> = (0..binders.len())
            .map(|at| Value::var(Lvl(from.saturating_add(count(at)))))
            .collect();
        let open = open_telescope(cx, &closure, &vars, depth)?;
        self.rest = close_body(cx, &closure, &vars, depth)?;
        Ok(Step::Function {
            binders,
            open,
            result: closure.body,
            class,
        })
    }

    /// The result of the last `Pi` opened, forced.
    ///
    /// # Cost
    ///
    /// One [`force_at`] of `rest`, which was forced already if the last call was
    /// this one, and then a clone of the value, which shares it.
    ///
    /// # Called by
    ///
    /// [`crate::check::action::acts_by_type`],
    /// `crate::check::ends::first_call_counts`.
    pub(crate) fn result(&mut self, cx: &Cx<'r>) -> Result<Value<'r>, CoreError> {
        self.rest = force_at(cx, self.rest, self.steps)?;
        Ok(self.rest)
    }

    /// Enters one binder of the last `Pi` opened, of that type. The binders
    /// of a `Pi` are entered in order, and all of them before the next one
    /// is opened.
    ///
    pub(crate) fn enter(&mut self, ty: Value<'r>) {
        self.types.push(ty);
    }

    /// The level the next binder entered takes.
    ///
    pub(crate) fn level(&self) -> Lvl {
        Lvl(self.base.0.saturating_add(count(self.types.len())))
    }

    /// The class a binder of this type, with this mark written, is declared
    /// used once at, under the binders entered so far (`lang.md` 1.2).
    ///
    /// # Cost
    ///
    /// One [`used_once_under`] call: for a binder with no mark written it is
    /// one class walk of `ty` under the types entered so far, [`class_of`],
    /// and for a mark written it reads nothing. The lookup closure it hands
    /// over is constant time and clones the type it finds.
    ///
    /// # Called by
    ///
    /// [`crate::check::action::acts_by_type`],
    /// `crate::check::ends::first_call_counts`,
    /// `crate::check::erased::by_type_written`,
    /// `crate::check::erased::unmarked`.
    pub(crate) fn used_once(
        &self,
        cx: &Cx<'r>,
        written: Written,
        ty: &Value<'r>,
    ) -> Result<Option<Mark>, CoreError> {
        let lookup = |level: Lvl| self.type_at(level);
        used_once_under(
            cx,
            class::Locals::Lookup(self.level(), &lookup),
            written,
            ty,
        )
    }

    /// The class of a type under the binders entered so far.
    ///
    /// # Cost
    ///
    /// One walk of the type with [`class_of`], reading the types of variables
    /// from the binders entered so far. It does not cache: a caller that asks
    /// about every binder of a function type walks each binder type once.
    ///
    /// # Called by
    ///
    /// `crate::check::action::erased_arguments`,
    /// `crate::check::erased::by_type_written`,
    /// `crate::check::erased::result_runs`,
    /// `crate::check::erased::declared_size`.
    pub(crate) fn class_of(&self, cx: &Cx<'r>, ty: &Value<'r>) -> Result<Class4, CoreError> {
        let lookup = |level: Lvl| self.type_at(level);
        class_of(cx, class::Locals::Lookup(self.level(), &lookup), ty)
    }

    /// The type of the variable at a level: a binder entered, or one of the
    /// variables the type stands under.
    fn type_at(&self, level: Lvl) -> Option<Value<'r>> {
        match level.0.checked_sub(self.base.0) {
            Some(inner) => self.types.get(inner as usize).cloned(),
            None => (self.outer)(level),
        }
    }
}

/// The type of no variable: a closed type stands under none.
fn no_local<'r>(_: Lvl) -> Option<Value<'r>> {
    None
}
