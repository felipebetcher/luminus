//! What the elaborator fails with, and the way from there to a `Diagnostic`.
//!
//! An [`ElabError`] holds everything the error needs but the text of values: a
//! value is written out only when the diagnostic is made, because writing it
//! quotes into the term store.

use lus_core::conv::Step;
use lus_core::error::CoreError;
use lus_core::eval::{Unfolding, close_body, force_at_with};
use lus_core::ids::{FixId, LetId, Lvl, Mark, MetaId, Name, TermId};
use lus_core::print::{InferredMarks, PrintOptions, print_open_term_with_marks};
use lus_core::quote::{QuoteMode, quote};
use lus_core::value::Value;
use lus_diag::codes::{self, Code};
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::Loc;

use crate::ctx::Ctx;
use crate::items::ItemRef;
use crate::session::ModuleId;
use crate::unify::Mismatch;
use lus_syntax::intern::Symbol;

/// What every elaboration rule gives back.
pub type Elab<T> = Result<T, ElabError>;

/// Why a definition failed. Only the first one of a definition is reported
/// (`lang.md` section 10).
pub enum ElabError {
    /// An error whose text is ready.
    Plain(Box<Diagnostic>),
    /// LUS2001: two types that cannot be made equal.
    Mismatch(Box<Mismatch>),
    /// LUS2002: a metavariable that nothing solved.
    Unsolved(MetaId),
    /// LUS3001, LUS3002 or LUS3003: a hole the checker could not decide, by
    /// its place among the holes of the run.
    Hole(u32),
    /// LUS2001 for a cast of `lang.md` 3.4 whose equation the checker could
    /// not prove: the mismatch as it was, and the hole that owed the equation.
    CastFailed(Box<CastFailure>),
    /// LUS9002 or LUS9003: the core gave up.
    Core(CoreError),
    /// The definition mentions something that was not checked, so this one is
    /// not checked either and gives no error (`lang.md` section 10).
    NotChecked(NotCheckedBecause),
}

/// A cast of `lang.md` 3.4 whose equation did not hold: the mismatch the value
/// reports, and where the equation stands among the holes of the run.
pub struct CastFailure {
    /// The equation between the two types, as `check` made it.
    pub mismatch: Box<Mismatch>,
    /// The hole that owed the equation, by its place among the holes the run
    /// looked at. A cast the checker stopped before making owes none.
    pub hole: Option<u32>,
    /// What the checker has to say about the cast, before what the hole says.
    pub notes: Vec<String>,
}

/// Why a definition is not checked.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NotCheckedBecause {
    /// A definition that failed and declared no type.
    Item(ItemRef),
    /// A name of a module that was not checked, which was reported already.
    Member {
        /// The module the name comes from.
        module: ModuleId,
        /// The name as the source wrote it.
        name: Symbol,
    },
}

impl From<CoreError> for ElabError {
    fn from(error: CoreError) -> Self {
        ElabError::Core(error)
    }
}

impl ElabError {
    /// An error with a code, a place and a message, and no data.
    pub fn at(code: Code, loc: Loc, message: impl Into<String>) -> ElabError {
        ElabError::Plain(Box::new(Diagnostic::new(code, loc, message)))
    }

    /// An error built with its data and its notes.
    pub fn of(diagnostic: Diagnostic) -> ElabError {
        ElabError::Plain(Box::new(diagnostic))
    }

    /// LUS9001: something of the language this compiler does not build yet.
    pub fn not_built_yet(loc: Loc, what: &str) -> ElabError {
        ElabError::of(
            Diagnostic::new(
                codes::NOT_BUILT_YET,
                loc,
                format!("this compiler cannot check {what} yet"),
            )
            .with_data("what", Data::str(what)),
        )
    }

    /// LUS2002 with the reason a form takes its type from where it is used.
    pub fn cannot_infer(loc: Loc, reason: &str) -> ElabError {
        ElabError::of(
            Diagnostic::new(codes::CANNOT_INFER, loc, reason.to_string())
                .with_data("reason", Data::str(reason)),
        )
    }
}

impl Ctx<'_> {
    /// The diagnostic an error gives, or `None` when it is not one: a
    /// definition that is not checked is listed and not reported.
    ///
    /// `at` is where an error with no place of its own points, which is the
    /// name of the definition.
    pub fn diagnostic(&mut self, error: &ElabError, at: Loc) -> Option<Diagnostic> {
        let made = self.made(error, at)?;
        // A definition gives the first error in it (`lang.md` section 10).
        // The verdict on a cast of 3.4 comes at the end of the definition, so
        // one that stands before this error has not had its say yet: it has it
        // here, and a cast whose equation the checker refutes wins.
        let Some(sooner) = self.cast_before(made.loc) else {
            return Some(made);
        };
        self.made(&sooner, at).or(Some(made))
    }

    /// The diagnostic of one error, as it stands.
    fn made(&mut self, error: &ElabError, at: Loc) -> Option<Diagnostic> {
        match error {
            ElabError::Plain(diagnostic) => Some((**diagnostic).clone()),
            ElabError::Mismatch(mismatch) => Some(self.mismatch(mismatch)),
            ElabError::Unsolved(meta) => Some(self.unsolved(*meta, at)),
            ElabError::Hole(hole) => crate::holes::error_of(self, *hole),
            ElabError::CastFailed(failure) => Some(self.cast_failed(failure)),
            ElabError::Core(error) => Some(core_error(error, at)),
            ElabError::NotChecked(_) => None,
        }
    }

    /// LUS2001: what was expected, what was found, and the first place where
    /// they differ.
    fn mismatch(&mut self, mismatch: &Mismatch) -> Diagnostic {
        let loc = self.loc(mismatch.at.origin);
        let names = mismatch.at.names.clone();
        let defs = mismatch.defs.clone();
        let was = self.cx_mut().swap_defs(defs);
        let (found, expected) = self.two_sides(&mismatch.left, &mismatch.right, &names, &[]);
        let difference = mismatch.found.clone().map(|place| {
            // The sub-values stand under the binders the comparison went
            // through, so they are shown with those names in scope.
            let (left, right) = self.two_sides(&place.left, &place.right, &names, &place.under);
            (left, right, steps(&place.path))
        });
        self.cx_mut().swap_defs(was);
        let mut diagnostic = Diagnostic::new(
            codes::TYPE_MISMATCH,
            loc,
            format!("expected `{expected}`, found `{found}`"),
        )
        .with_data("expected", Data::str(expected))
        .with_data("found", Data::str(found));
        if let Some((left, right, path)) = difference {
            diagnostic = diagnostic.with_data(
                "difference",
                Data::Map(vec![
                    ("at".to_string(), Data::str(path)),
                    ("expected".to_string(), Data::str(right)),
                    ("found".to_string(), Data::str(left)),
                ]),
            );
        }
        diagnostic
    }

    /// LUS2001 for a cast of `lang.md` 3.4: the ordinary mismatch, then the
    /// equation the checker could not prove and what its decision showed.
    ///
    /// The data of LUS2001 stay what they are, so a reader of the structured
    /// form gets the two types as it always does; the equation, the one line
    /// of LUS3001 or LUS3002 and everything they show are notes at the same
    /// place.
    fn cast_failed(&mut self, failure: &CastFailure) -> Diagnostic {
        let mut made = self.mismatch(&failure.mismatch);
        let loc = made.loc;
        for note in &failure.notes {
            made = made.with_note(loc, note.clone());
        }
        let Some(hole) = failure
            .hole
            .and_then(|at| self.found_holes().get(at as usize).cloned())
        else {
            return made;
        };
        made = made.with_note(
            loc,
            format!("the equation section 3.4 could not prove: `{}`", hole.goal),
        );
        let Some(error) = hole.error else {
            return made;
        };
        made = made.with_note(loc, error.message.clone());
        for (name, value) in &error.data {
            // The word that says a cast asked for the hole, and the goal, are
            // what the note above already is. An empty field says nothing at
            // all, and a reader of a type mismatch has enough to read.
            let text = one_line(value);
            if *name == "asked_by" || *name == "goal" || text.is_empty() {
                continue;
            }
            made = made.with_note(loc, format!("{name}: {text}"));
        }
        for note in &error.notes {
            made = made.with_note(loc, note.clone());
        }
        made
    }

    /// LUS2002: the type of the hole, the unknown that stayed open, and every
    /// equation that waits on it.
    fn unsolved(&mut self, meta: MetaId, at: Loc) -> Diagnostic {
        let loc = match self.cx().metas().origin(meta) {
            Some(origin) if !origin.is_checker() => self.loc(origin),
            _ => at,
        };
        let text = self.hole_type(meta);
        let mut diagnostic = Diagnostic::new(
            codes::CANNOT_INFER,
            loc,
            format!("the checker cannot work out `{}`", self.meta_text(meta)),
        )
        .with_data("type", Data::str(text))
        .with_data("unknown", Data::str(self.meta_text(meta)));
        let waiting = self.unifier().waiting_on(meta);
        if waiting.is_empty() {
            return diagnostic;
        }
        let mut equations = Vec::new();
        let mut notes = Vec::new();
        for equation in waiting {
            let names = equation.at.names.clone();
            let was = self.cx_mut().swap_defs(equation.defs.clone());
            let found = self.show(&equation.left, &names);
            let expected = self.show(&equation.right, &names);
            self.cx_mut().swap_defs(was);
            let text = format!("`{found}` = `{expected}`");
            notes.push((self.loc(equation.at.origin), format!("waits on {text}")));
            equations.push(Data::Str(text));
        }
        diagnostic = diagnostic.with_data("waiting", Data::List(equations));
        for (loc, message) in notes {
            diagnostic = diagnostic.with_note(loc, message);
        }
        diagnostic
    }

    /// An unknown as an error names it: `?` and its number counted from the
    /// first metavariable of the definition, as the printer writes one.
    fn meta_text(&self, meta: MetaId) -> String {
        let number = meta
            .index()
            .checked_sub(self.meta_base())
            .unwrap_or(meta.index());
        format!("?{number}")
    }

    /// The type the hole itself has: the result of the metavariable's `Pi`
    /// under the locals it is a function of, and not that `Pi`
    /// (`lang.md` section 10). For `add(a, _)` in a function of six
    /// parameters it is `Nat`, not a function type of six binders.
    fn hole_type(&mut self, meta: MetaId) -> String {
        let Some(ty) = self.cx().metas().ty(meta).cloned() else {
            return "?".to_string();
        };
        let Value::Pi(closure) = ty else {
            // A metavariable made where no local was in scope is its type.
            return self.show(&ty, &[]);
        };
        let count = self.cx().store().telescope_len(closure.telescope);
        let names: Vec<Name> = self
            .cx()
            .store()
            .telescope(closure.telescope)
            .unwrap_or(&[])
            .iter()
            .map(|binder| binder.name)
            .collect();
        let values: Vec<Value> = (0..count).map(|at| Value::var(Lvl(at))).collect();
        let Ok(result) = close_body(self.cx(), &closure, &values, 0) else {
            return "?".to_string();
        };
        self.show(&result, &names)
    }

    /// What a form that takes its type from where it is used answers when the
    /// expected type does not fit.
    ///
    /// The type is a metavariable: it is not known yet, so LUS2002 with the
    /// reason. It is known and is another kind of type: LUS2001, with it and
    /// with what was found, which is a word and no type ("a number", "a
    /// function", "a tuple"). `x: Unit = 3` is a mismatch; "cannot infer"
    /// there would send the writer to add a type that is already written.
    pub fn takes_its_type(
        &mut self,
        loc: Loc,
        reason: &str,
        found: &str,
        expected: &Value,
    ) -> ElabError {
        let forced = match lus_core::eval::force(self.cx(), expected.clone()) {
            Ok(forced) => forced,
            Err(error) => return ElabError::Core(error),
        };
        if matches!(forced, Value::Flex(..)) {
            return ElabError::cannot_infer(loc, reason);
        }
        let names = self.names();
        // What the place asks for, as it stands: forcing is what decided the
        // kind, and showing the unfolded form would name a type the source
        // did not write.
        let expected = self.show(expected, &names);
        ElabError::of(
            Diagnostic::new(
                codes::TYPE_MISMATCH,
                loc,
                format!("expected `{expected}`, found {found}"),
            )
            .with_data("expected", Data::str(expected))
            .with_data("found", Data::str(found)),
        )
    }

    /// A value as an error writes it: as it stood, under the names of the
    /// context it was found in.
    ///
    /// Forcing stops at a glued call (`Unfolding::No`) and quoting keeps every
    /// call as it was written, so a stuck `add(a, b)` prints as `add(a, b)`:
    /// it IS its normal form, and one step of delta would print the `match` of
    /// the callee where the source wrote a call.
    pub fn show(&mut self, value: &Value, names: &[Name]) -> String {
        self.show_under(value, names, &[])
    }

    /// The same for a value that stands under more binders than the context:
    /// a sub-value of a difference found inside a function type or a lambda.
    /// `under` names those binders, outermost first, and they come after the
    /// names of the context.
    pub fn show_under(&mut self, value: &Value, names: &[Name], under: &[Name]) -> String {
        self.show_under_with(value, names, under, PrintOptions::default())
    }

    /// The same, showing as much of the value as `options` ask for.
    pub fn show_under_with(
        &mut self,
        value: &Value,
        names: &[Name],
        under: &[Name],
        options: PrintOptions,
    ) -> String {
        let mut scope: Vec<Name> = names.to_vec();
        scope.extend_from_slice(under);
        let depth = Lvl(u32::try_from(scope.len()).unwrap_or(u32::MAX));
        let forced = match force_at_with(self.cx(), value.clone(), 0, Unfolding::No) {
            Ok(forced) => forced,
            Err(_) => value.clone(),
        };
        let Ok(term) = quote(self.cx_mut(), depth, &forced, QuoteMode::Folded) else {
            return "?".to_string();
        };
        self.print_with(term, &scope, options)
    }

    /// The two sides of an equation, as the two texts an error shows.
    ///
    /// A type is written as the source would write it: a call leaves its
    /// implicit arguments out and a `match` leaves its motive out
    /// (`lang.md` 2.3). Two types that differ only there would read the same,
    /// and an error that shows one text twice tells a reader nothing, so both
    /// are written again with everything the terms hold.
    fn two_sides(
        &mut self,
        left: &Value,
        right: &Value,
        names: &[Name],
        under: &[Name],
    ) -> (String, String) {
        let plain = PrintOptions::default();
        let found = self.show_under_with(left, names, under, plain);
        let expected = self.show_under_with(right, names, under, plain);
        if found != expected {
            return (found, expected);
        }
        let whole = PrintOptions::verbose();
        (
            self.show_under_with(left, names, under, whole),
            self.show_under_with(right, names, under, whole),
        )
    }

    /// A term as an error or a dump writes it, under the names of a context.
    pub fn print(&self, term: TermId, names: &[Name]) -> String {
        self.print_with(term, names, PrintOptions::default())
    }

    /// The same, showing as much as the options ask for.
    ///
    /// An unknown is written with its number counted from the first one of the
    /// definition, unless the caller pinned a base of its own: a hole reported
    /// at the end of a run pins the base of the definition it was found in. So
    /// one and the same error reads the same whatever was elaborated before it.
    pub fn print_with(&self, term: TermId, names: &[Name], options: PrintOptions) -> String {
        self.print_with_marks(term, names, options, &NoMarks)
    }

    /// The same, showing what the passes over the core inferred on the binders
    /// the term carries no mark on. Only a dump asks for that.
    pub fn print_with_marks(
        &self,
        term: TermId,
        names: &[Name],
        options: PrintOptions,
        marks: &dyn InferredMarks,
    ) -> String {
        let mut options = options;
        if options.meta_base.is_none() {
            options.meta_base = Some(self.meta_base());
        }
        let texts = self.name_texts();
        let text = |name: Name| {
            texts
                .get(name.0 as usize)
                .cloned()
                .unwrap_or_else(|| "_".to_string())
        };
        print_open_term_with_marks(
            self.cx().store(),
            self.cx().signature(),
            &text,
            names,
            term,
            options,
            marks,
        )
    }
}

/// What a caller that ran no pass knows about the inferred marks: nothing.
struct NoMarks;

impl InferredMarks for NoMarks {
    fn let_mark(&self, _id: LetId) -> Option<Mark> {
        None
    }

    fn loop_marks(&self, _id: FixId) -> Option<&[Mark]> {
        None
    }
}

/// LUS9002 for a term that is too deep, LUS9003 for anything else the core
/// found wrong in its own data.
pub(crate) fn core_error(error: &CoreError, at: Loc) -> Diagnostic {
    if matches!(error, CoreError::TooDeep) {
        return Diagnostic::new(
            codes::TERM_TOO_DEEP,
            at,
            "this definition is deeper than the checker goes",
        );
    }
    let what = error.to_string();
    Diagnostic::new(
        codes::INTERNAL_ERROR,
        at,
        format!("the compiler found its own data wrong: {what}"),
    )
    .with_data("what", Data::str(what))
}

/// A count and what it counts, with the noun in the number of the count: one
/// argument and two arguments. An error a model reads has to read as English.
pub(crate) fn counted(count: usize, singular: &str) -> String {
    if count == 1 {
        return format!("1 {singular}");
    }
    format!("{count} {singular}s")
}

/// A data value of a hole's error as one line, so that a note can carry it: a
/// list is joined with `, ` and a map is `key = value` pairs joined the same
/// way, as the text form writes them.
fn one_line(value: &Data) -> String {
    match value {
        Data::Str(text) => text.clone(),
        Data::List(items) => items
            .iter()
            .map(one_line)
            .collect::<Vec<String>>()
            .join(", "),
        Data::Map(pairs) => pairs
            .iter()
            .map(|(key, value)| format!("{key} = {}", one_line(value)))
            .collect::<Vec<String>>()
            .join(", "),
    }
}

/// The path of a difference as one line, the outermost step first.
fn steps(path: &[Step]) -> String {
    if path.is_empty() {
        return "the whole type".to_string();
    }
    path.iter()
        .map(Step::to_string)
        .collect::<Vec<String>>()
        .join(", ")
}
