//! What the elaborator fails with, and the way from there to a `Diagnostic`.
//!
//! An [`ElabError`] holds everything the error needs but the text of values: a
//! value is written out only when the diagnostic is made, because writing it
//! quotes into the term store.

use lus_core::conv::Step;
use lus_core::eval::{Unfolding, force_at_with};
use lus_core::print::{Hooks, InferredMarks, PrintOptions, WrittenAs, print_open_pair};
use lus_core::print::{print_open_term_hooked, print_open_term_in};
use lus_core::quote::{QuoteMode, printed_calls, quote};
use lus_core::value::Value;
use lus_diag::codes::{self, Code};
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::Loc;
use lus_term::error::CoreError;
use lus_term::ids::{Lvl, MetaId, Name, Origin, TermId};

use crate::ctx::Ctx;
use crate::items::ItemRef;
use crate::print::ModulePrefixes;
use crate::session::ModuleId;
use crate::unify::Mismatch;
use lus_syntax::intern::Symbol;

/// What every elaboration rule gives back.
pub type Elab<'r, T> = Result<T, ElabError<'r>>;

/// Why a definition failed. Only the first one of a definition is reported
/// (`lang.md` section 8).
pub enum ElabError<'r> {
    /// An error whose text is ready.
    Plain(Box<Diagnostic>),
    /// LUS2001: two types that cannot be made equal.
    Mismatch(Box<Mismatch<'r>>),
    /// LUS2002: a metavariable that nothing solved.
    Unsolved(MetaId),
    /// LUS3001, LUS3002 or LUS3003: a hole the checker could not decide, by
    /// its place among the holes of the run.
    Hole(u32),
    /// LUS2001 for a cast of `lang.md` 3.4 whose equation the checker could
    /// not prove: the mismatch as it was, and the hole that owed the equation.
    CastFailed(Box<CastFailure<'r>>),
    /// LUS9002 or LUS9003: the core gave up.
    Core(CoreError),
    /// The definition mentions something that was not checked, so this one is
    /// not checked either and gives no error (`lang.md` section 8).
    NotChecked(NotCheckedBecause),
    /// A request for a token that a move of the checker answers: a token in
    /// scope taken apart, a content forgotten, or a cut, a mend, a split or
    /// a join of the tokens in scope (`lang.md` 4.6). The statement it
    /// stands in is elaborated again with the move in front of it; where no
    /// statement stands around it, it is the error it carries.
    Move(Box<crate::moves::Move<'r>>),
    /// A call that is no term found inside an expression (`lang.md` 2.7).
    /// The statement it stands in is elaborated again with the call bound
    /// in front of it; where no statement stands around it, it is the error
    /// it carries.
    Bind(Box<Unbound<'r>>),
}

/// A part of a statement that has to be bound in front of it and that no
/// binding holds yet: a call that is no term, or a block, a `match` or a
/// loop inside an expression (`lang.md` 2.7).
pub struct Unbound<'r> {
    /// The call or the construct.
    pub call: lus_syntax::ast::ExprId,
    /// The error where nothing can bind it in front.
    pub otherwise: Diagnostic,
    /// The error the construct gave where it stood, which is the error
    /// where nothing can bind it in front.
    pub failed: Option<Box<ElabError<'r>>>,
    /// Whether the point it stands in binds it: the retry of the statement
    /// then elaborates the statement again with it in front.
    pub owned: bool,
    /// True for an operator a point bound in front that stands where a
    /// number or a type is expected: the point is elaborated again with the
    /// operator where it stands (`lang.md` 2.12).
    pub operator: bool,
}

/// A cast of `lang.md` 3.4 whose equation did not hold: the mismatch the value
/// reports, and where the equation stands among the holes of the run.
pub struct CastFailure<'r> {
    /// The equation between the two types, as `check` made it.
    pub mismatch: Box<Mismatch<'r>>,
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

impl<'r> From<CoreError> for ElabError<'r> {
    fn from(error: CoreError) -> Self {
        ElabError::Core(error)
    }
}

impl<'r> ElabError<'r> {
    /// Whether a reading that is tried and undone on an error passes this
    /// one on: a move the statement asks, a call to bind in front, a body
    /// not checked yet. These say what to do next and are no answer about
    /// the reading itself.
    ///
    /// # Cost
    ///
    /// Constant time.
    pub(crate) fn passes_on(&self) -> bool {
        matches!(
            self,
            ElabError::Move(_) | ElabError::Bind(_) | ElabError::NotChecked(_)
        )
    }

    /// An error with a code, a place and a message, and no data.
    pub fn at(code: Code, loc: Loc, message: impl Into<String>) -> ElabError<'r> {
        ElabError::Plain(Box::new(Diagnostic::new(code, loc, message)))
    }

    /// An error built with its data and its notes.
    pub fn of(diagnostic: Diagnostic) -> ElabError<'r> {
        ElabError::Plain(Box::new(diagnostic))
    }

    /// LUS9003 for a place of the checker that no program reaches, there so
    /// that no input makes the checker panic: reaching it is a fault of the
    /// compiler. `what` says what stands there.
    pub fn never_reached(loc: Loc, what: &str) -> ElabError<'r> {
        ElabError::of(
            Diagnostic::new(
                codes::INTERNAL_ERROR,
                loc,
                format!("the compiler found its own data wrong: {what}"),
            )
            .with_data("what", Data::str(what)),
        )
    }

    /// LUS2002 with the reason a form takes its type from where it is used.
    pub fn cannot_infer(loc: Loc, reason: &str) -> ElabError<'r> {
        ElabError::of(
            Diagnostic::new(codes::CANNOT_INFER, loc, reason.to_string())
                .with_data("reason", Data::str(reason)),
        )
    }
}

impl<'r> Ctx<'_, 'r> {
    /// The diagnostic an error gives, or `None` when it is not one: a
    /// definition that is not checked is listed and not reported.
    ///
    /// `at` is where an error with no place of its own points, which is the
    /// name of the definition.
    pub fn diagnostic(&mut self, error: &ElabError<'r>, at: Loc) -> Option<Diagnostic> {
        let made = self.made(error, at)?;
        // A definition gives the first error in it (`lang.md` section 8).
        // The verdict on a cast of 3.4 comes at the end of the definition, so
        // one that stands before this error has not had its say yet: it has it
        // here, and a cast whose equation the checker refutes wins.
        let Some(sooner) = self.cast_before(made.loc) else {
            return Some(made);
        };
        self.made(&sooner, at).or(Some(made))
    }

    /// The diagnostic of one error, as it stands.
    fn made(&mut self, error: &ElabError<'r>, at: Loc) -> Option<Diagnostic> {
        match error {
            ElabError::Plain(diagnostic) => Some((**diagnostic).clone()),
            ElabError::Mismatch(mismatch) => Some(self.mismatch(mismatch)),
            ElabError::Unsolved(meta) => Some(self.unsolved(*meta, at)),
            ElabError::Hole(hole) => crate::holes::error_of(self, *hole),
            ElabError::CastFailed(failure) => Some(self.cast_failed(failure)),
            ElabError::Core(error) => Some(core_error(error, at)),
            ElabError::NotChecked(_) => None,
            ElabError::Move(made) => Some(made.otherwise.clone()),
            ElabError::Bind(unbound) => match &unbound.failed {
                Some(failed) => self.made(failed, at),
                None => Some(unbound.otherwise.clone()),
            },
        }
    }

    /// LUS2001: what was expected, what was found, and the first place where
    /// they differ.
    fn mismatch(&mut self, mismatch: &Mismatch<'r>) -> Diagnostic {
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
        // A result whose trace is a `did` the body found stands nowhere its
        // events are asked (`lang.md` 4.2).
        let hidden = mismatch.found.as_ref().is_some_and(|place| {
            let under = u32::try_from(place.under.len()).unwrap_or(u32::MAX);
            let depth = Lvl(mismatch.at.depth().0.saturating_add(under));
            let hides =
                |value: &Value<'r>| crate::trace::hides_trace(self, value, depth).unwrap_or(false);
            hides(&place.left) && !hides(&place.right)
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
        if hidden {
            diagnostic = diagnostic.with_note(
                loc,
                "the events this function does are found in its body and are no part of its type: \
                 write the trace in its signature, as `puts` does, `host: Host(.Prepend(.Put(bytes), done))`"
                    .to_string(),
            );
        }
        for note in &mismatch.notes {
            diagnostic = diagnostic.with_note(loc, note.clone());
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
    fn cast_failed(&mut self, failure: &CastFailure<'r>) -> Diagnostic {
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
        // A binder a call left out is named by its name, and the message says
        // what the call writes to give it (`lang.md` 2.3).
        let message = match self.left_out(meta) {
            Some(slot) => format!("cannot infer `{}`; write `{}`", slot.name, slot.write),
            None => format!("the checker cannot work out `{}`", self.meta_text(meta)),
        };
        let mut diagnostic = Diagnostic::new(codes::CANNOT_INFER, loc, message)
            .with_data("type", Data::str(text))
            .with_data("unknown", Data::str(self.meta_text(meta)));
        if let Some(slot) = self.left_out(meta).cloned() {
            diagnostic = diagnostic
                .with_data("binder", Data::str(slot.name))
                .with_data("write", Data::str(slot.write));
        }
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

    /// The type the hole itself has, written in the scope the metavariable
    /// was made in, under the names of its locals (`lang.md` section 8). For
    /// `natural_sum(a, _)` in a function of six parameters it is `Natural`.
    fn hole_type(&mut self, meta: MetaId) -> String {
        let Some(ty) = self.cx().metas().ty(meta).cloned() else {
            return "?".to_string();
        };
        let names = self.cx().metas().scope_names(meta);
        self.show(&ty, &names)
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
        expected: &Value<'r>,
    ) -> ElabError<'r> {
        let forced = match lus_core::eval::force(self.cx(), *expected) {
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
    /// call as it was written, so a stuck `natural_sum(a, b)` prints as `natural_sum(a, b)`:
    /// it IS its normal form, and one step of delta would print the `match` of
    /// the callee where the source wrote a call.
    pub fn show(&mut self, value: &Value<'r>, names: &[Name]) -> String {
        self.show_under(value, names, &[])
    }

    /// The same for a value that stands under more binders than the context:
    /// a sub-value of a difference found inside a function type or a lambda.
    /// `under` names those binders, outermost first, and they come after the
    /// names of the context.
    pub fn show_under(&mut self, value: &Value<'r>, names: &[Name], under: &[Name]) -> String {
        self.show_under_with(value, names, under, Self::message())
    }

    /// The same, showing as much of the value as `options` ask for.
    pub fn show_under_with(
        &mut self,
        value: &Value<'r>,
        names: &[Name],
        under: &[Name],
        options: PrintOptions,
    ) -> String {
        let scope = scope_of(names, under);
        let Some(term) = self.written_term(value, &scope) else {
            return "?".to_string();
        };
        self.print_with(term, &scope, options)
    }

    /// A value as a term, forced as far as a glued call and quoted with every
    /// call kept as it was written, under `scope`. A value the checker named
    /// is written out, since the source never wrote the name.
    fn written_term(&mut self, value: &Value<'r>, scope: &[Name]) -> Option<TermId> {
        let depth = Lvl(u32::try_from(scope.len()).unwrap_or(u32::MAX));
        let forced = match force_at_with(self.cx(), *value, 0, Unfolding::No) {
            Ok(forced) => forced,
            Err(_) => *value,
        };
        self.cx_mut()
            .without_names(|cx| cx.printing(|cx| quote(cx, depth, &forced, QuoteMode::Folded)))
            .ok()
    }

    /// The two sides of an equation, as the two texts an error shows.
    ///
    /// A type is written as the source would write it: a call leaves its
    /// implicit arguments out and a `match` leaves its motive out
    /// (`lang.md` 2.3). When the two would read the same, the first argument
    /// that differs is written by name on both sides, as the core printer
    /// does it.
    fn two_sides(
        &mut self,
        left: &Value<'r>,
        right: &Value<'r>,
        names: &[Name],
        under: &[Name],
    ) -> (String, String) {
        let scope = scope_of(names, under);
        let (Some(left), Some(right)) = (
            self.written_term(left, &scope),
            self.written_term(right, &scope),
        ) else {
            return ("?".to_string(), "?".to_string());
        };
        let options = PrintOptions {
            meta_base: Some(self.meta_base()),
            ..Self::message()
        };
        let texts = self.name_texts();
        let text = |name: Name| {
            texts
                .get(name.0 as usize)
                .cloned()
                .unwrap_or_else(|| "_".to_string())
        };
        let modules = ModulePrefixes::new(self);
        let hooks = Hooks {
            modules: &modules,
            ..Hooks::none()
        };
        print_open_pair(
            self.cx().store(),
            self.cx().signature(),
            &text,
            &scope,
            (left, right),
            options,
            hooks,
        )
    }

    /// A term as an error writes it, under the names of a context.
    pub fn print(&self, term: TermId, names: &[Name]) -> String {
        self.print_with(term, names, Self::message())
    }

    /// What a message shows of a term: the operators as the program writes
    /// them, `a < b` and not `NaturalLess(a, b)` (`lang.md` 2.12), so that a reader
    /// who writes what it shows writes the one spelling.
    pub fn message() -> PrintOptions {
        PrintOptions {
            operators: true,
            ..PrintOptions::default()
        }
    }

    /// The same, showing as much as the options ask for. A definition of
    /// another module is written behind its module (`lang.md` 2.9).
    ///
    /// An unknown is written with its number counted from the first one of the
    /// definition, unless the caller pinned a base of its own: a hole reported
    /// at the end of a run pins the base of the definition it was found in. So
    /// one and the same error reads the same whatever was elaborated before it.
    pub fn print_with(&self, term: TermId, names: &[Name], options: PrintOptions) -> String {
        let modules = ModulePrefixes::new(self);
        let hooks = Hooks {
            modules: &modules,
            ..Hooks::none()
        };
        self.print_hooked(term, names, options, hooks)
    }

    /// A term under the names of a context, as a printer writes it: each
    /// call whose rule waited is written as what the rule gives
    /// (`lus_core::quote::printed_calls`).
    pub fn print_computed(&mut self, term: TermId, names: &[Name]) -> String {
        let depth = Lvl(u32::try_from(names.len()).unwrap_or(u32::MAX));
        let calls = printed_calls(self.cx_mut(), depth, term).unwrap_or_default();
        let modules = ModulePrefixes::new(self);
        let hooks = Hooks {
            modules: &modules,
            written_as: &calls,
            ..Hooks::none()
        };
        self.print_hooked(term, names, PrintOptions::default(), hooks)
    }

    /// The same, showing what the passes over the core inferred on the binders
    /// the term carries no mark on, and writing each term `written_as` names
    /// in the place of another. Only a dump asks for that, and a dump writes
    /// every name bare: it is read one module at a time.
    pub fn print_with_marks(
        &self,
        term: TermId,
        names: &[Name],
        options: PrintOptions,
        marks: &dyn InferredMarks,
        written_as: &dyn WrittenAs,
    ) -> String {
        let hooks = Hooks {
            marks,
            written_as,
            ..Hooks::none()
        };
        self.print_hooked(term, names, options, hooks)
    }

    /// A term under the names of a context, with what `hooks` hands over.
    fn print_hooked(
        &self,
        term: TermId,
        names: &[Name],
        options: PrintOptions,
        hooks: Hooks<'_>,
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
        // A variable alone writes only the entries inside it, which is
        // cheaper than finding a context that is kept.
        if let Some(lus_term::term::Term::Var(_)) = self.cx().store().term(term) {
            return print_open_term_hooked(
                self.cx().store(),
                self.cx().signature(),
                &text,
                names,
                term,
                options,
                hooks,
            );
        }
        let scope = self.print_scope(names, &text);
        print_open_term_in(
            self.cx().store(),
            self.cx().signature(),
            &text,
            &scope,
            term,
            options,
            hooks,
        )
    }
}

/// The names of a context and of the binders a value stands under inside it,
/// outermost first.
fn scope_of(names: &[Name], under: &[Name]) -> Vec<Name> {
    let mut scope: Vec<Name> = names.to_vec();
    scope.extend_from_slice(under);
    scope
}

/// One candidate measure of `lang.md` 2.14 and the hole that ruled it out:
/// what LUS5005 lists for it.
#[derive(Clone, Debug)]
pub struct RuledOut {
    /// The candidate, as a reader would write it in `every_natural_is_accessible(n = ...)`.
    pub measure: String,
    /// The call whose decrease did not hold.
    pub at: Loc,
    /// The same call, as an origin of the run.
    pub origin: Origin,
    /// The decrease that call owes with this candidate.
    pub goal: String,
    /// What LUS3001 shows for that hole: the counterexample, or the one line
    /// of its error when it has none.
    pub counterexample: Option<Data>,
    /// The one line of the error of that hole.
    pub reason: String,
}

/// LUS5005: no parameter goes down structurally and no candidate of the list
/// of `lang.md` 2.14 goes down at every self call. `params` are the state or
/// the parameters the structural check tried; `tried` lists each candidate
/// with the counterexample that ruled it out, in the order they were tried.
/// The list may be empty, and then a note says so.
pub fn cannot_prove_that_it_ends<'r>(
    loc: Loc,
    is_loop: bool,
    params: &[String],
    tried: &[RuledOut],
) -> ElabError<'r> {
    let mut list = Vec::with_capacity(tried.len());
    for one in tried {
        let mut entry = vec![
            ("measure".to_string(), Data::str(one.measure.clone())),
            ("goal".to_string(), Data::str(one.goal.clone())),
        ];
        match &one.counterexample {
            Some(found) => entry.push(("counterexample".to_string(), found.clone())),
            None => entry.push(("reason".to_string(), Data::str(one.reason.clone()))),
        }
        list.push(Data::Map(entry));
    }
    let what = match is_loop {
        true => "state of this loop",
        false => "parameter of this function",
    };
    let measures = match tried.len() {
        0 => "the list of measures gives no candidate".to_string(),
        1 => "the one candidate measure does not go down at every call".to_string(),
        count => format!(
            "none of the {count} candidate measures goes down at every call, nor any order of them"
        ),
    };
    let message = format!("no {what} goes down structurally, and {measures}");
    let mut made = Diagnostic::new(codes::CANNOT_PROVE_THAT_IT_ENDS, loc, message)
        .with_data(
            "structural",
            Data::List(params.iter().map(|name| Data::str(name.clone())).collect()),
        )
        .with_data("tried", Data::List(list));
    if tried.is_empty() {
        made = made.with_note(
            loc,
            "the list is empty: the body has no test `a < b` with a side that leaves, \
             and there is no state or parameter of an unsigned type, `Natural`, `List` or \
             another inductive type",
        );
    }
    for one in tried {
        let why = match &one.counterexample {
            Some(found) => format!("{} breaks it", one_line(found)),
            None => one.reason.clone(),
        };
        made = made.with_note(
            one.at,
            format!(
                "with `{}` this call owes `{}`: {why}",
                one.measure, one.goal
            ),
        );
    }
    made = made.with_note(loc, "write a `fuel`, or `unbounded` on a loop");
    ElabError::of(made)
}

/// LUS9002 for a term that is too deep or that takes more calls than the
/// checker counts (`lang.md` section 8), LUS9003 for anything else the core
/// found wrong in its own data.
pub(crate) fn core_error(error: &CoreError, at: Loc) -> Diagnostic {
    if matches!(error, CoreError::TooDeep) {
        return Diagnostic::new(
            codes::TERM_TOO_DEEP,
            at,
            "this definition is deeper than the checker goes, or evaluates more calls than it counts",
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
