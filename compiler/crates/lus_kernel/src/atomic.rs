//! What stands while an atomic invariant is open (`lang.md` 4.8). An
//! `Opened` of an `.Atomic` or a `.Sequential` invariant is held from the
//! call that gives it to the call that takes it. While one is held the code
//! admits calls of tracked and erased functions, constructors, statements on
//! erased or tracked values, a binding with a pattern that one constructor
//! fits, at most one atomic instruction (4.10), and `resolve`, which runs
//! and compiles to nothing. Anything else that runs is refused where it
//! stands: a second instruction, any other call that runs, a read or a write
//! of a cell among them (2.10), a `match` that more than one constructor
//! fits, a loop, and the frame of a local cell.
//!
//! One walk over the body of a global does it, in the order the program
//! runs. A call gives an `Opened` when its result type is one, or a tuple
//! type with one among its fields, and takes one for each binder of that
//! type that it does not hold at `ghost`; both are read at the instance of the
//! call. A function holds from its first statement each `Opened` among its
//! binders, and one it gives back is held to its end, so code that never
//! closes is checked as far as it goes. An `Opened` whose kind is not a
//! constructor, the kind of a parameter `kind: Kind`, follows the rule; one
//! of any other constructor of `Kind`, `.Local(thread)`, does not.
//!
//! The walk counts the `Opened`s held and the instructions that ran since
//! one was first held. A call that takes one and gives one in its place
//! keeps the count, and so does an invariant opened inside another: the
//! outer one is open across what the inner one admits. A call that runs and
//! takes or gives an `Opened` stands under it: its body ran while the
//! invariant was open.
//!
//! Under the `Opened` of a `.Sequential(cells)` invariant the one instruction
//! is over a sequential cell, and its address is one of `cells`: an element
//! of that list that is equal to it by reduction (`lang.md` 4.8). The walk
//! keeps the `cells` of each such `Opened` held, from the call that gives it
//! to the call that takes it.
//!
//! An erased position is not walked, and neither is the body of a tracked
//! function: nothing in them runs (`lang.md` 1.2, 2.5). The uses of every
//! binder are checked before this walk, so a `match` that more than one
//! constructor fits is on a value in the program: rule 5 of 1.3 gives a
//! value that is erased or held `tracked` at most one.

use lus_term::check::{CheckCode, CheckError, Datum, Kind};
use lus_term::ids::{Class, CtorId, FixId, GlobalId, MatchId, Origin, TelescopeId, TermId};
use lus_term::library::Known;
use lus_term::store::Terms;
use lus_term::term::{FixKind, Form, MatchData, Range, Term};

use crate::class::{self, open_binders};
use crate::conv::conv;
use crate::eval::{binder_type, binders, enter, eval, leave, open, whnf};
use crate::marks::times;
use crate::matching::{self, BranchField};
use crate::typing::{self, Closedness, Context, Local};
use crate::value::{Closure, Elim, Env, Telescope, Value, ValueKind};
use crate::{Kernel, Refusal, Why, action};

/// Checks what stands in the global `id` while an `Opened` of an `.Atomic`
/// or a `.Sequential` invariant is held (`Why::Atomic`).
///
/// # Cost
///
/// One walk over the body of the global, in the order the program runs: each
/// node once, the branches of a `match` each once from the same state. But it
/// is more than the size of the body:
///
/// - Each call and each constructor evaluates its argument terms after walking
///   them, so a term nested `n` calls deep is evaluated once by each of the `n`
///   calls around it, at the cost of [`crate::eval::eval`].
/// - Each `match` asks [`crate::typing::checked_type`] for the type of its
///   scrutinee again.
/// - Each node is looked up in the list of the tracked functions of the global
///   with a linear scan, and the list itself is found by a scan of every
///   tracked function of the whole program, once per global.
/// - Each call that takes a sequential `Opened` compares its cells with each
///   cell held, with [`crate::conv::conv`].
///
/// The cache is cleared twice, so nothing it holds is shared with the global
/// before or after.
///
/// # Invariants
///
/// Sets `kernel.global` to `id`. Leaves the cache empty, on a refusal as well.
/// With no `Opened` in the program it reads nothing, and refuses nothing.
///
/// # Mirrors
///
/// `lus_core::check::atomic::check`, what stands while an atomic invariant is
/// open (`lang.md` 4.8). The core follows what the usage walk wrote down and
/// gives every statement that breaks the rule; this one reads the types again
/// and stops at the first.
///
/// # Called by
///
/// [`crate::check_rest`].
pub fn check_atomic<S: Terms>(kernel: &mut Kernel<'_, S>, id: GlobalId) -> Result<(), Refusal> {
    kernel.global = id;
    kernel.cache.clear();
    let checked = Walk::new(kernel).global(id);
    kernel.cache.clear();
    checked
}

/// What LUS4024 says of a second instruction.
const SECOND_INSTRUCTION: &str = "a second atomic instruction";

/// What LUS4029 says of an instruction that takes an order, or of a fence.
const NOT_SEQUENTIAL: &str = "an instruction that is not over a sequential cell";

/// What LUS4029 says of an instruction over a sequential cell that the kind
/// of the invariant does not list.
const NOT_LISTED: &str =
    "an instruction over a sequential cell that is not one of the cells of the invariant";

/// The rule of a `.Sequential(cells)` invariant, as every LUS4029 notes it
/// (`lang.md` 4.8).
const SEQUENTIAL_RULE: &str = "while the `Opened` of a `.Sequential(cells)` invariant is held, the \
     one instruction is `sequential_load`, `sequential_store`, `sequential_compare_exchange` or \
     `sequential_read_modify_write` at an address that `cells` lists";

/// What LUS4024 says of a call that is no instruction of `lang.md` 4.10.
const CALL_THAT_RUNS: &str = "a call that runs";

/// What LUS4024 says of a call that runs and takes or gives an `Opened`.
const CALL_THAT_PASSES: &str = "a call that runs and takes or gives the `Opened`";

/// What LUS4024 says of a function that runs with an `Opened` among its
/// binders.
const FUNCTION_THAT_TAKES: &str = "a function that runs and takes the `Opened`";

/// What LUS4024 says of a function that runs with an `Opened` in its result.
const FUNCTION_THAT_GIVES: &str = "a function that runs and gives the `Opened`";

/// Where a function type passes an `Opened` on.
enum Passes {
    /// A binder takes one: where its type is written.
    Takes(Origin),
    /// The result gives one.
    Gives,
}

/// What LUS4024 says of a `match` that branches.
const MATCH_IN_PROGRAM: &str = "a `match` on a value in the program";

/// What LUS4024 says of a loop.
const LOOP: &str = "a loop";

/// What LUS4024 says of the frame of a local cell, where it starts and where
/// it ends.
const FRAME: &str = "the frame of a local cell";

/// The rule, as every LUS4024 notes it (`lang.md` 4.8).
const RULE: &str = "while the `Opened` of an `.Atomic` or a `.Sequential` invariant is held, the \
     code admits calls of tracked and erased functions, constructors, `prophecy.resolve`, \
     statements on erased or tracked values, a binding with a pattern that one constructor fits, \
     and at most one atomic instruction; only a tracked function takes or gives such an `Opened`";

/// What LUS4024 calls the call that gave the `Opened`.
const OPENED_HERE: &str = "the invariant that is still open is opened here";

/// What LUS4024 calls the binder that brought the `Opened` into a function.
const TAKEN_HERE: &str = "the invariant that is still open comes in here";

/// Where the walk stands on one path of the program.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct State {
    /// How many `Opened`s that follow the rule are held.
    held: u32,
    /// How many instructions ran since the first of them was held.
    ran: u32,
    /// Which list of the walk holds the `cells` of each `.Sequential(cells)`
    /// one among them. The list `ghost` is empty.
    cells: u32,
    /// True after a `match` that no constructor fits: the path never gets
    /// here (`lang.md` 2.6), so nothing on it runs.
    dead: bool,
    /// Where the `Opened` still held was given, and whether that is a binder
    /// of the function, for what a refusal names; the checker's place when
    /// none is known.
    opened_at: (Origin, bool),
}

impl State {
    /// The state a function starts in, holding `held` of its binders.
    fn holding(held: u32) -> State {
        State {
            held,
            ran: 0,
            cells: 0,
            dead: false,
            opened_at: (Origin::CHECKER, true),
        }
    }

    /// The state after one of several paths: the most that any path that
    /// gets there holds and ran.
    fn join(paths: &[State]) -> State {
        let mut joined = State {
            held: 0,
            ran: 0,
            cells: 0,
            dead: true,
            opened_at: (Origin::CHECKER, true),
        };
        for path in paths.iter().filter(|path| !path.dead) {
            joined.held = joined.held.max(path.held);
            joined.ran = joined.ran.max(path.ran);
            joined.dead = false;
            if joined.opened_at.0.is_checker() {
                joined.opened_at = path.opened_at;
            }
        }
        joined
    }

    /// True when what stands here stands under an open invariant.
    fn open(self) -> bool {
        self.held > 0 && !self.dead
    }
}

/// What the binders of a telescope open: the context under them, how many
/// `Opened`s that follow the rule they hold with the place of the first,
/// and the `cells` of the sequential ones.
type Opened = (Context, (u32, Origin), Vec<Value>);

/// The class a value built at the scale `scale` is held at (`lang.md` 2.4).
fn built_at(scale: Class) -> Class {
    match scale {
        Class::Tracked => Class::Tracked,
        Class::Zero => Class::Zero,
        Class::One | Class::Many => Class::One,
    }
}

struct Walk<'k, 'a, S: Terms> {
    kernel: &'k mut Kernel<'a, S>,
    /// The tracked functions typing met in the global being checked. Nothing
    /// in one runs, so the walk passes over each where it stands.
    tracked: Vec<TermId>,
    /// The lists of `cells` a state names. The first is empty.
    lists: Vec<Vec<Value>>,
}

impl<'k, 'a, S: Terms> Walk<'k, 'a, S> {
    fn new(kernel: &'k mut Kernel<'a, S>) -> Self {
        Walk {
            kernel,
            tracked: Vec::new(),
            lists: vec![Vec::new()],
        }
    }

    fn origin(&self, term: TermId) -> Origin {
        self.kernel.store.origin(term).unwrap_or(Origin::CHECKER)
    }

    fn refuse(&self, at: Origin, why: Why) -> Refusal {
        self.kernel.refuse(at, why)
    }

    /// Refuses what runs at `at` when an invariant is open there: the
    /// `statement`, as LUS4024 names it.
    fn runs(&self, state: State, at: Origin, statement: &'static str) -> Result<(), Refusal> {
        if state.open() {
            return Err(self.broken(state, at, Why::Atomic, statement));
        }
        Ok(())
    }

    /// LUS4024 or LUS4029 at `at`: what ran, where the `Opened` still held
    /// was given, and the rule (`lang.md` 4.8, section 8).
    fn broken(&self, state: State, at: Origin, why: Why, statement: &'static str) -> Refusal {
        let (code, rule) = match why {
            Why::Sequential => (CheckCode::NotOfSequentialInvariant, SEQUENTIAL_RULE),
            _ => (CheckCode::MoreThanOneInstruction, RULE),
        };
        let mut error = CheckError::new(at, code).with("statement", Datum::Text(statement));
        let (opened, binder) = state.opened_at;
        if !opened.is_checker() {
            let what = match binder {
                true => TAKEN_HERE,
                false => OPENED_HERE,
            };
            error = error.at(opened, what);
        }
        self.kernel.refuse_with(at, why, error.note(rule))
    }

    // ---- a global ---------------------------------------------------------

    /// The body of a definition that runs. An erased definition and a
    /// tracked function run nothing, and a declaration has no body.
    fn global(&mut self, id: GlobalId) -> Result<(), Refusal> {
        // With no `Opened` in the program no invariant is ever open.
        if self
            .kernel
            .signature
            .builtins()
            .global(Known::InvariantOpened)
            .is_none()
        {
            return Ok(());
        }
        let Some(decl) = self.kernel.signature.global(id).copied() else {
            return Err(self.refuse(Origin::CHECKER, Why::Malformed));
        };
        let ty = eval(self.kernel, &Env::new(), decl.ty)?;
        if action::kind_of(self.kernel, id, &ty)? != Kind::Runs {
            return Ok(());
        }
        // A function that runs neither takes nor gives an `Opened` that
        // follows the rule: only a tracked function passes one on. Its
        // declaration says so, with a body or none (`lang.md` 4.8).
        let declared = self.kernel.store.origin(decl.ty).unwrap_or(Origin::CHECKER);
        match self.passes_opened(&ty, declared)? {
            Some(Passes::Takes(at)) => {
                let error = CheckError::new(at, CheckCode::MoreThanOneInstruction)
                    .with("statement", Datum::Text(FUNCTION_THAT_TAKES))
                    .at(at, TAKEN_HERE)
                    .note(RULE);
                return Err(self.kernel.refuse_with(at, Why::Atomic, error));
            }
            Some(Passes::Gives) => {
                let error = CheckError::new(declared, CheckCode::MoreThanOneInstruction)
                    .with("statement", Datum::Text(FUNCTION_THAT_GIVES))
                    .note(RULE);
                return Err(self.kernel.refuse_with(declared, Why::Atomic, error));
            }
            None => {}
        }
        let Some(body) = decl.body() else {
            return Ok(());
        };
        self.tracked = self
            .kernel
            .tracked_functions
            .iter()
            .filter(|(global, _, _)| *global == id)
            .map(|(_, term, _)| *term)
            .collect();
        let mut state = State::holding(0);
        self.walk(&Context::new(), body, Class::Many, &mut state)
    }

    // ---- what a type holds --------------------------------------------------

    /// Whether the function type `ty` takes an `Opened` that follows the
    /// rule among its binders not held at `ghost`, the first such binder, or
    /// gives one.
    fn passes_opened(&mut self, ty: &Value, at: Origin) -> Result<Option<Passes>, Refusal> {
        let ty = whnf(self.kernel, ty)?;
        let ValueKind::Pi(telescope, closure, _) = ty.kind() else {
            return Ok(None);
        };
        let list = binders(self.kernel, telescope, at)?;
        let (inner, vars) = open_binders(self.kernel, &Context::new(), telescope)?;
        for (number, binder) in list.iter().enumerate() {
            let earlier = vars.get(..number).unwrap_or(&[]);
            let taken = binder_type(self.kernel, telescope, binder, earlier)?;
            let class = class::counting(self.kernel, &inner, binder.written, &taken)?;
            if class != Class::Zero && self.follows(&taken)? {
                let written = self.kernel.store.origin(binder.ty).unwrap_or(at);
                return Ok(Some(Passes::Takes(written)));
            }
        }
        let result = crate::eval::open(self.kernel, closure, &vars, at)?;
        Ok((self.gives(&inner, &result, at)? > 0).then_some(Passes::Gives))
    }

    /// True when `ty` is an `Opened` that follows the rule: `Opened(name,
    /// kind, thread, bound)` whose kind is `.Atomic`, `.Sequential`, or no
    /// constructor at all (`lang.md` 4.8).
    fn follows(&mut self, ty: &Value) -> Result<bool, Refusal> {
        let builtins = lus_term::signature::Signature::builtins(self.kernel.signature);
        let ty = whnf(self.kernel, ty)?;
        let ValueKind::Global(id, spine, ..) = ty.kind() else {
            return Ok(false);
        };
        if Some(*id) != builtins.global(Known::InvariantOpened) {
            return Ok(false);
        }
        let kind = match spine.as_slice() {
            [Elim::App(args)] => args.get(1).cloned(),
            _ => None,
        };
        let Some(kind) = kind else {
            return Ok(true);
        };
        let kind = whnf(self.kernel, &kind)?;
        Ok(match kind.kind() {
            ValueKind::Ctor(ctor, ..) => {
                Some(*ctor) == builtins.ctor(Known::InvariantKindAtomic)
                    || Some(*ctor) == builtins.ctor(Known::InvariantKindSequential)
            }
            _ => true,
        })
    }

    /// The `cells` of `ty` when it is an `Opened` whose kind is written
    /// `.Sequential(cells)` (`lang.md` 4.8).
    fn cells_of(&mut self, ty: &Value) -> Result<Option<Value>, Refusal> {
        let builtins = lus_term::signature::Signature::builtins(self.kernel.signature);
        let ty = whnf(self.kernel, ty)?;
        let ValueKind::Global(id, spine, ..) = ty.kind() else {
            return Ok(None);
        };
        if Some(*id) != builtins.global(Known::InvariantOpened) {
            return Ok(None);
        }
        let kind = match spine.as_slice() {
            [Elim::App(args)] => args.get(1).cloned(),
            _ => None,
        };
        let Some(kind) = kind else {
            return Ok(None);
        };
        let kind = whnf(self.kernel, &kind)?;
        Ok(match kind.kind() {
            ValueKind::Ctor(ctor, fields, ..)
                if Some(*ctor) == builtins.ctor(Known::InvariantKindSequential) =>
            {
                fields.last().cloned()
            }
            _ => None,
        })
    }

    /// The list a state names.
    fn list(&self, state: State) -> Vec<Value> {
        self.lists
            .get(state.cells as usize)
            .cloned()
            .unwrap_or_default()
    }

    /// Names a list in a state. With no `Opened` held the list is empty.
    fn keep(&mut self, state: &mut State, list: Vec<Value>) {
        if list.is_empty() || state.held == 0 {
            state.cells = 0;
            return;
        }
        state.cells = u32::try_from(self.lists.len()).unwrap_or(u32::MAX);
        self.lists.push(list);
    }

    /// True when the address `at` is an element of the list `cells`, which
    /// is its constructors applied: the last two fields of one with fields
    /// are an element and the rest of the list.
    fn lists_cell(&mut self, cx: &Context, cells: &Value, at: &Value) -> Result<bool, Refusal> {
        let mut cells = whnf(self.kernel, cells)?;
        loop {
            let (item, rest) = match cells.kind() {
                ValueKind::Ctor(_, fields, ..) => match fields.as_slice() {
                    [.., item, rest] => (item.clone(), rest.clone()),
                    _ => return Ok(false),
                },
                _ => return Ok(false),
            };
            if conv(self.kernel, cx.depth(), &item, at)? {
                return Ok(true);
            }
            cells = whnf(self.kernel, &rest)?;
        }
    }

    /// The `cells` of each `.Sequential(cells)` `Opened` that a value of the
    /// type `ty` gives, read as [`Walk::gives`] counts them.
    fn gives_cells(
        &mut self,
        cx: &Context,
        ty: &Value,
        at: Origin,
        found: &mut Vec<Value>,
    ) -> Result<(), Refusal> {
        if self.follows(ty)? {
            found.extend(self.cells_of(ty)?);
            return Ok(());
        }
        let ty = whnf(self.kernel, ty)?;
        let ValueKind::TupleTy(telescope, _) = ty.kind() else {
            return Ok(());
        };
        let list = binders(self.kernel, telescope, at)?;
        let (inner, vars) = open_binders(self.kernel, cx, telescope)?;
        for (number, binder) in list.iter().enumerate() {
            let earlier = vars.get(..number).unwrap_or(&[]);
            let field = binder_type(self.kernel, telescope, binder, earlier)?;
            if class::counting(self.kernel, &inner, binder.written, &field)? == Class::Zero {
                continue;
            }
            enter(self.kernel, at)?;
            let walked = self.gives_cells(&inner, &field, at, found);
            leave(self.kernel);
            walked?;
        }
        Ok(())
    }

    /// How many `Opened`s that follow the rule a value of the type `ty`
    /// gives: `ty` itself, or the fields of a tuple type that are not held
    /// at `ghost`.
    fn gives(&mut self, cx: &Context, ty: &Value, at: Origin) -> Result<u32, Refusal> {
        enter(self.kernel, at)?;
        let found = self.gives_in(cx, ty, at);
        leave(self.kernel);
        found
    }

    fn gives_in(&mut self, cx: &Context, ty: &Value, at: Origin) -> Result<u32, Refusal> {
        if self.follows(ty)? {
            return Ok(1);
        }
        let ty = whnf(self.kernel, ty)?;
        let ValueKind::TupleTy(telescope, _) = ty.kind() else {
            return Ok(0);
        };
        let list = binders(self.kernel, telescope, at)?;
        let (inner, vars) = open_binders(self.kernel, cx, telescope)?;
        let mut found: u32 = 0;
        for (number, binder) in list.iter().enumerate() {
            let earlier = vars.get(..number).unwrap_or(&[]);
            let field = binder_type(self.kernel, telescope, binder, earlier)?;
            if class::counting(self.kernel, &inner, binder.written, &field)? == Class::Zero {
                continue;
            }
            found = found.saturating_add(self.gives(&inner, &field, at)?);
        }
        Ok(found)
    }

    // ---- terms ------------------------------------------------------------

    /// Walks `term` at the scale `scale`, from `state` to the state after
    /// it. An erased position is not walked.
    fn walk(
        &mut self,
        cx: &Context,
        term: TermId,
        scale: Class,
        state: &mut State,
    ) -> Result<(), Refusal> {
        if scale == Class::Zero {
            return Ok(());
        }
        let at = self.origin(term);
        enter(self.kernel, at)?;
        let walked = self.walk_term(cx, term, scale, state, at);
        leave(self.kernel);
        walked
    }

    fn walk_term(
        &mut self,
        cx: &Context,
        term: TermId,
        scale: Class,
        state: &mut State,
        at: Origin,
    ) -> Result<(), Refusal> {
        let store = self.kernel.store;
        let Some(node) = store.term(term) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        if self.tracked.contains(&term) {
            return Ok(());
        }
        match node {
            Term::Form(id) => {
                let Some(form) = store.form(id) else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                for part in store.form_code_parts(form) {
                    self.walk(cx, part, scale, state)?;
                }
                // The cell of a local is made in the frame and ended there
                // (`lang.md` 2.10).
                if matches!(form, Form::Cell(_) | Form::End(..)) {
                    self.runs(*state, at, FRAME)?;
                }
                Ok(())
            }
            Term::List(_, items) => {
                for &item in store.terms(items) {
                    self.walk(cx, item, scale, state)?;
                }
                Ok(())
            }
            Term::Repeat(_, item, _) => self.walk(cx, item, scale, state),
            // The term of a `constant` never runs; its value form does
            // (`lang.md` 2.15).
            Term::Const(_, form) => self.walk(cx, form, scale, state),
            // A `cast` runs its value, and nothing else (`lang.md` 1.5).
            Term::Cast(range) => match crate::eval::cast_parts(self.kernel.store, range) {
                Some(parts) => self.walk(cx, parts.value, scale, state),
                None => Err(self.refuse(at, Why::Malformed)),
            },
            // A proof runs nothing.
            Term::Ap(_) => Ok(()),
            Term::Proj(base, _, _) => self.walk(cx, base, scale, state),
            Term::Meta(_) | Term::MetaIn(..) => Err(self.refuse(at, Why::Meta)),
            // A name, a literal, a type and a proof run nothing.
            Term::Var(_)
            | Term::Global(..)
            | Term::TypeCon(..)
            | Term::Ctor(..)
            | Term::Sort(..)
            | Term::Pi(..)
            | Term::TupleTy(..)
            | Term::Nat(_)
            | Term::Integer(..)
            | Term::Str(_)
            | Term::Decided(_)
            | Term::Array(..) => Ok(()),
            // A function written here runs where it is called. Its body is
            // a function of its own.
            Term::Lam(telescope, body) => self.function(cx, telescope, None, body, at),
            Term::App(fun, args) => self.call(cx, fun, args, scale, state, at),
            Term::Let(id) => {
                let Some(data) = store.let_data(id) else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                let ty = eval(self.kernel, cx.env(), data.ty)?;
                // A binding of an erased value does not run, unless its
                // value is a call that stands in code whatever it gives
                // (`lang.md` 2.7, rule 6 of 1.3).
                let tracked = scale == Class::Tracked;
                let in_code = self
                    .kernel
                    .code_bindings
                    .contains(&(self.kernel.global, id));
                let runs = typing::binding_scale_in(
                    self.kernel,
                    cx,
                    tracked,
                    Some(in_code),
                    data.written,
                    &ty,
                    data.value,
                )?;
                self.walk(cx, data.value, times(scale, runs), state)?;
                let value = match action::bound_new_value(self.kernel, cx.env(), data.value, at)? {
                    Some(value) => value,
                    None => eval(self.kernel, cx.env(), data.value)?,
                };
                let inner = cx.push(Local {
                    ty,
                    definition: Some(value),
                });
                self.walk(&inner, data.body, scale, state)
            }
            Term::Tuple(ty, fields) => {
                let tuple_ty = crate::eval::whnf_term(self.kernel, cx.env(), ty)?;
                let ValueKind::TupleTy(telescope, _) = tuple_ty.kind() else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                let fields = store.terms(fields);
                let list = binders(self.kernel, telescope, at)?;
                if list.len() != fields.len() {
                    return Err(self.refuse(at, Why::Arity));
                }
                let whole = built_at(scale);
                let mut values = Vec::with_capacity(fields.len());
                for (binder, &field) in list.iter().zip(fields) {
                    let field_ty = binder_type(self.kernel, telescope, binder, &values)?;
                    let class =
                        class::field_held(self.kernel, cx, whole, binder.written, &field_ty)?;
                    self.walk(cx, field, times(scale, class), state)?;
                    values.push(eval(self.kernel, cx.env(), field)?);
                }
                Ok(())
            }
            Term::Match(id) => self.matched(cx, id, scale, state, at),
            Term::Fix(id) => {
                let Some(data) = store.fix_data(id) else {
                    return Err(self.refuse(at, Why::Malformed));
                };
                match data.kind {
                    FixKind::Function => self.function(cx, data.telescope, Some(id), data.body, at),
                    // A loop with no state runs where it is written
                    // (`lang.md` 2.14).
                    FixKind::Loop if store.telescope_len(data.telescope) == 0 => {
                        self.looped(cx, id, &[], scale, state, at)
                    }
                    FixKind::Loop => Err(self.refuse(at, Why::Malformed)),
                }
            }
        }
    }

    // ---- functions ----------------------------------------------------------

    /// The body of a function, or of a local function that may call itself:
    /// a walk of its own, which starts holding each `Opened` among its
    /// binders that is not held at `ghost`.
    fn function(
        &mut self,
        cx: &Context,
        telescope: TelescopeId,
        fix: Option<FixId>,
        body: TermId,
        at: Origin,
    ) -> Result<(), Refusal> {
        let (mut inner, held, cells) = self.open_state(cx, telescope, at)?;
        if let Some(id) = fix {
            let ty = typing::self_type(self.kernel, cx, id, at)?;
            inner = inner.push(Local {
                ty,
                definition: None,
            });
        }
        let mut state = State::holding(held.0);
        state.opened_at = (held.1, true);
        self.keep(&mut state, cells);
        self.walk(&inner, body, Class::One, &mut state)
    }

    /// Goes under the binders of a telescope written in `cx`, and counts
    /// the `Opened`s that follow the rule among the ones not held at `ghost`.
    fn open_state(
        &mut self,
        cx: &Context,
        telescope: TelescopeId,
        at: Origin,
    ) -> Result<Opened, Refusal> {
        let Some(list) = self.kernel.store.telescope(telescope) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        let mut inner = cx.clone();
        let mut held: u32 = 0;
        let mut first = Origin::CHECKER;
        let mut cells = Vec::new();
        for binder in list {
            let ty = eval(self.kernel, inner.env(), binder.ty)?;
            let class = class::counting(self.kernel, &inner, binder.written, &ty)?;
            if class != Class::Zero && self.follows(&ty)? {
                if held == 0 {
                    first = self.origin(binder.ty);
                }
                held = held.saturating_add(1);
                cells.extend(self.cells_of(&ty)?);
            }
            inner = inner.push(Local {
                ty,
                definition: None,
            });
        }
        Ok((inner, (held, first), cells))
    }

    /// A loop, run where it is written (`lang.md` 2.14). Its first values
    /// run before it, and it is refused while an invariant is open, one its
    /// first values open or its result leaves open included. Its body is
    /// walked as a function is.
    fn looped(
        &mut self,
        cx: &Context,
        id: FixId,
        firsts: &[TermId],
        scale: Class,
        state: &mut State,
        at: Origin,
    ) -> Result<(), Refusal> {
        let Some(data) = self.kernel.store.fix_data(id) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        let telescope = Telescope::of_term(cx.env().clone(), data.telescope);
        let list = binders(self.kernel, &telescope, at)?;
        if list.len() != firsts.len() {
            return Err(self.refuse(at, Why::Arity));
        }
        let mut values = Vec::with_capacity(firsts.len());
        for (binder, &first) in list.iter().zip(firsts) {
            let ty = binder_type(self.kernel, &telescope, binder, &values)?;
            let class = class::counting(self.kernel, cx, binder.written, &ty)?;
            self.walk(cx, first, times(scale, class), state)?;
            values.push(eval(self.kernel, cx.env(), first)?);
        }
        self.runs(*state, at, LOOP)?;
        let result = eval(self.kernel, &cx.env().extend(&values), data.result)?;
        let given = self.gives(cx, &result, at)?;
        if state.held == 0 && given > 0 {
            state.opened_at = (at, false);
        }
        state.held = state.held.saturating_add(given);
        self.runs(*state, at, LOOP)?;
        let (mut inner, held, cells) = self.open_state(cx, data.telescope, at)?;
        let ty = typing::self_type(self.kernel, cx, id, at)?;
        inner = inner.push(Local {
            ty,
            definition: None,
        });
        let mut body = State::holding(held.0);
        body.opened_at = (held.1, true);
        self.keep(&mut body, cells);
        self.walk(&inner, data.body, Class::One, &mut body)
    }

    // ---- calls --------------------------------------------------------------

    /// A call: the head, then each argument in order, then the call itself.
    /// It takes the `Opened`s it is given and gives the ones of its result.
    /// A call of a tracked or an erased function, a constructor and a type
    /// run nothing. A call that runs is an instruction, `resolve`, or
    /// something else, which no open invariant admits.
    fn call(
        &mut self,
        cx: &Context,
        fun: TermId,
        args: Range<TermId>,
        scale: Class,
        state: &mut State,
        at: Origin,
    ) -> Result<(), Refusal> {
        let store = self.kernel.store;
        let args = store.terms(args).to_vec();
        match store.term(fun) {
            Some(Term::Fix(id))
                if store.fix_data(id).map(|data| data.kind) == Some(FixKind::Loop) =>
            {
                let fix_at = self.origin(fun);
                return self.looped(cx, id, &args, scale, state, fix_at);
            }
            Some(Term::TypeCon(..) | Term::Decided(_)) => return Ok(()),
            Some(Term::Ctor(..)) => return self.built(cx, fun, &args, scale, state, at),
            Some(Term::Global(..)) => {}
            _ => self.walk(cx, fun, scale, state)?,
        }
        let (telescope, closure, kind) = self.head(cx, fun, at)?;
        let list = binders(self.kernel, &telescope, at)?;
        if list.len() != args.len() {
            return Err(self.refuse(at, Why::Arity));
        }
        let mut values = Vec::with_capacity(args.len());
        let mut taken: u32 = 0;
        let mut closed = Vec::new();
        for (binder, &arg) in list.iter().zip(&args) {
            let ty = binder_type(self.kernel, &telescope, binder, &values)?;
            let declared = class::counting(self.kernel, cx, binder.written, &ty)?;
            // A function that runs holds each binder at the class it is
            // declared of, a tracked one as the fields of a value held
            // `tracked` are, and an erased one at `ghost` (`lang.md` 1.2).
            let class = match kind {
                Kind::Runs => declared,
                Kind::Tracked => class::held(Class::Tracked, declared),
                Kind::Erased => Class::Zero,
            };
            let class = times(scale, class);
            self.walk(cx, arg, class, state)?;
            if class != Class::Zero && self.follows(&ty)? {
                taken = taken.saturating_add(1);
                closed.extend(self.cells_of(&ty)?);
            }
            values.push(eval(self.kernel, cx.env(), arg)?);
        }
        let mut opened = Vec::new();
        let given = match kind {
            Kind::Erased => 0,
            Kind::Runs | Kind::Tracked => {
                let result = open(self.kernel, &closure, &values, at)?;
                self.gives_cells(cx, &result, at, &mut opened)?;
                self.gives(cx, &result, at)?
            }
        };
        // The `cells` of the sequential invariants that are open before the
        // call, and after it: one is held from the call that gives its
        // `Opened` to the call that takes it.
        let around = self.list(*state);
        let mut after = around.clone();
        for cells in &closed {
            let mut found = None;
            for (position, held) in after.iter().enumerate().rev() {
                if conv(self.kernel, cx.depth(), held, cells)? {
                    found = Some(position);
                    break;
                }
            }
            if let Some(position) = found {
                after.remove(position);
            }
        }
        after.extend(opened);
        // The call stands under an invariant that is open before it, and
        // under one it leaves open.
        let before = *state;
        if state.held.saturating_sub(taken) == 0 && given > 0 {
            state.opened_at = (at, false);
        }
        state.held = state.held.saturating_sub(taken).saturating_add(given);
        self.keep(state, after);
        if kind == Kind::Runs && (before.open() || state.open()) {
            let builtins = self.kernel.signature.builtins();
            let callee = match store.term(fun) {
                Some(Term::Global(id, ..)) => Some(id),
                _ => None,
            };
            let sequential = callee.is_some()
                && builtins
                    .globals(Known::SEQUENTIAL_INSTRUCTIONS)
                    .contains(&callee);
            let instruction = sequential
                || (callee.is_some() && builtins.globals(Known::INSTRUCTIONS).contains(&callee));
            let resolve = callee.is_some() && builtins.global(Known::ProphecyResolve) == callee;
            if instruction {
                state.ran = state.ran.saturating_add(1);
                if state.ran > 1 {
                    let open = if before.open() { before } else { *state };
                    return Err(self.broken(open, at, Why::Atomic, SECOND_INSTRUCTION));
                }
                // Each sequential invariant open around the instruction
                // lists the address of its cell, its first argument.
                for cells in &around {
                    let listed = match values.first().filter(|_| sequential) {
                        Some(cell) => self.lists_cell(cx, cells, cell)?,
                        None => false,
                    };
                    if !listed {
                        let open = if before.open() { before } else { *state };
                        let statement = match sequential {
                            true => NOT_LISTED,
                            false => NOT_SEQUENTIAL,
                        };
                        return Err(self.broken(open, at, Why::Sequential, statement));
                    }
                }
            } else if !resolve {
                let open = if before.open() { before } else { *state };
                let statement = match taken > 0 || given > 0 {
                    true => CALL_THAT_PASSES,
                    false => CALL_THAT_RUNS,
                };
                return Err(self.broken(open, at, Why::Atomic, statement));
            }
        }
        if state.held == 0 {
            state.ran = 0;
        }
        Ok(())
    }

    /// The binders a head takes its arguments with, its result under them,
    /// and its kind (`lang.md` 1.2): of a definition as its type and the
    /// tables say, of a function written where it is called as one that
    /// runs, and of any other head as its function type says. A function
    /// type that leaves its kind open is taken to run.
    fn head(
        &mut self,
        cx: &Context,
        fun: TermId,
        at: Origin,
    ) -> Result<(Telescope, Closure, Kind), Refusal> {
        let store = self.kernel.store;
        let ty = match store.term(fun) {
            Some(Term::Var(ix)) => match cx.at_index(ix) {
                Some(local) => local.ty.clone(),
                None => return Err(self.refuse(at, Why::Malformed)),
            },
            Some(Term::Global(id, ..)) => match self.kernel.signature.global(id) {
                Some(decl) => eval(self.kernel, &Env::new(), decl.ty)?,
                None => return Err(self.refuse(at, Why::Malformed)),
            },
            Some(Term::Fix(id)) => typing::self_type(self.kernel, cx, id, at)?,
            _ => typing::type_of(self.kernel, cx, fun)?,
        };
        let kind = match store.term(fun) {
            Some(Term::Global(id, ..)) => action::kind_of(self.kernel, id, &ty)?,
            Some(Term::Lam(..) | Term::Fix(_)) if self.tracked.contains(&fun) => Kind::Tracked,
            Some(Term::Lam(..) | Term::Fix(_)) => Kind::Runs,
            _ => class::kind_of_function(self.kernel, cx, &ty)?.unwrap_or(Kind::Runs),
        };
        let ty = whnf(self.kernel, &ty)?;
        match ty.kind() {
            ValueKind::Pi(telescope, closure, _) => Ok((telescope.clone(), closure.clone(), kind)),
            _ => Err(self.refuse(at, Why::Malformed)),
        }
    }

    /// A constructor applied to the parameters of its type, which are
    /// erased, and then to its fields, each walked where the value is built
    /// (`lang.md` 2.4). It runs nothing of its own.
    fn built(
        &mut self,
        cx: &Context,
        fun: TermId,
        args: &[TermId],
        scale: Class,
        state: &mut State,
        at: Origin,
    ) -> Result<(), Refusal> {
        let store = self.kernel.store;
        let signature = self.kernel.signature;
        let Some(Term::Ctor(ctor, ..)) = store.term(fun) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        let found = signature.ctor(ctor).and_then(|decl| {
            let owner = signature.type_con(decl.type_con)?;
            let params = store.telescope(owner.own_params)?.len();
            let fields = store.telescope(decl.own_fields)?.to_vec();
            Some((params, fields))
        });
        let Some((params, fields)) = found else {
            return Err(self.refuse(at, Why::Malformed));
        };
        if args.len() != params + fields.len() {
            return Err(self.refuse(at, Why::Arity));
        }
        let mut values = Vec::with_capacity(args.len());
        for &arg in args.iter().take(params) {
            values.push(eval(self.kernel, cx.env(), arg)?);
        }
        let whole = built_at(scale);
        for (binder, &arg) in fields.iter().zip(args.iter().skip(params)) {
            let ty = eval(self.kernel, &Env::new().extend(&values), binder.ty)?;
            let class = class::field_held(self.kernel, cx, whole, binder.written, &ty)?;
            self.walk(cx, arg, times(scale, class), state)?;
            values.push(eval(self.kernel, cx.env(), arg)?);
        }
        Ok(())
    }

    // ---- a match ------------------------------------------------------------

    /// A `match`: the scrutinee, then each branch from the state after it,
    /// and the join of the branches. One that more than one constructor
    /// fits chooses a branch on a value in the program, which is a jump,
    /// and no open invariant admits it; one that a single constructor fits
    /// binds its fields and is no jump; one that none fits ends the path
    /// (`lang.md` 2.6, rule 5 of 1.3).
    fn matched(
        &mut self,
        cx: &Context,
        id: MatchId,
        scale: Class,
        state: &mut State,
        at: Origin,
    ) -> Result<(), Refusal> {
        let store = self.kernel.store;
        let Some(data) = store.match_data(id) else {
            return Err(self.refuse(at, Why::Malformed));
        };
        // A `match` on an address reads the tag through the address, and
        // the value in the cell is erased (`lang.md` 2.6).
        match data.place {
            Some(place) => self.walk(cx, place.at, scale, state)?,
            None => self.walk(cx, data.scrutinee, scale, state)?,
        }
        let ty = typing::checked_type(self.kernel, cx, data.scrutinee)?;
        let ty = whnf(self.kernel, &ty)?;
        let branches = store.branches(data.branches).to_vec();

        // The constructors that fit, and the fields of each one that has a
        // branch of its own.
        let fitting;
        let mut opened: Vec<Context> = Vec::with_capacity(branches.len());
        match ty.kind() {
            ValueKind::TypeCon(..) => {
                let matching::Reached { ctors, params } =
                    matching::reached(self.kernel, cx, &data, &ty, at)?;
                fitting = ctors.len();
                for branch in &branches {
                    let Some(ctor) = branch.ctor else {
                        return Err(self.refuse(at, Why::Malformed));
                    };
                    let taking = Some((ctor, params.as_slice()));
                    opened.push(self.branch(cx, &data, &ty, taking, at)?);
                }
            }
            ValueKind::TupleTy(..) => {
                fitting = 1;
                for _ in &branches {
                    opened.push(self.branch(cx, &data, &ty, None, at)?);
                }
            }
            _ => return Err(self.refuse(at, Why::Malformed)),
        }
        if fitting > 1 {
            self.runs(*state, at, MATCH_IN_PROGRAM)?;
        }

        let mut paths = Vec::with_capacity(branches.len() + 1);
        for (branch, fields) in branches.iter().zip(opened) {
            let Some(hypotheses) = store.telescope(branch.hypotheses) else {
                return Err(self.refuse(at, Why::Malformed));
            };
            let mut inner = fields;
            for binder in hypotheses {
                let ty = eval(self.kernel, inner.env(), binder.ty)?;
                inner = inner.push(Local {
                    ty,
                    definition: None,
                });
            }
            let mut path = *state;
            self.walk(&inner, branch.body, scale, &mut path)?;
            paths.push(path);
        }
        if let Some(default) = data.default {
            let mut path = *state;
            self.walk(cx, default, scale, &mut path)?;
            paths.push(path);
        }
        // The sequential invariants open after the `match` are those of
        // every path that gets there.
        let mut alive = paths.iter().filter(|path| !path.dead);
        let first = alive.next().map(|path| path.cells);
        let same = alive.all(|path| Some(path.cells) == first);
        let mut cells = Vec::new();
        if !same {
            for path in paths.iter().filter(|path| !path.dead) {
                cells.extend(self.list(*path));
            }
        }
        *state = State::join(&paths);
        match same {
            true => state.cells = first.filter(|_| state.held > 0).unwrap_or(0),
            false => self.keep(state, cells),
        }
        Ok(())
    }

    /// The context of a branch that takes the scrutinee apart: the one
    /// around the `match` as the branch reads it, then its fields
    /// (`lang.md` 2.6). A type that is a `match` on the scrutinee computes
    /// there.
    fn branch(
        &mut self,
        cx: &Context,
        data: &MatchData,
        ty: &Value,
        taking: Option<(CtorId, &[Value])>,
        at: Origin,
    ) -> Result<Context, Refusal> {
        let mut each =
            |_: &mut Kernel<'_, S>, _: &Context, _: &BranchField| Ok((Closedness::ByType, ()));
        let (inner, _) = matching::open_branch(self.kernel, cx, data, ty, taking, at, &mut each)?;
        Ok(inner)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const OPEN: State = State {
        held: 1,
        ran: 1,
        cells: 0,
        dead: false,
        opened_at: (Origin::CHECKER, true),
    };

    #[test]
    fn a_join_keeps_the_most_that_a_path_holds_and_ran() {
        let closed = State::holding(0);
        assert_eq!(State::join(&[closed, OPEN]), OPEN);
        assert_eq!(State::join(&[OPEN, closed]), OPEN);
    }

    #[test]
    fn a_path_that_never_gets_there_is_left_out_of_a_join() {
        let dead = State { dead: true, ..OPEN };
        let closed = State::holding(0);
        assert_eq!(State::join(&[dead, closed]), closed);
        // With no path that gets there, nothing after the join runs.
        assert!(State::join(&[dead]).dead);
        assert!(State::join(&[]).dead);
        assert!(!State::join(&[dead]).open());
    }
}
