//! The top level: every module in the order the module graph resolved them
//! in, every item in source order, and the errors of one run.
//!
//! Each item gives at most one error, the first one in it (`lang.md`
//! section 8). A definition that failed keeps its declared type, so the ones
//! that mention it are still checked; with no declared type it is absent, and
//! the ones that mention it are listed as not checked.

use std::collections::{BTreeMap, BTreeSet};

use lus_core::check::CheckInfo;
use lus_core::check::action::fill_actions;
use lus_core::check::closed::Table;
use lus_core::check::recursion::{self, Unproved};
use lus_core::class::{Class4, Locals};
use lus_core::error::CoreError;
use lus_core::ids::{CtorId, GlobalId, Lvl, Name, Origin, TermId, TypeConId};
use lus_core::library::{Found, Kind, Known};
use lus_core::region::Region;
use lus_core::signature::{GlobalDecl, GlobalKind};
use lus_core::term::{PiClass, SortClass, Term, Unfold, Written};
use lus_core::value::{Env, Head, Value};
use lus_core::zonk::{has_unsolved_meta, zonk, zonk_type_con};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic, sort};
use lus_diag::span::Loc;
use lus_syntax::ast::{Expr, ExprId, MachinePart, Mark, Stmt, StmtId};
use lus_syntax::intern::Symbol;

use crate::ctx::{Ctx, Definition, Position, SourceExpr};
use crate::error::{Elab, ElabError, NotCheckedBecause};
use crate::expr::{check, infer};
use crate::function::{self, SelfAs};
use crate::items::ItemRef;
use crate::roles;
use crate::session::{ModuleId, ModuleState, Session};

/// One definition that was not checked, and why (`lang.md` section 8).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct NotChecked {
    /// The module the definition is in.
    pub module: ModuleId,
    /// Its name.
    pub name: String,
    /// What it mentions that was not checked.
    pub because: String,
}

/// One definition of the run, in the order the modules and the statements put
/// it. It is what `lus dump core` writes.
pub struct Defined {
    /// The item it comes from.
    pub item: ItemRef,
    /// The module it belongs to.
    pub module: ModuleId,
    /// Its name.
    pub name: Name,
    /// The global it declares.
    pub global: GlobalId,
}

/// What one module declared: the globals and the type formers it added, each
/// as the half-open range of ids the signature gave them.
///
/// A module comes after every module it imports, and ids are handed out in
/// order, so these ranges put the definitions of a run in the order the
/// passes over the core need: what is mentioned is declared before what
/// mentions it.
///
/// # Invariants
///
/// `globals` and `type_cons` are half-open ranges of ids, `first` to one past
/// the last, and are empty when the module declared none. Ids are handed out in
/// order, so the ranges of two modules never overlap, and a module's range
/// comes after the ranges of the modules it imports.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Declared {
    /// The module.
    pub module: ModuleId,
    /// The first global it declared, and the one past its last.
    pub globals: (u32, u32),
    /// The first type former it declared, and the one past its last.
    pub type_cons: (u32, u32),
}

/// The recursions the checker gave a fuel it made, statement by statement,
/// each by the expression that writes it (`lang.md` 2.14). The same sources
/// name the same expressions, so a run of them may start from what another
/// run found.
///
/// # Invariants
///
/// The recursions of one item are in the order of the statement that makes them.
/// The same sources name the same expressions, so a run may start from the fuels
/// of another run of them.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Fuels(BTreeMap<ItemRef, Vec<SourceExpr>>);

impl Fuels {
    /// How many recursions were given a fuel.
    ///
    /// # Cost
    ///
    /// Adds up the lists of every item that has fuels: linear in those items,
    /// on every call.
    pub fn len(&self) -> usize {
        self.0.values().map(Vec::len).sum()
    }

    /// The fuels of one item, if it has any.
    pub fn of(&self, item: ItemRef) -> Option<&[SourceExpr]> {
        self.0.get(&item).map(Vec::as_slice)
    }

    /// True when no recursion was given a fuel.
    ///
    /// # Cost
    ///
    /// One [`Fuels::len`], so linear in the items that have fuels even where
    /// the first one would answer.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

/// What one run of the elaborator leaves: the errors, what was not checked,
/// and everything the dump needs.
///
/// # Invariants
///
/// `definitions` has one entry for each item that has a global, in the order of
/// the modules and then of the statements: a forward declaration and its
/// definition are one entry, made where the declaration stands. `declared` has
/// one entry for each module that was checked, in the order of the modules, and
/// its ranges cover the ids of `definitions`. `failed` holds the items that
/// gave an error, and each item gives at most one (`lang.md` section 8).
pub struct Elaboration<'s, 'r> {
    ctx: Ctx<'s, 'r>,
    diagnostics: Vec<Diagnostic>,
    not_checked: Vec<NotChecked>,
    pub(crate) definitions: Vec<Defined>,
    declared: Vec<Declared>,
    failed: BTreeSet<ItemRef>,
    check: CheckInfo,
    /// What never reduces, filled as `const` and the rule of closed
    /// computations ask (`lang.md` 2.15).
    closed: Table,
    /// The fuels each statement starts its first attempt with.
    given: Fuels,
    /// The fuels each statement ended with.
    fuels: Fuels,
    /// How many times a statement was taken back to be elaborated again.
    rewinds: u32,
    /// The forward declarations known to be actions from where they are
    /// declared: a run before this one found it at their definition.
    given_actions: BTreeSet<ItemRef>,
    /// The forward declarations that turned out actions at their definition
    /// while a definition elaborated in between mentions them.
    late_actions: BTreeSet<ItemRef>,
    /// Items whose statements stand after the one being defined, made
    /// already by a run that declares ahead (`crate::parallel`): their
    /// bodies were not elaborated in between.
    pub(crate) later: BTreeSet<ItemRef>,
    /// Whether modules may be made by several processes (`crate::parallel`),
    /// and whether one such run read a declaration as its body does not
    /// have it read: the run is then made again in order.
    ahead: bool,
    ahead_wrong: bool,
    pub(crate) made_ahead: MadeAhead,
}

/// What processes forked from the run made of it (`crate::parallel`).
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct MadeAhead {
    /// Bodies taken as a process made them.
    pub taken: u32,
    /// Bodies a process made again, once every body before them was in.
    pub again: u32,
    /// Bodies the run made itself.
    pub here: u32,
    /// Statements the spine took back, having read a body still to come.
    pub read_again: u32,
    /// Times the spine waited for every body before an item, or for the
    /// one it read.
    pub waited: u32,
    /// Runs made again in order, after one read a declaration as its body
    /// does not have it read.
    pub in_order: u32,
}

/// What a run held before one statement, past what [`Ctx::checkpoint`]
/// takes back: going back to it undoes what the statement left in the run.
pub(crate) struct RunMark {
    diagnostics: usize,
    not_checked: usize,
    definitions: usize,
    rewinds: u32,
}

impl Elaboration<'_, '_> {
    /// The run as it stands, to go back to before one item.
    ///
    /// # Cost
    ///
    /// Constant: four lengths.
    pub(crate) fn mark(&self) -> RunMark {
        RunMark {
            diagnostics: self.diagnostics.len(),
            not_checked: self.not_checked.len(),
            definitions: self.definitions.len(),
            rewinds: self.rewinds,
        }
    }

    /// Undoes what the items given left in the run since `mark`. The
    /// context is taken back by its own checkpoint.
    ///
    /// # Cost
    ///
    /// Linear in what the run left since `mark`, and logarithmic in the
    /// failed items, the fuels and the late actions for each item given.
    pub(crate) fn go_back(&mut self, mark: &RunMark, items: &[ItemRef]) {
        self.diagnostics.truncate(mark.diagnostics);
        self.not_checked.truncate(mark.not_checked);
        self.definitions.truncate(mark.definitions);
        self.rewinds = mark.rewinds;
        for item in items {
            self.failed.remove(item);
            self.fuels.0.remove(item);
            self.late_actions.remove(item);
        }
        self.closed.clear();
    }

    /// Adds a module that was elaborated whole, in the order of the
    /// modules.
    pub(crate) fn push_declared(&mut self, whole: Declared) {
        self.declared.push(whole);
    }

    /// Says that the run read a declaration as its body does not have it
    /// read, so it is made again in order.
    pub(crate) fn made_ahead_wrong(&mut self) {
        self.ahead_wrong = true;
    }
}

impl<'s> Elaboration<'s, 'static> {
    /// A run that has elaborated nothing yet, over the region that lasts.
    fn empty(session: &'s Session) -> Elaboration<'s, 'static> {
        Elaboration {
            ctx: Ctx::new(session, Region::leaked()),
            diagnostics: Vec::new(),
            not_checked: Vec::new(),
            definitions: Vec::new(),
            declared: Vec::new(),
            failed: BTreeSet::new(),
            check: CheckInfo::default(),
            closed: Table::new(),
            given: Fuels::default(),
            fuels: Fuels::default(),
            rewinds: 0,
            given_actions: BTreeSet::new(),
            late_actions: BTreeSet::new(),
            later: BTreeSet::new(),
            ahead: false,
            ahead_wrong: false,
            made_ahead: MadeAhead::default(),
        }
    }
}

impl<'s, 'r> Elaboration<'s, 'r> {
    /// The run over `region`: the context moves over as
    /// [`Ctx::rebrand`] says, and the rest, which holds no value, as it is.
    ///
    /// # Cost
    ///
    /// One [`Ctx::rebrand`].
    fn rebrand<'q>(self, region: &'q Region) -> Elaboration<'s, 'q> {
        Elaboration {
            ctx: self.ctx.rebrand(region),
            diagnostics: self.diagnostics,
            not_checked: self.not_checked,
            definitions: self.definitions,
            declared: self.declared,
            failed: self.failed,
            check: self.check,
            closed: self.closed,
            given: self.given,
            fuels: self.fuels,
            rewinds: self.rewinds,
            given_actions: self.given_actions,
            late_actions: self.late_actions,
            later: self.later,
            ahead: self.ahead,
            ahead_wrong: self.ahead_wrong,
            made_ahead: self.made_ahead,
        }
    }

    /// The errors of the run, in the order a run reports them.
    pub fn diagnostics(&self) -> &[Diagnostic] {
        &self.diagnostics
    }

    /// The definitions that were not checked, in the order of the modules.
    pub fn not_checked(&self) -> &[NotChecked] {
        &self.not_checked
    }

    /// Every definition the run made, in the order of the modules and then of
    /// the statements. It is what the dump walks.
    pub fn definitions(&self) -> &[Defined] {
        &self.definitions
    }

    /// The context, with the terms and the top level the run built.
    pub fn ctx(&self) -> &Ctx<'s, 'r> {
        &self.ctx
    }

    /// The same, to write a dump: printing replaces the solved unknowns first.
    pub fn ctx_mut(&mut self) -> &mut Ctx<'s, 'r> {
        &mut self.ctx
    }

    /// What each module that was checked declared, in the order of the
    /// modules. It is what the passes over the core walk.
    pub fn declared(&self) -> &[Declared] {
        &self.declared
    }

    /// True when the item gave an error in phase 2, or mentions something that
    /// was not checked. The passes over the core leave it alone: one
    /// definition gives one error (`lang.md` section 8).
    pub fn failed(&self, item: ItemRef) -> bool {
        self.failed.contains(&item)
    }

    /// What the passes over the core inferred. It is empty until they run.
    pub fn check_info(&self) -> &CheckInfo {
        &self.check
    }

    /// The recursions the run gave a fuel it made.
    pub fn fuels(&self) -> &Fuels {
        &self.fuels
    }

    /// What processes forked from the run made of it: all zero for a run
    /// made in order.
    pub fn made_ahead(&self) -> MadeAhead {
        self.made_ahead
    }

    /// How many times a statement was taken back to where it started and
    /// elaborated again with more fuels (`lang.md` 2.14).
    pub fn rewinds(&self) -> u32 {
        self.rewinds
    }

    /// The context and the table of the passes at once, which the driver of
    /// the passes writes into while it reads the terms.
    pub fn checking(&mut self) -> (&mut Ctx<'s, 'r>, &mut CheckInfo) {
        (&mut self.ctx, &mut self.check)
    }
}

/// What [`elaborate_each`] hands the run to: the run, the module so far, and
/// whether the module is whole.
pub type Left<'a, 's> = dyn for<'r> FnMut(&mut Elaboration<'s, 'r>, &Declared, bool) + 'a;

/// Elaborates every module of a session that is checked.
///
/// # Cost
///
/// One [`elaborate_with`] with nothing to prepare: the cost of elaborating the
/// whole program.
pub fn elaborate(session: &Session) -> Elaboration<'_, 'static> {
    elaborate_with(session, |_| {})
}

/// The same, with a chance to fill the context first.
///
/// An item whose global the caller declares before the run keeps it, so this
/// is how something the source has no words for yet reaches a name: the run
/// still checks what the source says about the item and keeps the global that
/// is there.
///
/// # Cost
///
/// Elaborates every module that is checked, each item once and in source order,
/// and then checks the levels of the whole run once and the `pub` signatures
/// once. An item is taken back and elaborated again for each recursion the
/// structural check refuses and gives a fuel (`lang.md` 2.14), so a statement
/// costs its elaboration times the attempts it makes. Each item also scans the
/// list of definitions made so far to see whether it has an entry, so the items
/// of a program cost their number squared there. A definition that follows its
/// forward declaration and turns out an action while another definition
/// mentions it is found by walking the body of every other definition made so
/// far, and the whole run is made again from the start with that fact known: at
/// most once for each such forward declaration, since actions only grow. The
/// diagnostics are sorted at the end.
///
/// # Called by
///
/// [`elaborate`], and the driver of the command line.
pub fn elaborate_with(
    session: &Session,
    prepare: impl Fn(&mut Ctx<'_, 'static>),
) -> Elaboration<'_, 'static> {
    elaborate_all(session, Fuels::default(), prepare, &mut |_, _, _| {})
}

/// [`elaborate_with`], handing each statement to `left` as
/// [`elaborate_each`] does, inside the region of the statement: what the
/// statement made as values is there to read only then.
///
/// # Cost
///
/// As [`elaborate_with`], and the cost of `left` for each statement.
pub fn elaborate_with_each<'s>(
    session: &'s Session,
    prepare: impl Fn(&mut Ctx<'_, 'static>),
    left: &mut Left<'_, 's>,
) -> Elaboration<'s, 'static> {
    elaborate_all(session, Fuels::default(), prepare, left)
}

/// [`elaborate`], handing the run to `left` each time a top-level statement
/// is left, with the module so far, and each time a module is left, with
/// the whole module and `true`. What a statement made is final once it is
/// left: a statement rewinds and overwrites only what it made itself, and an
/// import is never elaborated after its importer. Only a forward
/// declaration waits: its body comes with a later statement of its module,
/// which may change the signature until then. A run made again from the
/// start (see [`elaborate_all`]) hands its first module again.
///
/// # Cost
///
/// As [`elaborate_with`], and `left` is called once for each statement and once
/// for each module, with the run so far; what `left` does is added to each. A
/// run made again from the start hands its first module again.
///
/// With `jobs` past zero, as many processes forked from the run make the
/// bodies of the definitions ([`crate::parallel::every_module`]), and the
/// run is the same.
///
/// # Called by
///
/// The driver of the command line.
pub fn elaborate_each<'s>(
    session: &'s Session,
    jobs: usize,
    left: &mut Left<'_, 's>,
) -> Elaboration<'s, 'static> {
    elaborate_all(
        session,
        Fuels::default(),
        |ctx| {
            ctx.compact_definitions();
            ctx.set_jobs(jobs);
        },
        left,
    )
}

/// Elaborates every module of a session, each statement starting from the
/// fuels another run of the same sources found for it, with the context set
/// up by `prepare` first, as [`elaborate_with`] does. A run that finds no
/// more has nothing to take back, and makes what a run that took its
/// attempts back made.
///
/// # Cost
///
/// One clone of the fuels given, `prepare`, and then as [`elaborate_with`]:
/// a run that starts from the fuels another run found has no recursion to
/// take back, so each statement is elaborated once.
pub fn elaborate_from_with<'s>(
    session: &'s Session,
    fuels: &Fuels,
    prepare: impl Fn(&mut Ctx<'_, 'static>),
) -> Elaboration<'s, 'static> {
    elaborate_all(session, fuels.clone(), prepare, &mut |_, _, _| {})
}

/// The run itself. In a cycle of forward declarations a definition may call
/// a member that only its own body, later, shows to be an action (rule 6 of
/// `lang.md` 1.3). The run is then made again with that member an action
/// from its declaration on, so that the call is bound in front of its
/// statement as any call of an action is. Actions only grow, so this ends.
fn elaborate_all<'s>(
    session: &'s Session,
    given: Fuels,
    prepare: impl Fn(&mut Ctx<'_, 'static>),
    left: &mut Left<'_, 's>,
) -> Elaboration<'s, 'static> {
    let mut given = given;
    let mut actions = BTreeSet::new();
    let mut ahead = true;
    let mut in_order = 0;
    loop {
        let start = given.clone();
        let mut run = elaborate_once(session, given, actions.clone(), &prepare, left, ahead);
        if run.ahead_wrong {
            ahead = false;
            given = start;
            in_order = run.made_ahead.in_order + 1;
            continue;
        }
        run.made_ahead.in_order = in_order;
        if run.late_actions.is_subset(&actions) {
            return run;
        }
        actions.extend(run.late_actions.iter().copied());
        given = run.fuels.clone();
    }
}

/// One run, with the forward declarations known to be actions.
fn elaborate_once<'s>(
    session: &'s Session,
    given: Fuels,
    given_actions: BTreeSet<ItemRef>,
    prepare: &impl Fn(&mut Ctx<'_, 'static>),
    left: &mut Left<'_, 's>,
    ahead: bool,
) -> Elaboration<'s, 'static> {
    let mut run = Elaboration {
        ctx: Ctx::new(session, Region::leaked()),
        diagnostics: Vec::new(),
        not_checked: Vec::new(),
        definitions: Vec::new(),
        declared: Vec::new(),
        failed: BTreeSet::new(),
        check: CheckInfo::default(),
        closed: Table::new(),
        given,
        fuels: Fuels::default(),
        rewinds: 0,
        given_actions,
        late_actions: BTreeSet::new(),
        later: BTreeSet::new(),
        ahead,
        ahead_wrong: false,
        made_ahead: MadeAhead::default(),
    };
    prepare(&mut run.ctx);
    #[cfg(unix)]
    if run.ctx.compacts()
        && run.ahead
        && let Some(mut parallel) = crate::parallel::Parallel::new(run.ctx.jobs())
    {
        crate::parallel::every_module(&mut run, left, &mut parallel);
        return end_of_run(run, session);
    }
    for module in session.modules() {
        if module.state != ModuleState::Ok {
            continue;
        }
        let first_global = run.ctx.cx().signature().global_count();
        let first_type_con = run.ctx.cx().signature().type_con_count();
        let first = (first_global, first_type_con);
        module_items(&mut run, module.id, first, left);
        let last_global = run.ctx.cx().signature().global_count();
        let last_type_con = run.ctx.cx().signature().type_con_count();
        let whole = Declared {
            module: module.id,
            globals: (first_global, last_global),
            type_cons: (first_type_con, last_type_con),
        };
        run.declared.push(whole);
        in_own_region(&mut run, |run| left(run, &whole, true));
    }
    end_of_run(run, session)
}

/// What a run does once every module is elaborated.
fn end_of_run<'s>(
    mut run: Elaboration<'s, 'static>,
    session: &'s Session,
) -> Elaboration<'s, 'static> {
    in_own_region(&mut run, universe_cycle);
    // A `pub` signature names `pub` things, which only the whole run can say
    // (`lang.md` 2.9).
    let refused = crate::pub_signature::check(&run.ctx, &|item| run.failed.contains(&item));
    for (item, diagnostic) in refused {
        run.failed.insert(item);
        run.diagnostics.push(diagnostic);
    }
    let order = session.file_order();
    sort(&mut run.diagnostics, &order);
    run
}

/// Every item of one module, in source order. `first` is the first global
/// and the first type former of the module; each statement left is handed
/// to `left` with the module so far.
fn module_items<'s>(
    run: &mut Elaboration<'s, 'static>,
    module: ModuleId,
    first: (u32, u32),
    left: &mut Left<'_, 's>,
) {
    for (at, stmt, item) in items_of(run, module) {
        run.ctx.set_statement(at);
        in_own_region(run, |run| {
            item_statement(run, item, stmt);
            let so_far = Declared {
                module,
                globals: (first.0, run.ctx.cx().signature().global_count()),
                type_cons: (first.1, run.ctx.cx().signature().type_con_count()),
            };
            left(run, &so_far, false);
        });
    }
}

/// The items of one module, each with its place among the statements and
/// its statement, in source order. The context is left in the module.
///
/// # Cost
///
/// Linear in the statements of the module: one look in the table of items
/// for each.
pub(crate) fn items_of(
    run: &mut Elaboration<'_, '_>,
    module: ModuleId,
) -> Vec<(u32, StmtId, ItemRef)> {
    run.ctx.set_module(module);
    let top = match run.ctx.session().module(module) {
        Some(found) => found.ast.top,
        None => return Vec::new(),
    };
    let stmts = run.ctx.stmt_list(top);
    // A statement that phase 1 refused is no item, and it was reported
    // already.
    stmts
        .into_iter()
        .enumerate()
        .filter_map(|(at, stmt)| {
            let item = item_of(run.ctx.session(), module, stmt)?;
            Some((u32::try_from(at).unwrap_or(u32::MAX), stmt, item))
        })
        .collect()
}

/// Runs `work` on the run in a region of its own: every value it makes is
/// given back when it ends. A statement runs so, with what the run does with
/// it once it is elaborated. Between two of them the run holds values of
/// none, so the run keeps its context over a region that lasts.
///
/// # Cost
///
/// One [`Elaboration::rebrand`] into the region and one out of it, and the
/// cost of `work`.
pub(crate) fn in_own_region<'s>(
    run: &mut Elaboration<'s, 'static>,
    work: impl for<'r> FnOnce(&mut Elaboration<'s, 'r>),
) {
    let region = Region::new();
    let session = run.ctx.session();
    let outside = std::mem::replace(run, Elaboration::empty(session));
    let mut inside = outside.rebrand(&region);
    work(&mut inside);
    *run = inside.rebrand(Region::leaked());
}

/// One top-level statement that declares an item.
///
/// # Cost
///
/// The elaboration of the statement, with every attempt it takes, and the
/// end of its definition (see [`define`] and [`Ctx::end_of_definition`]).
pub(crate) fn item_statement<'r>(run: &mut Elaboration<'_, 'r>, item: ItemRef, stmt: StmtId) {
    let (name, made) = match run.ctx.stmt(stmt) {
        Stmt::Extern { name, ty, .. } => (name, Made::Declared(ty, GlobalKind::Extern)),
        Stmt::Def {
            name,
            ty: Some(ty),
            value: None,
            ..
        } => (name, Made::Declared(ty, GlobalKind::Def)),
        Stmt::Def {
            name,
            ty,
            value: Some(value),
            ..
        } => (name, Made::Defined(ty, value)),
        _ => return,
    };
    let text = run.ctx.name(name.sym);
    let loc = run.ctx.loc_of_span(name.span);
    let global = run.ctx.global_of_item(item);
    run.ctx.begin_definition(Definition {
        item,
        sym: name.sym,
        name: text,
        loc,
        global,
    });
    let first_new_type = run.ctx.cx().signature().type_con_count();
    // A part of an async function, or the record of them, is elaborated from
    // the tree the checker builds for it (`lang.md` 2.5).
    let lowered = match made {
        Made::Defined(_, value) => machine_part(&run.ctx, value),
        Made::Declared(..) => None,
    };
    // The other parts of an async function read what the `await`s of the
    // plain function saw, which its definition writes out last, so those
    // terms stay in the store. The others are built before the part that
    // first asks for them begins, and stay below its mark.
    let read_later = matches!(
        lowered,
        Some((_, crate::machine::Part::Of(MachinePart::Plain)))
    );
    let made = match lowered {
        Some((function, part)) => match crate::machine::prepare(&mut run.ctx, function, part) {
            Ok((tree, number, ty, value)) => {
                run.ctx.set_lowered(Some((tree, number, value)));
                Made::Defined(ty, value)
            }
            Err(error) => {
                failed(run, item, &error, loc);
                run.ctx.end_definition();
                return;
            }
        },
        None => made,
    };
    let attempt = Attempt {
        item,
        name: text,
        sym: name.sym,
        made,
        first_new_type,
    };
    let mark = run.ctx.cx().store().mark();
    let first_meta = run.ctx.cx().metas().count();
    // A part of an async function is made whole: the parts after it read
    // what it saw.
    // So is a definition that gives a type: what mentions it in a type
    // unfolds it.
    let only = run.ctx.declarations_only();
    let gives_a_type = match attempt.made {
        Made::Defined(declared, value) => gives_a_type(&run.ctx, declared, value),
        Made::Declared(..) => false,
    };
    if lowered.is_some() || gives_a_type {
        run.ctx.set_declarations_only(false);
    }
    let outcome = until_it_ends(run, &attempt);
    run.ctx.set_declarations_only(only);
    if run.ctx.take_taken_back() {
        run.fuels.0.remove(&item);
        run.ctx.set_lowered(None);
        run.ctx.end_definition();
        return;
    }
    let outcome = match run.ctx.take_stopped_declared() {
        true => declared_only(run, &attempt),
        false => outcome,
    };
    run.ctx.set_lowered(None);
    // What the `await`s of a plain function saw is written out while its
    // unknowns still read their scopes.
    let outcome = match (outcome, lowered) {
        (Ok(()), Some((function, crate::machine::Part::Of(MachinePart::Plain)))) => {
            crate::machine::settle_seen(&mut run.ctx, function)
        }
        (outcome, _) => outcome,
    };
    // What the definition made that the signature does not reach is read no
    // more: the store is cut back to where it began.
    let outcome = match outcome {
        Ok(()) if run.ctx.compacts() && !read_later => run.ctx.compact_definition(mark, first_meta),
        other => other,
    };
    if let Err(error) = outcome {
        failed(run, item, &error, loc);
    } else if global.is_some() && matches!(attempt.made, Made::Defined(..)) {
        note_late_action(run, item);
    }
    // The C symbol an `extern` names after `=` (`lang.md` 2.2).
    if let Stmt::Extern {
        symbol: Some(symbol),
        ..
    } = run.ctx.stmt(stmt)
        && let Some(global) = run.ctx.global_of_item(item)
    {
        let symbol = run.ctx.name(symbol.sym);
        if let Err(error) = run
            .ctx
            .cx_mut()
            .signature_mut()
            .set_c_symbol(global, symbol)
        {
            failed(run, item, &ElabError::Core(error), loc);
        }
    }
    // How the code of the definition is compiled (`lang.md` 2.2). The names
    // phase refuses a statement whose attributes do not fit, so none gets
    // here; were one to, it would ask nothing.
    if let Some(global) = run.ctx.global_of_item(item)
        && let Some(ast) = run.ctx.ast()
        && !ast.attributes(stmt).is_empty()
    {
        let session = run.ctx.session();
        let file = session.module(run.ctx.module()).map(|module| module.file);
        let (asked, misfits) = match file {
            Some(file) => crate::items::read_attributes(session, ast, file, stmt),
            None => (crate::items::Asked::default(), Vec::new()),
        };
        if misfits.is_empty()
            && let Err(error) = run
                .ctx
                .cx_mut()
                .signature_mut()
                .set_compile(global, asked.compile)
        {
            failed(run, item, &ElabError::Core(error), loc);
        }
    }
    // A definition that failed keeps its declared type, so it is in the dump
    // with no body. A forward declaration and its definition are one item and
    // one entry.
    if let Some(global) = run.ctx.global_of_item(item)
        && !run.definitions.iter().any(|defined| defined.item == item)
    {
        let module = run.ctx.module();
        run.definitions.push(Defined {
            item,
            module,
            name: text,
            global,
        });
    }
    run.ctx.end_definition();
}

/// Whether a statement defines a type former or a definition that gives a
/// type.
///
/// # Cost
///
/// A walk down the markings of the declared type and of the value: linear
/// in how deep they are nested.
pub(crate) fn defines_a_type(ctx: &Ctx, stmt: StmtId) -> bool {
    match ctx.stmt(stmt) {
        Stmt::Def {
            ty,
            value: Some(value),
            ..
        } => matches!(ctx.expr(value), Expr::TypeDef(_)) || gives_a_type(ctx, ty, value),
        _ => false,
    }
}

/// Whether a definition gives a type: its declared type, or the result of
/// the function its value is written as, is a sort.
fn gives_a_type(ctx: &Ctx, declared: Option<ExprId>, value: ExprId) -> bool {
    let Some(ast) = ctx.ast() else {
        return false;
    };
    let strip = |mut at: ExprId| {
        while let Expr::Marked { inner, .. } = *ast.expr(at) {
            at = inner;
        }
        at
    };
    let result = |at: ExprId| match *ast.expr(strip(at)) {
        Expr::Function(id) => ast.function(id).and_then(|data| data.result),
        _ => Some(at),
    };
    let is_sort =
        |at: Option<ExprId>| at.is_some_and(|at| matches!(ast.expr(strip(at)), Expr::Type));
    match declared {
        Some(declared) => is_sort(result(declared)),
        None => written_as_function(ctx, value) && is_sort(result(value)),
    }
}

/// What an item made elsewhere left besides its global
/// (`crate::parallel`).
pub(crate) struct TookItem<'a> {
    pub(crate) diagnostics: &'a [Diagnostic],
    pub(crate) not_checked: &'a [NotChecked],
    pub(crate) failed: bool,
    pub(crate) absent: bool,
    pub(crate) fuels: Option<&'a [SourceExpr]>,
}

/// Takes into the run what an item made elsewhere left, as
/// [`item_statement`] leaves it: its errors, whether it failed, its fuels,
/// its entry among the definitions.
///
/// # Cost
///
/// Linear in what it left and in the definitions of the run, which are
/// searched for its entry, and one walk of the late actions of a forward
/// declaration (as in [`item_statement`]).
pub(crate) fn took(run: &mut Elaboration, item: ItemRef, global: GlobalId, made: TookItem) {
    run.diagnostics.extend(made.diagnostics.iter().cloned());
    run.not_checked.extend(made.not_checked.iter().cloned());
    if made.failed {
        run.failed.insert(item);
    }
    if made.absent {
        run.ctx.set_absent(item);
    }
    if let Some(fuels) = made.fuels {
        run.fuels.0.insert(item, fuels.to_vec());
    }
    // As in `item_statement`: before the entry of a definition with no
    // forward declaration is made.
    if !made.failed {
        note_late_action(run, item);
    }
    if !run.definitions.iter().any(|defined| defined.item == item) {
        let name = run
            .ctx
            .cx()
            .signature()
            .global(global)
            .map(|decl| decl.name);
        if let Some(name) = name {
            let module = run.ctx.module();
            run.definitions.push(Defined {
                item,
                module,
                name,
                global,
            });
        }
    }
}

/// Whether an item is a name of the table of the library
/// (`lus_core::library`), which [`note_builtin`] notes where it is defined.
///
/// # Cost
///
/// One look in the items of its module, and one in the table of the
/// library by the text of its name.
pub(crate) fn is_known(ctx: &Ctx, item: ItemRef) -> bool {
    let session = ctx.session();
    let Some(found) = session.items(item.module).get(item.index as usize) else {
        return true;
    };
    let module = session.name_of(item.module);
    let Some(path) = module.strip_prefix("std.") else {
        return false;
    };
    Known::of(path, session.interner.get(found.name.sym)).is_some()
}

/// Whether a value is written as a function, `0 function` and `tracked
/// function` included: its body is a function.
///
/// # Cost
///
/// Constant: two looks in the tree.
pub(crate) fn written_as_function(ctx: &Ctx, value: ExprId) -> bool {
    match ctx.expr(value) {
        Expr::Function(_) => true,
        Expr::Marked { inner, .. } => matches!(ctx.expr(inner), Expr::Function(_)),
        _ => false,
    }
}

/// A definition that stopped at its declaration (`Ctx::stop_at_declaration`)
/// ends as a forward declaration does: its global is marked as the text of
/// its type asks, and is a name of the library when it is one.
fn declared_only<'r>(run: &mut Elaboration<'_, 'r>, attempt: &Attempt) -> Elab<'r, ()> {
    let Some(global) = run.ctx.global_of_item(attempt.item) else {
        return Ok(());
    };
    let written: Vec<ExprId> = match attempt.made {
        Made::Declared(ty, _) => vec![ty],
        Made::Defined(declared, value) => declared.into_iter().chain([value]).collect(),
    };
    for one in written {
        mark_checker_function(&mut run.ctx, global, one)?;
    }
    note_builtin(&mut run.ctx, Builtin::Global(global));
    // What its type says of it as an action holds from here on; what its
    // body says comes with the body.
    fill_actions(run.ctx.cx_mut(), &[global])?;
    Ok(())
}

/// The async function and the part a definition's value stands for: a part
/// the parser wrote a definition of, or the program's own definition, which
/// is the record of the parts (`lang.md` 2.5).
fn machine_part<'r>(ctx: &Ctx<'_, 'r>, value: ExprId) -> Option<(ExprId, crate::machine::Part)> {
    match ctx.expr(value) {
        Expr::Machine { function, part } => Some((function, crate::machine::Part::Of(part))),
        Expr::Async(_) => Some((value, crate::machine::Part::Record)),
        _ => None,
    }
}

/// A definition that follows its forward declaration and turned out an
/// action, while a definition elaborated in between mentions it: that one
/// read it as no action, so the run is made again (rule 6 of `lang.md`
/// 1.3).
fn note_late_action<'r>(run: &mut Elaboration<'_, 'r>, item: ItemRef) {
    if run.given_actions.contains(&item) {
        return;
    }
    // With no forward declaration its name comes into scope at its own
    // definition, so nothing elaborated before its body mentions it.
    let forward = run
        .ctx
        .session()
        .items(item.module)
        .get(item.index as usize)
        .is_some_and(|found| found.declaration.is_some());
    if !forward {
        return;
    }
    let Some(global) = run.ctx.global_of_item(item) else {
        return;
    };
    if !run.ctx.cx().signature().is_action(global) {
        return;
    }
    let Some(at) = run
        .definitions
        .iter()
        .position(|defined| defined.item == item)
    else {
        return;
    };
    // A forward declaration makes its entry where it stands, so a member
    // declared before this one has its entry before it, though its body was
    // elaborated after this declaration. Any other definition whose body
    // mentions this one read it after its declaration, where the name came
    // into scope, and so before this body: in between.
    let between: Vec<GlobalId> = run
        .definitions
        .iter()
        .enumerate()
        .filter(|(place, defined)| *place != at && !run.later.contains(&defined.item))
        .map(|(_, defined)| defined.global)
        .collect();
    let signature = run.ctx.cx().signature();
    let mentioned = between.into_iter().any(|other| {
        signature
            .global(other)
            .and_then(|decl| decl.body)
            .is_some_and(|body| mentions_global(&run.ctx, body, global))
    });
    if mentioned {
        run.late_actions.insert(item);
    }
}

/// Whether a term mentions the global, at any depth.
fn mentions_global<'r>(ctx: &Ctx<'_, 'r>, term: TermId, global: GlobalId) -> bool {
    let store = ctx.cx().store();
    let mut todo = vec![term];
    let mut seen = BTreeSet::new();
    while let Some(at) = todo.pop() {
        if !seen.insert(at) {
            continue;
        }
        let Some(found) = store.term(at) else {
            continue;
        };
        if found == Term::Global(global) {
            return true;
        }
        match store.flat_parts(found) {
            Some(parts) => todo.extend(parts),
            None => todo.extend(
                lus_core::children::children(store, ctx.cx().signature(), found)
                    .unwrap_or_default()
                    .into_iter()
                    .map(|child| child.term),
            ),
        }
    }
    false
}

/// What one statement is elaborated from, as many times as its recursions
/// ask (`lang.md` 2.14).
struct Attempt {
    item: ItemRef,
    name: Name,
    /// The name as the source writes it.
    sym: Symbol,
    made: Made,
    first_new_type: u32,
}

/// One statement, elaborated until every recursion in it is known to end
/// (`lang.md` 2.14, "How it ends"). A declared type is read by the checker as
/// a body is, so an `extern` or a forward declaration goes through this too
/// (`lang.md` 2.8).
///
/// The statement is elaborated with no fuel first, and the structural check
/// runs on what that made. Each `loop` that is not `unbounded`, and each
/// `function` calling itself by `self`, its label or its forward-declared
/// name, that the check refuses is then given a fuel the checker makes: the
/// context goes back to where the statement started and the statement is
/// elaborated again, until the check refuses nothing new.
///
/// A recursion that no measure proves is LUS5005, and the statement fails as
/// any other does (`lang.md` section 8): it keeps the type it declared, with
/// no body, so that it never unfolds. A type that the failure left unfinished
/// is no type, and the statement is then absent.
fn until_it_ends<'r>(run: &mut Elaboration<'_, 'r>, attempt: &Attempt) -> Elab<'r, ()> {
    let mut fuelled = run.given.0.get(&attempt.item).cloned().unwrap_or_default();
    let outcome = attempts(run, attempt, &mut fuelled);
    run.ctx.set_fuelled(&[]);
    if !fuelled.is_empty() {
        run.fuels.0.insert(attempt.item, fuelled);
    }
    outcome
}

/// The attempts at one statement, from the fuels it starts with. `fuelled`
/// ends as the fuels of the last one.
fn attempts<'r>(
    run: &mut Elaboration<'_, 'r>,
    attempt: &Attempt,
    fuelled: &mut Vec<SourceExpr>,
) -> Elab<'r, ()> {
    // An error that most often rides on a move that succeeds is built
    // short, and a statement that fails after one was built is elaborated
    // again in full, so the error it reports says all it can.
    let was = run.ctx.set_errors_in_full(false);
    let outcome = attempts_short(run, attempt, fuelled);
    run.ctx.set_errors_in_full(was);
    outcome
}

/// [`attempts`], with the errors built short until one fails.
fn attempts_short<'r>(
    run: &mut Elaboration<'_, 'r>,
    attempt: &Attempt,
    fuelled: &mut Vec<SourceExpr>,
) -> Elab<'r, ()> {
    // Nothing of the statement is made yet, so going back here leaves no
    // trace of an attempt.
    let mut start = run.ctx.checkpoint();
    loop {
        let short = run.ctx.errors_short();
        run.ctx.set_fuelled(fuelled);
        let first_term = run.ctx.cx().store().term_count();
        let outcome = once(run, attempt);
        // A run that declares ahead takes back a statement that read the
        // body of a definition still to come (`crate::parallel`).
        if run.ctx.takes_back() && lus_core::watch::read_a_body() {
            run.ctx.rewind(start);
            run.ctx.take_stopped_declared();
            run.ctx.take_was_declared_only();
            run.ctx.set_taken_back();
            return Ok(());
        }
        if run.ctx.stopped_declared() {
            return outcome;
        }
        let wanted = match &outcome {
            Ok(()) => unproved(&mut run.ctx, attempt, fuelled),
            Err(ElabError::Plain(diagnostic))
                if diagnostic.code == codes::CANNOT_PROVE_THAT_IT_ENDS =>
            {
                if !keeps_its_type(&mut run.ctx, attempt.item) {
                    run.ctx.rewind(start);
                    run.closed.clear();
                }
                return outcome;
            }
            // A recursion that never ends, unfolded by a conversion before
            // the statement was done, is what runs into a limit of the
            // checker. It owes a fuel as it would at the end.
            Err(error) if hit_a_limit(error) => made_unproved(&mut run.ctx, first_term, fuelled),
            Err(_) => Vec::new(),
        };
        if wanted.is_empty() {
            let again =
                outcome.is_err() && !run.ctx.errors_in_full() && run.ctx.errors_short() > short;
            if !again {
                return outcome;
            }
            run.ctx.rewind(start);
            run.closed.clear();
            start = run.ctx.checkpoint();
            run.ctx.set_errors_in_full(true);
            continue;
        }
        run.ctx.rewind(start);
        run.rewinds = run.rewinds.saturating_add(1);
        // What never reduces was asked of bodies that are gone.
        run.closed.clear();
        start = run.ctx.checkpoint();
        fuelled.extend(wanted);
    }
}

/// One elaboration of a statement, with the fuels the context holds.
fn once<'r>(run: &mut Elaboration<'_, 'r>, attempt: &Attempt) -> Elab<'r, ()> {
    // The type and the value the item writes are its own: a result `const U`
    // stands on them and on no other function (`lang.md` 2.15).
    let written: Vec<ExprId> = match attempt.made {
        Made::Declared(ty, _) => vec![ty],
        Made::Defined(declared, value) => declared.into_iter().chain([value]).collect(),
    };
    let own = match run.ctx.ast() {
        Some(ast) => written
            .iter()
            .filter_map(|one| function::function_written(ast, *one))
            .collect(),
        None => Vec::new(),
    };
    run.ctx.set_own_functions(own);
    let made = match attempt.made {
        Made::Declared(ty, kind) => declare(&mut run.ctx, attempt.item, attempt.name, ty, kind),
        Made::Defined(declared, value) => {
            define(&mut run.ctx, &mut run.closed, attempt, declared, value)
        }
    };
    made.and_then(|()| zonk_new_types(&mut run.ctx, attempt.first_new_type))?;
    // A forward declaration that a run before this one found an action is
    // one from here on, for the definitions before its own (rule 6 of
    // `lang.md` 1.3).
    if matches!(attempt.made, Made::Declared(_, GlobalKind::Def))
        && run.given_actions.contains(&attempt.item)
        && let Some(global) = run.ctx.global_of_item(attempt.item)
    {
        run.ctx.cx_mut().signature_mut().set_action(global)?;
    }
    actions_of(run, attempt.item)
}

/// Says whether the definition an item made is an action, by its type or by
/// what its body runs (rule 6 of `lang.md` 1.3). Evaluation never unfolds an
/// action, and a call of one is bound in front of its statement, so every
/// definition elaborated after this one has to know. A definition of a cycle
/// of forward declarations is asked alone here, with the others as they
/// stand; the passes over the core ask the cycle as a whole.
fn actions_of<'r>(run: &mut Elaboration<'_, 'r>, item: ItemRef) -> Elab<'r, ()> {
    let Some(global) = run.ctx.global_of_item(item) else {
        return Ok(());
    };
    fill_actions(run.ctx.cx_mut(), &[global])?;
    Ok(())
}

/// Whether an error is a limit of the checker and no verdict on the program.
fn hit_a_limit<'r>(error: &ElabError<'r>) -> bool {
    match error {
        ElabError::Core(CoreError::TooDeep) => true,
        ElabError::Plain(diagnostic) => diagnostic.code == codes::CONST_EVALUATION_CUT_SHORT,
        _ => false,
    }
}

/// Whether a statement that failed keeps the global it declared: it has one,
/// and its type holds no unknown the failure left. The type is then written
/// with every solution in, as the type of a definition that passed is.
fn keeps_its_type<'r>(ctx: &mut Ctx<'_, 'r>, item: ItemRef) -> bool {
    let Some(global) = ctx.global_of_item(item) else {
        return false;
    };
    let Some(ty) = ctx.cx().signature().global(global).map(|decl| decl.ty) else {
        return false;
    };
    if has_unsolved_meta(ctx.cx(), ty).is_some() {
        return false;
    }
    zonk_global_ty(ctx, global).is_ok()
}

/// The recursions of a statement the structural check refuses and that have
/// no fuel yet, by the expression that writes each (`lang.md` 2.8 and 2.14).
/// A fault of the check is left to the passes over the core, which report it.
fn unproved<'r>(
    ctx: &mut Ctx<'_, 'r>,
    attempt: &Attempt,
    fuelled: &[SourceExpr],
) -> Vec<SourceExpr> {
    if !can_fuel(ctx) {
        return Vec::new();
    }
    let Some(global) = ctx.global_of_item(attempt.item) else {
        return Vec::new();
    };
    let found = {
        let (cx, levels) = ctx.core_mut();
        recursion::unproved(cx, levels, &[global])
    };
    let Ok(found) = found else {
        return Vec::new();
    };
    let mut wanted = Vec::new();
    for one in found {
        let site = match (one, attempt.made) {
            (Unproved::Global(_), Made::Defined(_, value)) => Some(ctx.written(value)),
            // A declaration has no body, so nothing in it calls its name.
            (Unproved::Global(_), Made::Declared(..)) => None,
            (Unproved::Fix(term), _) => ctx
                .cx()
                .store()
                .origin(term)
                .and_then(|origin| ctx.written_at(origin)),
        };
        if let Some(site) = site
            && !fuelled.contains(&site)
            && !wanted.contains(&site)
        {
            wanted.push(site);
        }
    }
    wanted
}

/// The same for an attempt that did not finish: every local function and
/// every `loop` it made, each read alone (`recursion::fix_unproved`). Only a
/// recursion the attempt wrote, and not one the checker copied, names the
/// expression that writes it.
fn made_unproved<'r>(
    ctx: &mut Ctx<'_, 'r>,
    first_term: u32,
    fuelled: &[SourceExpr],
) -> Vec<SourceExpr> {
    if !can_fuel(ctx) {
        return Vec::new();
    }
    let last = ctx.cx().store().term_count();
    let mut wanted = Vec::new();
    for index in first_term..last {
        let term = TermId::new(index);
        let Some(Term::Fix(fix)) = ctx.cx().store().term(term) else {
            continue;
        };
        // An `unbounded` loop owes nothing (`lang.md` 2.14).
        let opaque = ctx
            .cx()
            .store()
            .fix_data(fix)
            .is_none_or(|data| data.unfold == Unfold::Opaque);
        if opaque {
            continue;
        }
        let Some(site) = ctx
            .cx()
            .store()
            .origin(term)
            .and_then(|origin| ctx.written_at(origin))
        else {
            continue;
        };
        if fuelled.contains(&site) || wanted.contains(&site) {
            continue;
        }
        let refused = {
            let (cx, levels) = ctx.core_mut();
            recursion::fix_unproved(cx, levels, term)
        };
        if refused.unwrap_or(false) {
            wanted.push(site);
        }
    }
    wanted
}

/// A fuel is built from `Nat`, `Lt`, `Acc` and `wf_nat` of the prelude
/// (`lang.md` 2.8). A run whose prelude has not got them makes none, and the
/// structural check reports what it refused.
fn can_fuel<'r>(ctx: &Ctx<'_, 'r>) -> bool {
    let builtins = ctx.cx().signature().builtins();
    builtins.type_con(Known::PreludeNat).is_some()
        && builtins.global(Known::PreludeLt).is_some()
        && builtins.type_con(Known::PreludeAcc).is_some()
        && builtins.ctor(Known::PreludeAccCtorAcc).is_some()
        && builtins.global(Known::PreludeWfNat).is_some()
}

/// LUS2017: a declaration writes bare `Type` where its class goes, as the
/// type it declares or as the result of the former it declares: a
/// declaration has no body to read the class off (`lang.md` 2.2).
fn bare_type<'r>(ctx: &Ctx<'_, 'r>, ty: ExprId) -> Elab<'r, ()> {
    let Some(ast) = ctx.ast() else {
        return Ok(());
    };
    let mut at = ty;
    for _ in 0..MAX_RESULTS {
        match *ast.expr(at) {
            Expr::Type => {
                let loc = ctx.expr_loc(at);
                return Err(ElabError::of(Diagnostic::new(
                    codes::DECLARATION_WRITES_BARE_TYPE,
                    loc,
                    "declare the class: `0 Type`, `1 Type`, `tracked Type` or `* Type`",
                )));
            }
            Expr::Function(id) => match ast.function(id).and_then(|data| data.result) {
                Some(result) => at = result,
                None => return Ok(()),
            },
            Expr::Marked {
                mark: Mark::Zero | Mark::Tracked,
                inner,
            } if matches!(ast.expr(inner), Expr::Function(_)) => {
                at = inner;
            }
            _ => return Ok(()),
        }
    }
    Ok(())
}

/// How many results deep [`bare_type`] looks: a function type returning a
/// function type, and so on. The parser nests at most 256 levels.
const MAX_RESULTS: u32 = 512;

/// The class of a declared value, which decides what it is (`lang.md` 2.2):
/// a ghost constant for `0`, a symbol for `*`, and LUS2031 for `1`, a
/// resource from nothing, and for a value of type `Empty`, which is always
/// false. A declared type or function keeps its kind: its
/// class says whether it produces code.
fn value_kind<'r>(
    ctx: &mut Ctx<'_, 'r>,
    ty: TermId,
    kind: GlobalKind,
    loc: Loc,
) -> Elab<'r, GlobalKind> {
    let value = ctx.eval(ty)?;
    let forced = ctx.force(&value)?;
    if matches!(forced, Value::Sort(..) | Value::Pi(..)) {
        return Ok(kind);
    }
    // A declared value of type `Empty` is always false, and the checker
    // believes what a declaration assumes (`lang.md` 2.2). A declared
    // function whose result is `Empty` only says that its binders never
    // hold together.
    let empty = ctx
        .cx()
        .signature()
        .builtins()
        .type_con(Known::PreludeEmpty);
    if matches!(forced, Value::TypeCon(id, _) if Some(id) == empty) {
        return Err(ElabError::of(
            Diagnostic::new(
                codes::TOP_LEVEL_VALUE_OF_CLASS_ONE,
                loc,
                "a declared value of type `Empty` is a value from nothing, and it is always false: declare a function whose result is `Empty`, whose binders never hold together",
            )
            .with_data("type", Data::str("Empty")),
        ));
    }
    match roles::class_here(ctx, &value)? {
        class @ (Class4::One | Class4::Tracked) => Err(value_used_once(ctx, &value, class, loc)),
        Class4::Zero => Ok(kind),
        // A declared value in the program is an address, which the linker
        // gives: any other would be a load from a symbol at each mention
        // (`lang.md` 2.2).
        Class4::Many | Class4::Unknown => {
            let reference = ctx.cx().signature().builtins().global(Known::MemoryRef);
            match &forced {
                Value::Rigid(Head::Global(former), _) if Some(*former) == reference => Ok(kind),
                _ => Err(value_from_a_symbol(ctx, &value, loc)),
            }
        }
    }
}

/// LUS2031: a declared value in the program whose type is no `Ref(T)`
/// (`lang.md` 2.2).
fn value_from_a_symbol<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>, loc: Loc) -> ElabError<'r> {
    let names = ctx.names();
    let text = ctx.show(ty, &names);
    ElabError::of(
        Diagnostic::new(
            codes::TOP_LEVEL_VALUE_OF_CLASS_ONE,
            loc,
            format!(
                "a declared value of `{text}` would be a load from a symbol at each mention: declare its address, a `Ref({text})`, and read it with `.deref`"
            ),
        )
        .with_data("type", Data::str(text)),
    )
}

/// LUS2031: a declared or top-level value of a class that is used once, `1`
/// or `tracked` (`lang.md` 2.2).
fn value_used_once<'r>(
    ctx: &mut Ctx<'_, 'r>,
    ty: &Value<'r>,
    class: Class4,
    loc: Loc,
) -> ElabError<'r> {
    let names = ctx.names();
    let text = ctx.show(ty, &names);
    let class = roles::class_text(class);
    ElabError::of(
        Diagnostic::new(
            codes::TOP_LEVEL_VALUE_OF_CLASS_ONE,
            loc,
            format!(
                "a top-level value of `{text}`, of class `{class}`, would be a fresh resource at each mention: write a function that gives it"
            ),
        )
        .with_data("type", Data::str(text)),
    )
}

/// Which of the two forms a statement is.
#[derive(Clone, Copy)]
enum Made {
    /// `extern`, `axiom`, or a forward declaration: a type and no body.
    Declared(ExprId, GlobalKind),
    /// `name [: T] = value;`.
    Defined(Option<ExprId>, ExprId),
}

/// An item that failed: its error is reported, or it is listed as not
/// checked, and it is absent when it left no type behind.
fn failed<'r>(
    run: &mut Elaboration<'_, 'r>,
    item: ItemRef,
    error: &ElabError<'r>,
    loc: lus_diag::span::Loc,
) {
    if run.ctx.global_of_item(item).is_none() {
        run.ctx.set_absent(item);
    }
    // An item that failed has had its one error already, so the passes over
    // the core say nothing more about it (`lang.md` section 8).
    run.failed.insert(item);
    // A part of an async function stopped by another part's error is not
    // listed: the error said it (`lang.md` 2.5 and section 8).
    if let ElabError::NotChecked(NotCheckedBecause::Item(other)) = error
        && crate::machine::same_machine(&run.ctx, item, *other)
    {
        return;
    }
    if let ElabError::NotChecked(because) = error {
        let name = item_name(run, item);
        // What is listed is the first name the definition mentions that has
        // no type (`lang.md` section 8).
        let because = match because {
            NotCheckedBecause::Item(other) => item_name(run, *other),
            NotCheckedBecause::Member { module, name } => format!(
                "{}.{}",
                run.ctx.session().name_of(*module),
                run.ctx.text(*name)
            ),
        };
        let module = run.ctx.module();
        run.not_checked.push(NotChecked {
            module,
            name,
            because,
        });
        return;
    }
    if let Some(diagnostic) = run.ctx.diagnostic(error, loc) {
        let diagnostic = crate::machine::explained(&run.ctx, item, diagnostic);
        run.diagnostics.push(diagnostic);
    }
}

/// The name of an item as the source writes it.
fn item_name<'r>(run: &Elaboration<'_, 'r>, item: ItemRef) -> String {
    let session = run.ctx.session();
    session
        .items(item.module)
        .get(item.index as usize)
        .map(|found| session.interner.get(found.name.sym).to_string())
        .unwrap_or_default()
}

/// `extern name: T;`, `axiom name: T;` and a forward declaration: the type is
/// checked to be a type, and the global has no body.
fn declare<'r>(
    ctx: &mut Ctx<'_, 'r>,
    item: ItemRef,
    name: Name,
    ty: ExprId,
    kind: GlobalKind,
) -> Elab<'r, ()> {
    // A forward declaration is a `Def` with no body yet; an `extern` is not.
    let is_extern = kind != GlobalKind::Def;
    if is_extern {
        bare_type(ctx, ty)?;
    }
    let loc = ctx.expr_loc(ty);
    let ty_written = ty;
    let ty = a_type(ctx, ty)?;
    // A type holds no `const` that runs, but one written there is still
    // refused or computed as it would be anywhere.
    crate::constant::settle(ctx, &mut Table::new())?;
    ctx.end_of_definition()?;
    check_classes(ctx)?;
    crate::constant::check_keys(ctx)?;
    let ty = zonked(ctx, ty)?;
    let kind = if is_extern {
        value_kind(ctx, ty, kind, loc)?
    } else {
        kind
    };
    let global = match ctx.global_of_item(item) {
        // A global the caller declared before the run keeps the type it was
        // given; the type the source writes is checked all the same.
        Some(global) => global,
        None => ctx.declare_item(item, name, ty, kind),
    };
    mark_checker_function(ctx, global, ty_written)?;
    mark_variadic(ctx, global, ty_written)?;
    note_builtin(ctx, Builtin::Global(global));
    // A declared value whose type is a `Ref(T)` has a `Device`
    // (`lang.md` 4.2). The ones declared before `Device` get theirs where
    // `device.lus` defines it.
    if is_extern {
        crate::devices::declare(ctx, global)?;
    }
    Ok(())
}

/// A function whose result is written `const U` runs in the checker at every
/// call (`lang.md` 2.15): its global says so, and a call of it is refused
/// until the checker's memory is built.
fn mark_checker_function<'r>(
    ctx: &mut Ctx<'_, 'r>,
    global: GlobalId,
    written: ExprId,
) -> Elab<'r, ()> {
    let runs = ctx
        .ast()
        .is_some_and(|ast| function::result_is_const(ast, written));
    if runs {
        ctx.cx_mut().signature_mut().set_runs_in_checker(global)?;
    }
    Ok(())
}

/// A declared C function written with `...` says after how many of its
/// binders it stands (`lang.md` 5). The parser takes `...` in the type of an
/// `extern` alone, so the type written is that function type. The checker
/// may add an implicit binder for a `_` in the type of one, so `...` is
/// placed before the first binder written after it, found by its name in the
/// type the checker made, or after every binder when none is written after
/// it; an implicit binder added for a binder after `...` stands before that
/// one and is erased.
fn mark_variadic<'r>(ctx: &mut Ctx<'_, 'r>, global: GlobalId, written: ExprId) -> Elab<'r, ()> {
    let written = ctx.ast().and_then(|ast| {
        let Expr::Function(id) = ast.expr(written) else {
            return None;
        };
        let data = ast.function(*id)?;
        let fixed = data.variadic?;
        let first_tail = ast.binders(data.params).get(fixed as usize);
        Some(first_tail.map(|binder| binder.name.sym))
    });
    let Some(first_tail) = written else {
        return Ok(());
    };
    let name = first_tail.map(|sym| ctx.name(sym));
    let cx = ctx.cx();
    let at = cx
        .signature()
        .global(global)
        .and_then(|decl| cx.store().term(decl.ty))
        .and_then(|ty| match ty {
            Term::Pi(binders, _, _) => cx.store().telescope(binders),
            _ => None,
        })
        .and_then(|binders| match name {
            Some(name) => binders.iter().position(|binder| binder.name == name),
            None => Some(binders.len()),
        });
    let Some(at) = at else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let fixed = u32::try_from(at).unwrap_or(u32::MAX);
    ctx.cx_mut().signature_mut().set_variadic(global, fixed)?;
    Ok(())
}

/// `name [: T] = value;`.
fn define<'r>(
    ctx: &mut Ctx<'_, 'r>,
    closed: &mut Table,
    attempt: &Attempt,
    declared: Option<ExprId>,
    value: ExprId,
) -> Elab<'r, ()> {
    let (item, name) = (attempt.item, attempt.name);
    // A forward declaration gave the global its type already, and inside its
    // own cycle its name is read as the self name (`lang.md` 2.2).
    // One that its own statement declared before is no forward declaration.
    let forward = ctx
        .global_of_item(item)
        .filter(|_| !ctx.over_own_declaration())
        .map(|_| attempt.sym);
    let mut expected = match ctx.global_of_item(item) {
        Some(global) => Some(crate::expr::global_type(ctx, global)?),
        None => None,
    };
    if expected.is_none()
        && let Some(written) = declared
    {
        let (ty, ghost) = definition_type(ctx, written)?;
        let global = ctx.declare_item(item, name, ty, GlobalKind::Def);
        if ghost {
            ctx.cx_mut().signature_mut().set_ghost(global)?;
        }
        ctx.set_definition_global(global);
        expected = Some(crate::expr::global_type(ctx, global)?);
        if has_unsolved_meta(ctx.cx(), ty).is_none() {
            declared_here(ctx)?;
        }
    } else if expected.is_some() {
        declared_here(ctx)?;
    }
    // A call that is the whole value may be the call of `memory.static`,
    // which stands here and nowhere else (`lang.md` 2.2).
    let site = matches!(ctx.expr(value), Expr::Call { .. }).then_some(value);
    let outside = ctx.set_static_site(site);
    let made = value_of_definition(ctx, value, expected.as_ref(), forward);
    let makes_a_cell = site.is_some() && ctx.set_static_site(outside).is_none();
    let (term, ty) = made?;
    // A `const` is run before the holes are decided: its unknown is one of
    // the definition's, and what it runs never reads a proof.
    let skipped = crate::constant::settle(ctx, closed)?;
    ctx.end_of_definition()?;
    check_classes(ctx)?;
    crate::constant::check_keys(ctx)?;
    let term = zonked(ctx, term)?;
    // What is handed on holds no unknown: one nothing solved is the error of
    // the hole it stands for (`lang.md` 3.1).
    if let Some(unknown) = has_unsolved_meta(ctx.cx(), term) {
        return Err(ElabError::Unsolved(unknown));
    }
    no_mention_of_main(ctx, term)?;
    // The call of `memory.static` is no body: the definition is a cell, a
    // name with a type, and a call the checker runs writes no `const`
    // (`lang.md` 2.15).
    if makes_a_cell {
        crate::statics::define(ctx, item, name, term, &ty)?;
        if let Some(global) = ctx.global_of_item(item) {
            zonk_global_ty(ctx, global)?;
        }
        return Ok(());
    }
    // A definition of class `0`, a `0 function` or a ghost constant among
    // them, has no runtime code, so nothing in it is a closed computation
    // (`lang.md` 2.15).
    let ghost = ctx
        .global_of_item(item)
        .is_some_and(|global| ctx.cx().signature().is_ghost(global));
    // The body of a function the checker runs is no code that runs: every
    // call in it is computed already, so none is asked a `const` (`lang.md`
    // 2.15).
    let checker_runs = declared.into_iter().chain([value]).any(|written| {
        ctx.ast()
            .is_some_and(|ast| function::result_is_const(ast, written))
    });
    if !ghost && !checker_runs && roles::class_here(ctx, &ty)? != Class4::Zero {
        crate::constant::closed_computations(ctx, closed, (term, value), &skipped)?;
        let loc = ctx.expr_loc(value);
        crate::constant::top_level_value(ctx, closed, term, loc)?;
    }
    let global = match ctx.global_of_item(item) {
        Some(global) => global,
        None => {
            // A definition with no declared type takes the type of its value.
            let ty = ctx.quote(&ty)?;
            let ty = zonked(ctx, ty)?;
            let global = ctx.declare_item(item, name, ty, GlobalKind::Def);
            ctx.set_definition_global(global);
            global
        }
    };
    // A `type` that names itself set the body of its global already, since
    // the roles of its constructors read the class through it.
    let has_body = ctx
        .cx()
        .signature()
        .global(global)
        .is_some_and(|decl| lus_core::watch::has_body(global, decl.body));
    if !has_body {
        ctx.cx_mut().signature_mut().set_global_body(global, term)?;
    }
    zonk_global_ty(ctx, global)?;
    // Every mention of a top-level name is its value, so a value of class
    // `1` there would be a resource from nothing (`lang.md` 2.2).
    let ty = crate::expr::global_type(ctx, global)?;
    let class = roles::class_here(ctx, &ty)?;
    if matches!(class, Class4::One | Class4::Tracked) {
        let loc = ctx.definition_loc();
        return Err(value_used_once(ctx, &ty, class, loc));
    }
    for written in declared.into_iter().chain([value]) {
        mark_checker_function(ctx, global, written)?;
    }
    note_builtin(ctx, Builtin::Global(global));
    Ok(())
}

/// Where the definition at hand has its global and its type: when only
/// declarations are made, the type is written with every solution in and
/// the definition stops there, as a forward declaration would
/// (`Ctx::stop_at_declaration`).
///
/// # Cost
///
/// Nothing when declarations are not made only; otherwise one zonk of the
/// global's type.
///
/// # Called by
///
/// [`define`], `crate::function::infer_function_of_class`.
pub(crate) fn declared_here<'r>(ctx: &mut Ctx<'_, 'r>) -> Elab<'r, ()> {
    if !ctx.declarations_only() {
        return Ok(());
    }
    let Some(definition) = ctx.definition().copied() else {
        return Ok(());
    };
    let Some(global) = ctx.global_of_item(definition.item) else {
        return Ok(());
    };
    zonk_global_ty(ctx, global)?;
    ctx.stop_at_declaration()
}

/// LUS2041: a mention of `main` in a value. Nothing names `main` but its
/// definition, itself included (`lang.md` 4.2): a call of it would give the
/// tokens it starts with a second time, and a name of it as a value could be
/// called. Every definition named `main` is the `main` of its program, as
/// the body of one holds those tokens by its name (`lang.md` 4.2).
fn no_mention_of_main<'r>(ctx: &mut Ctx<'_, 'r>, term: TermId) -> Elab<'r, ()> {
    let mut seen = BTreeSet::new();
    let mut todo = vec![term];
    while let Some(id) = todo.pop() {
        if !seen.insert(id) {
            continue;
        }
        let store = ctx.cx().store();
        let Some(node) = store.term(id) else {
            continue;
        };
        if let Term::Global(global) = node
            && ctx
                .cx()
                .signature()
                .global(global)
                .is_some_and(|decl| ctx.text_of(decl.name) == "main")
        {
            let loc = match store.origin(id) {
                Some(origin) if !origin.is_checker() => ctx.loc(origin),
                _ => ctx.definition_loc(),
            };
            return Err(ElabError::of(Diagnostic::new(
                codes::MAIN_IS_NAMED,
                loc,
                "nothing calls `main`, itself included, and nothing names it but its definition",
            )));
        }
        let children = lus_core::children::children(store, ctx.cx().signature(), node)?;
        todo.extend(children.iter().map(|child| child.term));
    }
    Ok(())
}

/// Checks by class every type the definition put where a sort with a class
/// is expected, an argument given to a binder of type `c Type` or any other
/// place, now that its holes are decided: `* Type` takes a type of class `*`,
/// `1 Type` one of class `1` or `*` or not known, `0 Type` one of class `0`
/// (`lang.md` 1.3). A mismatch is LUS2019.
fn check_classes<'r>(ctx: &mut Ctx<'_, 'r>) -> Elab<'r, ()> {
    for mut check in ctx.take_class_checks() {
        // The argument may have been an unknown where it was noted; it is
        // read again with every solution written in, under the variables of
        // that scope.
        let depth = Lvl(u32::try_from(check.types.len()).unwrap_or(u32::MAX));
        let env = Env::empty().extend(
            ctx.cx().region(),
            (0..depth.0).map(|level| Value::var(Lvl(level))),
        );
        let term = zonk(ctx.cx_mut(), depth, check.arg)?;
        let arg = ctx.eval_in(&env, term)?;
        // A `match` that does not reduce is checked branch by branch, and
        // the branch the sort does not hold is what is shown (rule 2 of
        // `lang.md` 1.3).
        let locals = Locals::Types(&check.types);
        let Some(misfit) = lus_core::class::misfit(ctx.cx(), locals, &arg, check.sort)? else {
            continue;
        };
        let branch = misfit.term.and_then(|term| ctx.cx().store().origin(term));
        if let Some(origin) = branch {
            check.loc = ctx.loc(origin);
        }
        let text = ctx.show_under(&misfit.ty, &check.names, &misfit.under);
        let found = roles::class_text(misfit.class);
        let wanted = check.sort.as_str();
        let message = match &check.marked {
            Some(binder) => marked_misfit(binder, &text, found),
            None => {
                format!("`{text}` is of class `{found}`, and a type of `{wanted} Type` stands here")
            }
        };
        return Err(ElabError::of(
            Diagnostic::new(codes::CLASS_ARGUMENT_DOES_NOT_FIT, check.loc, message)
                .with_data("argument", Data::str(text))
                .with_data("class", Data::str(found))
                .with_data("wanted", Data::str(wanted)),
        ));
    }
    Ok(())
}

/// What LUS2019 says of a binder written `1` whose type at a call is not in
/// the program (`lang.md` 1.2).
///
/// # Cost
///
/// Constant time: one format.
///
/// # Called by
///
/// `crate::call::note_class_checks`, [`crate::top::check_classes`].
pub(crate) fn marked_misfit(binder: &str, ty: &str, class: &str) -> String {
    format!(
        "`{binder}` is written `1`, so its type is in the program at each call, and here it is `{ty}`, of class `{class}`"
    )
}

/// Why LUS4025 stands (`lang.md` 4.8).
const NEVER_STORED: &str = "a mask, an open invariant or a `Blocking` is a binder or a result of a function, and nothing else";

/// LUS4025: a type that is kept mentions a `Mask` or an `Opened`, which are
/// binders and results of functions and nothing else (`lang.md` 4.8). `scope`
/// is the types and the names of the variables `ty` stands under, and `kept`
/// says where it is kept.
///
/// # Cost
///
/// One [`lus_core::depth::stored`] of the type: it forces the type once for each
/// lambda it is under and then makes one walk of its formation that stops at the
/// first `Mask` or `Opened`. Where it finds one, it prints the type twice with
/// [`Ctx::show_under`], which is linear in the size of the type.
///
/// # Called by
///
/// `crate::inductive::constructor`.
pub fn never_stored<'r>(
    ctx: &mut Ctx<'_, 'r>,
    scope: (&[Value<'r>], &[Name]),
    ty: &Value<'r>,
    loc: Loc,
    kept: &str,
) -> Elab<'r, ()> {
    let (types, names) = scope;
    let (cx, levels) = ctx.core_mut();
    let Some(found) = lus_core::depth::stored(cx, levels, Locals::Types(types), ty)? else {
        return Ok(());
    };
    let mention = ctx.show_under(&found.ty, names, &found.under);
    let whole = ctx.show_under(ty, names, &[]);
    let path: Vec<String> = found.path.iter().map(|name| ctx.text_of(*name)).collect();
    let mut diagnostic = Diagnostic::new(
        codes::MASK_OR_OPEN_INVARIANT_STORED,
        loc,
        match mention == whole {
            true => format!("`{whole}` is {kept}: {NEVER_STORED}"),
            false => {
                format!("`{whole}` is {kept}, and it mentions `{mention}`: {NEVER_STORED}")
            }
        },
    )
    .with_data("type", Data::str(whole))
    .with_data("mention", Data::str(mention))
    .with_data("where", Data::str(kept));
    if !path.is_empty() {
        diagnostic = diagnostic.with_data("path", Data::str(path.join(".")));
    }
    Err(ElabError::of(diagnostic))
}

/// Replaces every solved unknown in the declared type of a global. A hole in
/// a declared type (`x: Vec(_, n)`) is solved by the body, so a stored type
/// only holds what the definition settled.
fn zonk_global_ty<'r>(ctx: &mut Ctx<'_, 'r>, global: GlobalId) -> Elab<'r, ()> {
    let Some(ty) = ctx.cx().signature().global(global).map(|decl| decl.ty) else {
        return Ok(());
    };
    let zonked = zonked(ctx, ty)?;
    if zonked != ty {
        ctx.cx_mut().signature_mut().set_global_ty(global, zonked)?;
    }
    Ok(())
}

/// Replaces every solved unknown in what the type formers of this definition
/// store: their parameters and indices, and the fields and result indices of
/// each constructor. A field type that calls a function with an implicit
/// argument leaves a solved meta behind, and the checks that walk the stored
/// term afterward need it already solved.
///
/// Every type former the signature gained since the definition started is one
/// the definition declared, so a `type` inside a body is zonked as well.
fn zonk_new_types<'r>(ctx: &mut Ctx<'_, 'r>, first: u32) -> Elab<'r, ()> {
    let last = ctx.cx().signature().type_con_count();
    for index in first..last {
        zonk_type_con(ctx.cx_mut(), TypeConId::new(index))?;
    }
    Ok(())
}

/// The value of a definition is a statement, so an operator in it is bound in
/// front of it (`lang.md` 2.12). The declared type is not under that point:
/// it holds no statement, as `block.rs` leaves the declared type of a binding
/// outside.
///
/// With no declared type the type of the value is not known before the value
/// is elaborated, and a binding hoisted in front of it is written out with the
/// type of what follows it, so an unknown stands for that type and the value
/// settles it.
fn value_of_definition<'r>(
    ctx: &mut Ctx<'_, 'r>,
    value: ExprId,
    expected: Option<&Value<'r>>,
    forward: Option<Symbol>,
) -> Elab<'r, (TermId, Value<'r>)> {
    let goal = match expected {
        Some(expected) => Some(*expected),
        None if crate::hoist::has_operator(ctx, value) => {
            let origin = ctx.origin_of_expr(value);
            Some(ctx.fresh_type_meta(origin)?.1)
        }
        None => None,
    };
    let mut found: Option<Value> = None;
    let mut body = |ctx: &mut Ctx<'_, 'r>| {
        let (term, ty) = elaborate_value(ctx, value, expected, forward)?;
        if expected.is_none()
            && let Some(goal) = &goal
        {
            let origin = ctx.origin_of_expr(value);
            ctx.unify(origin, &ty, goal)?;
        }
        found = Some(ty);
        Ok(term)
    };
    // The value is a statement of its own: what its point binds in front is
    // bound by its retry (`lang.md` 2.2, 2.7).
    let term = crate::moves::statement(ctx, goal.as_ref(), &mut |ctx| {
        crate::hoist::point(ctx, &[value], None, goal.as_ref(), &mut body)
    })?;
    let Some(ty) = found else {
        return Err(ElabError::Core(lus_core::error::CoreError::BadId));
    };
    Ok((term, ty))
}

/// The value of a definition. A `function` that is the whole value takes the
/// definition itself as its self name. `forward` is the name of a definition
/// that a forward declaration put in scope before it.
fn elaborate_value<'r>(
    ctx: &mut Ctx<'_, 'r>,
    value: ExprId,
    expected: Option<&Value<'r>>,
    forward: Option<Symbol>,
) -> Elab<'r, (TermId, Value<'r>)> {
    let function = match ctx.expr(value) {
        Expr::Function(id) => Some((id, PiClass::Computed)),
        Expr::Marked {
            mark: mark @ (Mark::Zero | Mark::Tracked),
            inner,
        } => match ctx.expr(inner) {
            Expr::Function(id) if mark == Mark::Zero => Some((id, PiClass::Zero)),
            Expr::Function(id) => Some((id, PiClass::Tracked)),
            _ => None,
        },
        _ => None,
    };
    if let Some((id, class)) = function {
        // One whose recursion the structural check refused takes a fuel the
        // checker makes, and a call of its forward-declared name inside it is
        // a call of that fuelled function (`lang.md` 2.2 and 2.14).
        let fuelled =
            ctx.is_fuelled(value) && ctx.function(id).is_some_and(|data| data.body.is_some());
        let (term, ty) = match fuelled {
            true => crate::loops::function_with_fuel_named(ctx, value, id, false, class, forward)?,
            false => function::infer_function_of_class(ctx, value, id, SelfAs::Definition, class)?,
        };
        if let Some(expected) = expected {
            let origin = ctx.origin_of_expr(value);
            ctx.unify(origin, &ty, expected)?;
        }
        return Ok((term, ty));
    }
    match expected {
        Some(expected) => {
            let term = check(ctx, value, expected)?;
            Ok((term, *expected))
        }
        None => infer(ctx, value),
    }
}

/// The declared type of a top-level definition, and whether it is written
/// `0` (`lang.md` 1.2): `1` makes a value of class `1`, which the top level
/// has none of (LUS2031, `lang.md` 2.2), and `0` makes a ghost constant,
/// erased, with no place in code.
fn definition_type<'r>(ctx: &mut Ctx<'_, 'r>, written: ExprId) -> Elab<'r, (TermId, bool)> {
    let (ty, mark) = function::binding_type(ctx, written)?;
    match mark {
        Written::None => Ok((ty, false)),
        Written::Once => {
            let value = ctx.eval(ty)?;
            let loc = ctx.definition_loc();
            Err(value_used_once(ctx, &value, Class4::One, loc))
        }
        Written::Tracked => {
            let value = ctx.eval(ty)?;
            let loc = ctx.definition_loc();
            Err(value_used_once(ctx, &value, Class4::Tracked, loc))
        }
        Written::Ghost => Ok((ty, true)),
    }
}

/// An expression that has to be a type: its own type is `Type` at a level of
/// its own.
fn a_type<'r>(ctx: &mut Ctx<'_, 'r>, ty: ExprId) -> Elab<'r, TermId> {
    let level = ctx.fresh_level();
    let was = ctx.set_position(Position::Erased);
    let made = check(ctx, ty, &Value::Sort(level, SortClass::Any));
    ctx.set_position(was);
    made
}

/// A term with every solved unknown replaced by its solution.
fn zonked<'r>(ctx: &mut Ctx<'_, 'r>, term: TermId) -> Elab<'r, TermId> {
    let depth = ctx.depth();
    Ok(zonk(ctx.cx_mut(), depth, term)?)
}

/// Declares the `Mask` of the first thread, `Mask(invariant.first, .Top)`,
/// once the library has declared `first`, `Top` and `Mask`. No name of a
/// program reaches it: it is bound around the body of `main`, and nowhere
/// else (`lang.md` 4.2 and 4.8). It is a token, so nothing of it is in the
/// program.
fn declare_first_root<'r>(ctx: &mut Ctx<'_, 'r>, mask: GlobalId) {
    let builtins = ctx.cx().signature().builtins();
    let (Some(first), Some(top)) = (
        builtins.global(Known::InvariantFirst),
        builtins.ctor(Known::InvariantBoundCtorTop),
    ) else {
        return;
    };
    let origin = Origin::CHECKER;
    let former = ctx.add(Term::Global(mask), origin);
    let thread = ctx.add(Term::Global(first), origin);
    let top = ctx.add(Term::Ctor(top), origin);
    let range = ctx.cx_mut().store_mut().add_terms(&[thread, top]);
    let ty = ctx.add(Term::App(former, range), origin);
    let name = ctx.made_name("Mask(invariant.first, .Top)");
    let global = ctx.declare_global(
        None,
        GlobalDecl {
            name,
            ty,
            body: None,
            unfold: Unfold::Transparent,
            kind: GlobalKind::Extern,
        },
    );
    ctx.cx_mut().signature_mut().builtins_mut().first_root = Some(global);
}

/// Declares the `Blocking` of the first thread once the library has
/// declared `Blocking`. As the `Mask` above, no name of a program reaches
/// it: it is bound around the body of `main`, and nowhere else (`lang.md`
/// 4.2).
///
/// # Cost
///
/// Two terms and one global, once per run.
///
/// # Called by
///
/// [`note_known`].
fn declare_first_blocking<'r>(ctx: &mut Ctx<'_, 'r>, blocking: GlobalId) {
    let ty = ctx.add(Term::Global(blocking), Origin::CHECKER);
    let name = ctx.made_name("Blocking");
    let global = ctx.declare_global(
        None,
        GlobalDecl {
            name,
            ty,
            body: None,
            unfold: Unfold::Transparent,
            kind: GlobalKind::Extern,
        },
    );
    ctx.cx_mut().signature_mut().builtins_mut().first_blocking = Some(global);
}

/// What the checker knows by name (`lang.md` 2.11).
pub enum Builtin {
    /// A definition, an `extern` or an `axiom`.
    Global(GlobalId),
    /// An inductive type.
    Type(TypeConId),
    /// A constructor.
    Ctor(CtorId),
}

/// Says to the signature which name of the table of the library the
/// definition being elaborated is, when it is one: a name of the file of
/// `std/` the table gives, and of no other file (`lang.md` 2.9 and 2.11).
/// Gives the name of the table when it was one.
///
/// # Cost
///
/// One lookup of the name in the table of the library, logarithmic in the table,
/// and one [`note_known`] when the name is there. Nothing for a definition that
/// is not in a file of `std/`.
///
/// # Called by
///
/// [`crate::top::declare`], [`crate::top::define`],
/// `crate::inductive::builtins`.
pub fn note_builtin<'r>(ctx: &mut Ctx<'_, 'r>, what: Builtin) -> Option<Known> {
    let definition = ctx.definition().copied()?;
    let known = {
        let module = ctx.session().name_of(ctx.module());
        let path = module.strip_prefix("std.")?;
        Known::of(path, ctx.text(definition.sym))?
    };
    let found = match what {
        Builtin::Global(id) => Found::Global(id),
        Builtin::Type(id) => Found::Type(id),
        Builtin::Ctor(id) => Found::Ctor(id),
    };
    note_known(ctx, known, found).then_some(known)
}

/// Says to the signature that the library declared `known` as `found`, and
/// notes what the elaborator reads of it beside the builtins. False, and
/// nothing is noted, when `found` is not of the kind the table gives.
///
/// # Cost
///
/// One write to the table of builtins, and for a name of the library that says
/// more, a constant number of writes to the signature. A name of the `machine`
/// file also makes a few decided holes and terms for its equations
/// (`lang.md` 2.15), as many as the extern has parts of its result.
///
/// # Called by
///
/// [`note_builtin`], `crate::inductive::builtins`.
pub fn note_known<'r>(ctx: &mut Ctx<'_, 'r>, known: Known, found: Found) -> bool {
    let of_its_kind = matches!(
        (known.kind(), found),
        (Kind::Global, Found::Global(_))
            | (Kind::Type, Found::Type(_))
            | (Kind::Ctor(_), Found::Ctor(_))
    );
    if !of_its_kind {
        return false;
    }
    ctx.cx_mut()
        .signature_mut()
        .builtins_mut()
        .set(known, found);
    let Found::Global(id) = found else {
        return true;
    };
    // The facts of the library that speak of a token that is gone or
    // shared, which the search reads (`lang.md` 4.6).
    if known.is_read_fact() {
        ctx.note_read_fact(id);
    }
    // The declared types that `Objective` answers by name and not by their
    // class (`lang.md` 3.8).
    if let Some(answer) = known.objective() {
        ctx.cx_mut().signature_mut().set_objective(id, answer);
    }
    if known == Known::InvariantMask {
        declare_first_root(ctx, id);
    }
    if known == Known::EffectsBlocking {
        declare_first_blocking(ctx, id);
    }
    // A failure here leaves the proofs unset, and then the rules that need
    // them do not fire: the call stays stuck, as with no equation.
    let _ = note_equations(ctx, known, id);
    true
}

/// The decided holes the equations of `lang.md` 2.15 give their proofs by:
/// for `lt` the proposition of the `Dec` and its negation, for `eq` the
/// negation, and for each checked form the refutation its `.Error` carries.
/// Each goal is the extern's own parameters over that part of its result
/// type, so it is read off the declaration and never written twice.
fn note_equations<'r>(ctx: &mut Ctx<'_, 'r>, known: Known, id: GlobalId) -> Elab<'r, ()> {
    if known.module() != "machine" {
        return Ok(());
    }
    use lus_core::term::{DecidedData, Range, Term};
    let not = ctx.cx().signature().builtins().global(Known::PreludeNot);
    let Some(ty) = ctx.cx().signature().global(id).map(|decl| decl.ty) else {
        return Ok(());
    };
    let Some(Term::Pi(telescope, result, _)) = ctx.cx().store().term(ty) else {
        return Ok(());
    };
    let Some(Term::App(_, parts)) = ctx.cx().store().term(result) else {
        return Ok(());
    };
    let parts = ctx.cx().store().terms(parts).to_vec();
    let origin = lus_core::ids::Origin::CHECKER;
    let negated = |ctx: &mut Ctx<'_, 'r>, body: TermId| -> Option<TermId> {
        let not = not?;
        let store = ctx.cx_mut().store_mut();
        let head = store.add(Term::Global(not), origin);
        let args = store.add_terms(&[body]);
        Some(store.add(Term::App(head, args), origin))
    };
    let decided = |ctx: &mut Ctx<'_, 'r>, goal: TermId| {
        ctx.cx_mut().store_mut().add_decided(DecidedData {
            goal,
            hypotheses: Range::empty(),
            certificate: None,
        })
    };
    let pi = |ctx: &mut Ctx<'_, 'r>, body: TermId| {
        ctx.cx_mut()
            .store_mut()
            .add(Term::Pi(telescope, body, PiClass::Computed), origin)
    };
    match (known, parts.as_slice()) {
        (Known::MachineLt, [proposition]) => {
            let held = pi(ctx, *proposition);
            let yes = decided(ctx, held);
            let no = match negated(ctx, *proposition) {
                Some(body) => {
                    let refuted = pi(ctx, body);
                    Some(decided(ctx, refuted))
                }
                None => None,
            };
            let equations = &mut ctx.cx_mut().signature_mut().builtins_mut().equations;
            equations.lt_yes = Some(yes);
            equations.lt_no = no;
        }
        (Known::MachineEq, [proposition]) => {
            if let Some(body) = negated(ctx, *proposition) {
                let refuted = pi(ctx, body);
                let no = decided(ctx, refuted);
                ctx.cx_mut().signature_mut().builtins_mut().equations.eq_no = Some(no);
            }
        }
        (_, [_, reason]) => {
            // The refutation a checked form carries in its `.Error`.
            let checked = ctx.cx().signature().builtins().globals(Known::CHECKED);
            if let Some(form) = checked.iter().position(|slot| *slot == Some(id)) {
                let refuted = pi(ctx, *reason);
                let misses = decided(ctx, refuted);
                let equations = &mut ctx.cx_mut().signature_mut().builtins_mut().equations;
                if let Some(slot) = equations.misses.get_mut(form) {
                    *slot = Some(misses);
                }
            }
        }
        _ => {}
    }
    Ok(())
}

/// The item a top-level statement declares, when phase 1 kept it.
fn item_of(session: &Session, module: ModuleId, stmt: StmtId) -> Option<ItemRef> {
    let index = session
        .items(module)
        .iter()
        .position(|item| item.definition == stmt || item.declaration == Some(stmt))?;
    Some(ItemRef {
        module,
        index: u32::try_from(index).unwrap_or(u32::MAX),
    })
}

/// LUS2006: the universe levels of the run go around a cycle (`lang.md` 1.4).
/// The types the checker wrote in the bodies join the graph first: they are
/// types of the program as much as the ones the source wrote.
fn universe_cycle<'r>(run: &mut Elaboration<'_, 'r>) {
    let count = run.ctx.cx().signature().global_count();
    let globals: Vec<GlobalId> = (0..count).map(GlobalId::new).collect();
    let (cx, levels) = run.ctx.core_mut();
    // A body the checker cannot read here is one a pass over the core
    // reports.
    let _ = lus_core::check::written::check_group(cx, levels, &globals);
    let Err(cycle) = run.ctx.levels().check() else {
        return;
    };
    // The cycle is shown where it closes: at the definition checked last,
    // the program's own where the cycle goes through it, as the library is
    // checked first.
    let Some(first) = cycle
        .edges()
        .iter()
        .filter(|edge| !edge.origin.is_checker())
        .max_by_key(|edge| edge.origin.0)
        .or(cycle.edges().first())
        .copied()
    else {
        return;
    };
    let mut names: Vec<String> = Vec::new();
    let mut notes: Vec<(lus_diag::span::Loc, String)> = Vec::new();
    for edge in cycle.edges() {
        let name = match run.ctx.definition_of_origin(edge.origin) {
            Some(definition) => run.ctx.text(definition.sym).to_string(),
            None => String::new(),
        };
        let loc = run.ctx.loc(edge.origin);
        let step = if edge.strict {
            format!("`{name}` needs a level above this one")
        } else {
            format!("`{name}` needs a level at least this high")
        };
        if !name.is_empty() && !names.contains(&name) {
            names.push(name);
        }
        notes.push((loc, step));
    }
    let loc = run.ctx.loc(first.origin);
    let mut diagnostic = Diagnostic::new(
        codes::UNIVERSE_CYCLE,
        loc,
        "the universe levels of these definitions need each other around a cycle",
    )
    .with_data(
        "definitions",
        Data::List(names.into_iter().map(Data::Str).collect()),
    );
    for (at, message) in notes {
        diagnostic = diagnostic.with_note(at, message);
    }
    run.diagnostics.push(diagnostic);
}
