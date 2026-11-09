//! The top level: every module in the order the module graph resolved them
//! in, every item in source order, and the errors of one run.
//!
//! Each item gives at most one error, the first one in it (`lang.md`
//! section 8). A definition that failed keeps its declared type, so the ones
//! that mention it are still checked; with no declared type it is absent, and
//! the ones that mention it are listed as not checked.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use lus_core::check::action::fill_actions;
use lus_core::check::closed::Table;
use lus_core::check::recursion::{self, Unproved};
use lus_core::class::{Class4, Locals};
use lus_core::region::Region;
use lus_core::value::{Env, Head, Value};
use lus_core::zonk::{has_unsolved_meta, zonk, zonk_type_con};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic, sort};
use lus_diag::span::Loc;
use lus_syntax::ast::{Expr, ExprId, MachinePart, Mark, Stmt, StmtId};
use lus_syntax::intern::Symbol;
use lus_term::check::CheckInfo;
use lus_term::error::CoreError;
use lus_term::ids::{CtorId, GlobalId, IdSet, Lvl, Name, Origin, TermId, TypeConId};
use lus_term::library::{Found, Kind, Known};
use lus_term::signature::{GlobalDecl, GlobalKind};
use lus_term::term::{PiClass, SortClass, Term, Unfold, Written};

use crate::cache::Cache;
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
    /// What never reduces, filled as `constant` and the rule of closed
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
    /// The blocks of the module being elaborated (`lang.md` 1.4).
    blocks: Blocks,
}

/// The blocks of one module (`lang.md` 1.4) as its statements are
/// elaborated: a block of more than one statement is closed at its last,
/// over the window its first opened.
#[derive(Default)]
struct Blocks {
    /// For each block of more than one statement, by its first item: the
    /// statement it begins at and the one it ends at, by their places.
    spans: BTreeMap<u32, (u32, u32)>,
    /// The blocks begun and not closed yet, by their first item, with what
    /// their statements made so far.
    open: BTreeMap<u32, crate::generalize::Block>,
    /// How many globals and formers the run had made where each open block
    /// began: what lies past the least of them is not handed on until the
    /// block closes, since it has no context yet (`lang.md` 1.4).
    begun: BTreeMap<u32, (u32, u32)>,
    /// The place of the statement being elaborated.
    at: u32,
}

impl Blocks {
    /// The blocks of `items`, the items of a module whose statements are
    /// `stmts`, in order.
    fn of(items: &[crate::items::Item], stmts: &[StmtId]) -> Blocks {
        let place: BTreeMap<StmtId, u32> = stmts
            .iter()
            .enumerate()
            .map(|(at, stmt)| (*stmt, u32::try_from(at).unwrap_or(u32::MAX)))
            .collect();
        let mut spans: BTreeMap<u32, (u32, u32)> = BTreeMap::new();
        for item in items {
            let first = item.in_scope_after;
            let last = place.get(&item.definition).copied().unwrap_or(first);
            let span = spans.entry(item.block).or_insert((first, last));
            *span = (span.0.min(first), span.1.max(last));
        }
        spans.retain(|_, (first, last)| first != last);
        Blocks {
            spans,
            open: BTreeMap::new(),
            begun: BTreeMap::new(),
            at: 0,
        }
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
            blocks: Blocks::default(),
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
            blocks: self.blocks,
        }
    }

    /// Says the fuels an item's statement ended with, for a statement taken
    /// whole from what an earlier run kept.
    pub(crate) fn set_item_fuels(&mut self, item: ItemRef, fuels: Vec<SourceExpr>) {
        if !fuels.is_empty() {
            self.fuels.0.insert(item, fuels);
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

    /// Writes the entries of the statements whose globals and type formers
    /// all lie below `upto`, which the passes went over.
    pub(crate) fn keep_passed(&mut self, upto: (u32, u32)) {
        crate::cache::keep_passed(&mut self.ctx, &self.check, upto);
    }

    /// What the passes over the core inferred. It is empty until they run.
    pub fn check_info(&self) -> &CheckInfo {
        &self.check
    }

    /// The recursions the run gave a fuel it made.
    pub fn fuels(&self) -> &Fuels {
        &self.fuels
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

    /// The context with the table of what may not end and never reduces.
    pub(crate) fn ctx_and_closed(&mut self) -> (&mut Ctx<'s, 'r>, &mut Table) {
        (&mut self.ctx, &mut self.closed)
    }

    /// The context, the table of what may not end and never reduces, and
    /// what the passes inferred: what the passes over the type formers of a
    /// piece check what they keep against.
    pub(crate) fn passing(&mut self) -> (&mut Ctx<'s, 'r>, &mut Table, &mut CheckInfo) {
        (&mut self.ctx, &mut self.closed, &mut self.check)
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
/// and then checks the levels of the whole run once and the `public` signatures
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
    elaborate_all(session, None, Fuels::default(), prepare, &mut |_, _, _| {})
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
    elaborate_all(session, None, Fuels::default(), prepare, left)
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
/// The run takes from and keeps into `cache` when it is given one; a run
/// given none checks everything and keeps nothing.
///
/// # Cost
///
/// As [`elaborate_with`], and `left` is called once for each statement and once
/// for each module, with the run so far; what `left` does is added to each. A
/// run made again from the start hands its first module again.
///
/// # Called by
///
/// The driver of the command line.
pub fn elaborate_each<'s>(
    session: &'s Session,
    cache: Option<Rc<Cache>>,
    left: &mut Left<'_, 's>,
) -> Elaboration<'s, 'static> {
    elaborate_all(
        session,
        cache.as_ref(),
        Fuels::default(),
        |ctx| ctx.compact_definitions(),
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
    elaborate_all(session, None, fuels.clone(), prepare, &mut |_, _, _| {})
}

/// The run itself. In a cycle of forward declarations a definition may call
/// a member that only its own body, later, shows to be an action (rule 6 of
/// `lang.md` 1.3). The run is then made again with that member an action
/// from its declaration on, so that the call is bound in front of its
/// statement as any call of an action is. Actions only grow, so this ends.
fn elaborate_all<'s>(
    session: &'s Session,
    cache: Option<&Rc<Cache>>,
    given: Fuels,
    prepare: impl Fn(&mut Ctx<'_, 'static>),
    left: &mut Left<'_, 's>,
) -> Elaboration<'s, 'static> {
    let mut given = given;
    let mut actions = BTreeSet::new();
    let mut cycles = crate::cycle_order::Cycles::default();
    loop {
        let mut run = elaborate_once(
            session,
            cache,
            (given, actions.clone(), cycles.clone()),
            &prepare,
            left,
        );
        // A cycle of forward declarations that no parameter proves is made
        // again twice: once to fill the table of its calls, once with the
        // fuel over the order the table gives (`lang.md` 2.14).
        let learned = run.ctx.cycles().clone();
        let again = match learned.found.is_empty() {
            false => {
                cycles.cycles.extend(learned.found);
                true
            }
            true => {
                cycles.tables.extend(learned.tables);
                cycles.solve()
            }
        };
        if again {
            given = run.fuels.clone();
            continue;
        }
        if run.late_actions.is_subset(&actions) {
            crate::cache::finish_run(&mut run.ctx, &run.check);
            crate::cache::report(&run);
            return run;
        }
        actions.extend(run.late_actions.iter().copied());
        given = run.fuels.clone();
    }
}

/// One run, with the forward declarations known to be actions.
fn elaborate_once<'s>(
    session: &'s Session,
    cache: Option<&Rc<Cache>>,
    (given, given_actions, cycles): (Fuels, BTreeSet<ItemRef>, crate::cycle_order::Cycles),
    prepare: &impl Fn(&mut Ctx<'_, 'static>),
    left: &mut Left<'_, 's>,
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
        blocks: Blocks::default(),
    };
    prepare(&mut run.ctx);
    // The lowest level is made first, so that every context and the kernel
    // read it as one (`lang.md` 1.4).
    let lowest = run.ctx.levels_mut().bottom();
    run.ctx.cx_mut().signature_mut().set_lowest(lowest);
    let known_cycles = !cycles.cycles.is_empty();
    *run.ctx.cycles_mut() = crate::cycle_order::Cycles {
        found: Vec::new(),
        fuelled: BTreeMap::new(),
        functions: BTreeMap::new(),
        ..cycles
    };
    // A run that reports its holes says what each hole is, which only
    // deciding it says: it takes nothing.
    if let Some(cache) = cache
        && !run.ctx.reports_holes()
    {
        run.ctx.use_cache(cache.clone());
    }
    // A run made again from fuels or actions an earlier attempt found does
    // not elaborate as a first one does: it keeps and takes no record of a
    // module.
    let first = run.given.0.is_empty() && run.given_actions.is_empty() && !known_cycles;
    crate::cache::begin_run(&mut run.ctx, first);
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
    in_own_region(&mut run, universe_cycle);
    found_cycles(&mut run);
    // A `public` signature names `public` things, which only the whole run can say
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
    run.ctx.set_module(module);
    let top = match run.ctx.session().module(module) {
        Some(found) => found.ast.top,
        None => return,
    };
    let stmts = run.ctx.stmt_list(top);
    run.blocks = Blocks::of(run.ctx.session().items(module), &stmts);
    for (at, stmt) in stmts.into_iter().enumerate() {
        let at = u32::try_from(at).unwrap_or(u32::MAX);
        run.ctx.set_statement(at);
        run.blocks.at = at;
        let Some(item) = item_of(run.ctx.session(), module, stmt) else {
            // A statement that phase 1 refused is no item, and it was
            // reported already.
            if lus_term::debug_on!("LUS_LEVEL_TRACE") {
                eprintln!("LUSNOITEM at={}", at);
            }
            continue;
        };
        in_own_region(run, |run| {
            let diagnostics = run.diagnostics.len();
            crate::cache::begin_statement(&mut run.ctx, item, stmt);
            let defined = run.definitions.len();
            // A block of more than one statement opens its window at its
            // first item; its statements are kept with it, not whole.
            let span = block_span(run, item);
            if let Some((block, (first, _))) = span
                && first <= at
                && !run.blocks.open.contains_key(&block)
            {
                let block_record = crate::generalize::Block {
                    window: crate::generalize::Window::open(&run.ctx),
                    globals: Vec::new(),
                    formers: Vec::new(),
                };
                run.blocks.open.insert(block, block_record);
                run.blocks.begun.insert(block, made_counts(&run.ctx));
            }
            let made_from = made_counts(&run.ctx);
            // A statement an earlier run kept whole, whose reads read the
            // same, is made again from what it left.
            let definition = statement_definition(&mut run.ctx, item, stmt);
            let taken = span.is_none() && crate::cache::take_whole(run, definition);
            if !taken {
                item_statement(run, item, stmt);
            }
            match span {
                Some((block, (_, last))) if last == at => {
                    run.blocks.open.remove(&block);
                    run.blocks.begun.remove(&block);
                }
                Some((block, _)) => {
                    let (globals, formers) = made_since(&run.ctx, item, made_from);
                    if let Some(open) = run.blocks.open.get_mut(&block) {
                        open.globals.extend(globals);
                        open.formers.extend(formers);
                    }
                }
                None => {}
            }
            let clean = run.diagnostics.len() == diagnostics && !run.failed.contains(&item);
            let fuels = run.fuels.0.get(&item).cloned().unwrap_or_default();
            let defined = run.definitions.len() > defined;
            let (ctx, closed) = run.ctx_and_closed();
            crate::cache::end_statement(ctx, closed, clean, &fuels, defined);
            let so_far = Declared {
                module,
                globals: (first.0, run.ctx.cx().signature().global_count()),
                type_cons: (first.1, run.ctx.cx().signature().type_con_count()),
            };
            // A statement of a block still open waits for the block.
            let so_far = match run.blocks.begun.values().min() {
                Some(&(globals, type_cons)) => Declared {
                    globals: (so_far.globals.0, so_far.globals.1.min(globals.max(so_far.globals.0))),
                    type_cons: (
                        so_far.type_cons.0,
                        so_far.type_cons.1.min(type_cons.max(so_far.type_cons.0)),
                    ),
                    ..so_far
                },
                None => so_far,
            };
            left(run, &so_far, false);
        });
    }
}

/// The block of `item` and its span, where it is a block of more than one
/// statement.
fn block_span(run: &Elaboration<'_, '_>, item: ItemRef) -> Option<(u32, (u32, u32))> {
    let block = run
        .ctx
        .session()
        .items(item.module)
        .get(item.index as usize)?
        .block;
    run.blocks.spans.get(&block).map(|span| (block, *span))
}

/// How many globals and formers the run made so far.
fn made_counts(ctx: &Ctx<'_, '_>) -> (u32, u32) {
    let signature = ctx.cx().signature();
    (signature.global_count(), signature.type_con_count())
}

/// The globals and the formers made since `from`, as [`made_counts`] gave
/// it, by the statement of `item`: each former with the global it is the
/// `type` of, where it is the `type` of `item`.
fn made_since(
    ctx: &Ctx<'_, '_>,
    item: ItemRef,
    (globals, formers): (u32, u32),
) -> (Vec<GlobalId>, Vec<(TypeConId, Option<GlobalId>)>) {
    let (globals_now, formers_now) = made_counts(ctx);
    let named = ctx.type_of_item(item);
    let global = ctx.global_of_item(item);
    let made_globals = (globals..globals_now).map(GlobalId::new).collect();
    let made_formers = (formers..formers_now)
        .map(TypeConId::new)
        .map(|id| (id, global.filter(|_| named == Some(id))))
        .collect();
    (made_globals, made_formers)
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
fn in_own_region<'s>(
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

/// The definition the statement `stmt` of `item` is, when it is one: an
/// `extern`, or a definition with a type or a value.
fn statement_definition(ctx: &mut Ctx<'_, '_>, item: ItemRef, stmt: StmtId) -> Option<Definition> {
    let name = match ctx.stmt(stmt) {
        Stmt::Extern { name, .. } => name,
        Stmt::Def {
            name,
            ty: Some(_),
            value: None,
            ..
        }
        | Stmt::Def {
            name,
            value: Some(_),
            ..
        } => name,
        _ => return None,
    };
    Some(Definition {
        item,
        sym: name.sym,
        name: ctx.name(name.sym),
        loc: ctx.loc_of_span(name.span),
        global: ctx.global_of_item(item),
    })
}

/// One top-level statement that declares an item.
fn item_statement<'r>(run: &mut Elaboration<'_, 'r>, item: ItemRef, stmt: StmtId) {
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
    let Some(definition) = statement_definition(&mut run.ctx, item, stmt) else {
        return;
    };
    let (text, loc, global) = (definition.name, definition.loc, definition.global);
    run.ctx.begin_definition(definition);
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
    let declaration = matches!(attempt.made, Made::Declared(_, GlobalKind::Def));
    let member = match crate::cycle_order::begin_member(&mut run.ctx, item, declaration) {
        Ok(member) => member,
        Err(error) => {
            failed(run, item, &error, loc);
            run.ctx.end_definition();
            return;
        }
    };
    run.ctx.set_member(member);
    let outcome = until_it_ends(run, &attempt);
    crate::cycle_order::end_member(&mut run.ctx, item);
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
    // The C symbol an `external` names after `=` (`lang.md` 2.2).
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
        if !misfits
            .iter()
            .any(lus_diag::diagnostic::Diagnostic::is_error)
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
    // A node of the program that the checker copies into the parts of an
    // async function is checked in each, and its spelling is said once.
    for spelled in run.ctx.take_spellings() {
        if !run.diagnostics.iter().any(|said| said.same_error(&spelled)) {
            run.diagnostics.push(spelled);
        }
    }
    run.ctx.forget_claims();
    run.ctx.end_definition();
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
        .filter(|(place, _)| *place != at)
        .map(|(_, defined)| defined.global)
        .collect();
    let signature = run.ctx.cx().signature();
    let mentioned = between.into_iter().any(|other| {
        signature
            .global(other)
            .and_then(|decl| {
                lus_term::read_set::body(other);
                decl.body()
            })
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
    let mut seen: IdSet<TermId> = IdSet::default();
    while let Some(at) = todo.pop() {
        if !seen.insert(at) {
            continue;
        }
        let Some(found) = store.term(at) else {
            continue;
        };
        if matches!(found, Term::Global(id, _) if id == global) {
            return true;
        }
        match store.flat_parts(found) {
            Some(parts) => todo.extend(parts),
            None => todo.extend(
                lus_term::children::children(store, ctx.cx().signature(), found)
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
/// a body is, so an `external` or a forward declaration goes through this too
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
    let given = run.given.0.get(&attempt.item).cloned().unwrap_or_default();
    let mut fuelled = given.clone();
    // An entry of an earlier run whose reads all hold starts the attempts
    // with the fuels it ended with, so the first attempt takes its body.
    if fuelled.is_empty()
        && let Some(preset) = crate::cache::fuels_to_try(&mut run.ctx, &mut run.closed)
    {
        fuelled = preset;
    }
    let outcome = attempts(run, attempt, &mut fuelled, &given);
    run.ctx.set_fuelled(&[]);
    run.ctx.clear_orders();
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
    given: &[SourceExpr],
) -> Elab<'r, ()> {
    // An error that most often rides on a move that succeeds is built
    // short, and a statement that fails after one was built is elaborated
    // again in full, so the error it reports says all it can.
    let was = run.ctx.set_errors_in_full(false);
    let outcome = attempts_short(run, attempt, fuelled, given);
    run.ctx.set_errors_in_full(was);
    outcome
}

/// [`attempts`], with the errors built short until one fails.
fn attempts_short<'r>(
    run: &mut Elaboration<'_, 'r>,
    attempt: &Attempt,
    fuelled: &mut Vec<SourceExpr>,
    given: &[SourceExpr],
) -> Elab<'r, ()> {
    // Nothing of the statement is made yet, so going back here leaves no
    // trace of an attempt.
    let mut start = run.ctx.checkpoint();
    loop {
        let short = run.ctx.errors_short();
        run.ctx.set_fuelled(fuelled);
        if let Some(member) = run.ctx.member_mut() {
            member.start_attempt();
        }
        let first_term = run.ctx.cx().store().term_count();
        let first_global = GlobalId::new(run.ctx.cx().signature().global_count());
        run.ctx.forget_lifted_from(first_global);
        run.ctx.levels_mut().begin_statement();
        let window = crate::generalize::Window::open(&run.ctx);
        let made_from = made_counts(&run.ctx);
        let outcome = once(run, attempt);
        // The search found an order of measures where no one measure goes
        // down: the statement is elaborated again with a fuel over the
        // order (`lang.md` 2.14).
        if run.ctx.take_new_order() {
            run.ctx.rewind(start);
            run.rewinds = run.rewinds.saturating_add(1);
            run.closed.clear();
            start = run.ctx.checkpoint();
            continue;
        }
        // The fuels an entry gave were not those of a body that holds: the
        // attempts start again from the fuels given, as with no entry.
        if crate::cache::fuels_were_wrong(&mut run.ctx) {
            run.ctx.rewind(start);
            run.closed.clear();
            start = run.ctx.checkpoint();
            fuelled.clear();
            fuelled.extend_from_slice(given);
            continue;
        }
        let wanted = match &outcome {
            Ok(()) => unproved(&mut run.ctx, attempt, fuelled, first_global),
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
        if lus_term::debug_on!("LUS_LEVEL_TRACE")
            && let Some((block, span)) = block_span(run, attempt.item)
            && span.1 == run.blocks.at
        {
            eprintln!(
                "LUSBLOCKEND {} {:?} wanted={} ok={}",
                block,
                span,
                wanted.len(),
                outcome.is_ok()
            );
        }
        // The globals of a block share the context of its levels, read
        // when its last statement ends (`lang.md` 1.4).
        if wanted.is_empty() && outcome.is_ok() {
            let (globals, formers) = made_since(&run.ctx, attempt.item, made_from);
            let block = match block_span(run, attempt.item) {
                Some((block, (_, last))) if last == run.blocks.at => {
                    Some(match run.blocks.open.get(&block) {
                        Some(open) => crate::generalize::Block {
                            window: open.window,
                            globals: open.globals.iter().copied().chain(globals).collect(),
                            formers: open.formers.iter().copied().chain(formers).collect(),
                        },
                        // A block whose first statement made no item closes
                        // over its last alone.
                        None => crate::generalize::Block {
                            window,
                            globals,
                            formers,
                        },
                    })
                }
                // A statement of a block that ends later is closed with it.
                Some((block, span)) => {
                    if lus_term::debug_on!("LUS_LEVEL_TRACE") {
                        eprintln!("LUSBLOCKWAIT {} {:?} at={}", block, span, run.blocks.at);
                    }
                    None
                }
                None => Some(crate::generalize::Block {
                    window,
                    globals,
                    formers,
                }),
            };
            if let Some(block) = block {
                let closed = crate::generalize::close(&mut run.ctx, &block);
                if lus_term::debug_on!("LUS_LEVEL_TRACE") && block.globals.len() > 20 {
                    eprintln!(
                        "LUSCLOSE globals={} ok={}",
                        block.globals.len(),
                        closed.is_ok()
                    );
                }
                closed?;
            }
        }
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
    // The type and the value the item writes are its own: a result `constant U`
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
    // The ranks are what the passes write when they ask the cycle as a whole;
    // the answer here is read before that, and its ranks go.
    fill_actions(run.ctx.cx_mut(), &mut CheckInfo::default(), &[global])?;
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
    first_global: GlobalId,
) -> Vec<SourceExpr> {
    if !can_fuel(ctx) {
        return Vec::new();
    }
    let Some(global) = ctx.global_of_item(attempt.item) else {
        return Vec::new();
    };
    // A local function the statement made a definition is asked alone, and
    // a recursion of it it does not prove is a fuel at its expression
    // (`lang.md` 2.14 and 2.15).
    let lifted = ctx.lifted_from(first_global);
    let mut found = Vec::new();
    for one in std::iter::once(global).chain(lifted.iter().map(|(global, _)| *global)) {
        let (cx, levels) = ctx.core_mut();
        match recursion::unproved(cx, levels, &[one]) {
            Ok(more) => found.extend(more),
            Err(_) if one != global => {}
            Err(_) => return Vec::new(),
        }
    }
    let mut wanted = Vec::new();
    for one in found {
        let site = match (one, attempt.made) {
            (Unproved::Global(own), _) if own != global => lifted
                .iter()
                .find(|(lifted, _)| *lifted == own)
                .map(|(_, value)| ctx.written(*value)),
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

/// A fuel is built from `Natural`, `NaturalLess`, `Accessible` and `every_natural_is_accessible` of the prelude
/// (`lang.md` 2.8). A run whose prelude has not got them makes none, and the
/// structural check reports what it refused.
fn can_fuel<'r>(ctx: &Ctx<'_, 'r>) -> bool {
    let builtins = ctx.cx().signature().builtins();
    builtins.type_con(Known::PreludeNatural).is_some()
        && builtins.global(Known::PreludeNaturalLess).is_some()
        && builtins.type_con(Known::PreludeAccessible).is_some()
        && builtins.ctor(Known::PreludeAccessibleAccessible).is_some()
        && builtins
            .global(Known::PreludeEveryNaturalIsAccessible)
            .is_some()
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
                    "declare the class: `ghost Type`, `linear Type`, `tracked Type` or `free Type`",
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
/// a ghost constant for `ghost`, a symbol for `free`, and LUS2031 for `linear`, a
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
    if matches!(forced, Value::TypeCon(id, ..) if Some(id) == empty) {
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
            let reference = ctx.cx().signature().builtins().global(Known::MemoryPointer);
            match &forced {
                Value::Rigid(Head::Global(former, ..), _) if Some(*former) == reference => Ok(kind),
                _ => Err(value_from_a_symbol(ctx, &value, loc)),
            }
        }
    }
}

/// LUS2031: a declared value in the program whose type is no `Pointer(T)`
/// (`lang.md` 2.2).
fn value_from_a_symbol<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>, loc: Loc) -> ElabError<'r> {
    let names = ctx.names();
    let text = ctx.show(ty, &names);
    ElabError::of(
        Diagnostic::new(
            codes::TOP_LEVEL_VALUE_OF_CLASS_ONE,
            loc,
            format!(
                "a declared value of `{text}` would be a load from a symbol at each mention: declare its address, a `Pointer({text})`, and read it with `.dereference`"
            ),
        )
        .with_data("type", Data::str(text)),
    )
}

/// LUS2031: a declared or top-level value of a class that is used once, `linear`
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
    /// `external`, `axiom`, or a forward declaration: a type and no body.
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

/// `external name: T;`, `axiom name: T;` and a forward declaration: the type is
/// checked to be a type, and the global has no body.
fn declare<'r>(
    ctx: &mut Ctx<'_, 'r>,
    item: ItemRef,
    name: Name,
    ty: ExprId,
    kind: GlobalKind,
) -> Elab<'r, ()> {
    // A forward declaration is a `Def` with no body yet; an `external` is not.
    let is_extern = kind != GlobalKind::Def;
    if is_extern {
        bare_type(ctx, ty)?;
    }
    let loc = ctx.expr_loc(ty);
    let ty_written = ty;
    let ty = a_type(ctx, ty)?;
    // A type holds no `constant` that runs, but one written there is still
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
        None => ctx.declare_item(item, name, ty, kind)?,
    };
    mark_checker_function(ctx, global, ty_written)?;
    mark_variadic(ctx, global, ty_written)?;
    if note_builtin(ctx, Builtin::Global(global)) == Some(Known::InvariantInvariant) {
        let origin = ctx.origin_of_expr(ty_written);
        content_at_the_bottom(ctx, ty, origin)?;
    }
    // A declared value whose type is a `Pointer(T)` has a `Device`
    // (`lang.md` 4.2). The ones declared before `Device` get theirs where
    // `device.lus` defines it.
    if is_extern {
        crate::devices::declare(ctx, global)?;
    }
    Ok(())
}

/// Puts the content `P` of `Invariant`, the sort of its second binder, at the
/// lowest level (`lang.md` 1.4, 4.8). The constraint is made in the statement
/// of `Invariant`, so its scheme holds it and every mention keeps `P` there.
fn content_at_the_bottom<'r>(ctx: &mut Ctx<'_, 'r>, ty: TermId, origin: Origin) -> Elab<'r, ()> {
    let store = ctx.cx().store();
    let Some(Term::Pi(telescope, _, _)) = store.term(ty) else {
        return Ok(());
    };
    let content = store
        .telescope(telescope)
        .and_then(|binders| binders.get(1))
        .and_then(|binder| store.term(binder.ty));
    let Some(Term::Sort(level, _)) = content else {
        return Ok(());
    };
    let bottom = ctx.levels_mut().bottom();
    ctx.level_le(level, bottom, origin)
}

/// A function whose result is written `constant U` runs in the checker at every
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
/// `external` alone, so the type written is that function type. The checker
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
    let forward = ctx.global_of_item(item).map(|_| attempt.sym);
    let mut expected = match ctx.global_of_item(item) {
        Some(global) => Some(crate::expr::global_type(ctx, global)?),
        None => None,
    };
    if expected.is_none()
        && let Some(written) = declared
    {
        let (ty, ghost) = definition_type(ctx, written)?;
        let global = ctx.declare_item(item, name, ty, GlobalKind::Def)?;
        if ghost {
            ctx.cx_mut().signature_mut().set_ghost(global)?;
        }
        ctx.set_definition_global(global);
        expected = Some(crate::expr::global_type(ctx, global)?);
    }
    // A body an earlier run made, where nothing it read has changed, is
    // taken in place of elaborating the value again.
    let declared_global = ctx.global_of_item(item);
    if let Some(loaded) = crate::cache::before_body(ctx, closed, item, name, declared_global) {
        ctx.cx_mut()
            .signature_mut()
            .set_global_body(loaded.global, loaded.body)?;
        return finish_definition(ctx, loaded.global, declared, value);
    }
    // A call that is the whole value may be the call of `memory.static`,
    // which stands here and nowhere else (`lang.md` 2.2).
    let site = matches!(ctx.expr(value), Expr::Call { .. }).then_some(value);
    let outside = ctx.set_static_site(site);
    let made = value_of_definition(ctx, value, expected.as_ref(), forward);
    let makes_a_cell = site.is_some() && ctx.set_static_site(outside).is_none();
    let (term, ty) = made?;
    // A `constant` is run before the holes are decided: its unknown is one of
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
    // name with a type, and a call the checker runs writes no `constant`
    // (`lang.md` 2.15).
    if makes_a_cell {
        crate::statics::define(ctx, item, name, term, &ty)?;
        if let Some(global) = ctx.global_of_item(item) {
            zonk_global_ty(ctx, global)?;
        }
        return Ok(());
    }
    // A definition of class `ghost`, a `ghost function` or a ghost constant among
    // them, has no runtime code, so nothing in it is a closed computation
    // (`lang.md` 2.15).
    let ghost = ctx
        .global_of_item(item)
        .is_some_and(|global| ctx.cx().signature().is_ghost(global));
    // The body of a function the checker runs is no code that runs: every
    // call in it is computed already, so none is asked a `constant` (`lang.md`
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
            let global = ctx.declare_item(item, name, ty, GlobalKind::Def)?;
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
        .is_some_and(|decl| decl.has_body());
    // A lemma that states `Computes` is a rule of computation where the rule
    // ends and is confluent, and holds once its body is set (`lang.md` 1.5).
    let origin = ctx.origin_of_expr(value);
    // A member of a cycle with a fuel calls its function with a fuel, which
    // its `Fix` becomes (`lang.md` 2.14).
    let term = crate::cycle_order::lifted_body(ctx, term)?;
    crate::rewrite::check(ctx, global, term, origin)?;
    if !has_body {
        ctx.cx_mut().signature_mut().set_global_body(global, term)?;
    }
    crate::cache::after_body(ctx, closed, global);
    finish_definition(ctx, global, declared, value)
}

/// The steps of a definition after its body: the type written out, the
/// class of a top-level name, the marks of a function the checker runs, and
/// the table of the library.
fn finish_definition<'r>(
    ctx: &mut Ctx<'_, 'r>,
    global: GlobalId,
    declared: Option<ExprId>,
    value: ExprId,
) -> Elab<'r, ()> {
    zonk_global_ty(ctx, global)?;
    // Every mention of a top-level name is its value, so a value of class
    // `linear` there would be a resource from nothing (`lang.md` 2.2).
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

/// LUS2041: a mention of `main` in a value. Nothing names `main` but its
/// definition, itself included (`lang.md` 4.2): a call of it would give the
/// tokens it starts with a second time, and a name of it as a value could be
/// called. Every definition named `main` is the `main` of its program, as
/// the body of one holds those tokens by its name (`lang.md` 4.2).
fn no_mention_of_main<'r>(ctx: &mut Ctx<'_, 'r>, term: TermId) -> Elab<'r, ()> {
    let mut seen: IdSet<TermId> = IdSet::default();
    let mut todo = vec![term];
    while let Some(id) = todo.pop() {
        if !seen.insert(id) {
            continue;
        }
        let store = ctx.cx().store();
        let Some(node) = store.term(id) else {
            continue;
        };
        if let Term::Global(global, ..) = node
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
        let children = lus_term::children::children(store, ctx.cx().signature(), node)?;
        todo.extend(children.iter().map(|child| child.term));
    }
    Ok(())
}

/// Checks by class every type the definition put where a sort with a class
/// is expected, an argument given to a binder of type `c Type` or any other
/// place, now that its holes are decided: `free Type` takes a type of class `free`,
/// `linear Type` one of class `linear` or `free` or not known, `ghost Type` one of class `ghost`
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

/// What LUS2019 says of a binder written `linear` whose type at a call is not in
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
        "`{binder}` is written `linear`, so its type is in the program at each call, and here it is `{ty}`, of class `{class}`"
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
/// a declared type (`x: ArrayList(_, n)`) is solved by the body, so a stored type
/// only holds what the definition settled.
fn zonk_global_ty<'r>(ctx: &mut Ctx<'_, 'r>, global: GlobalId) -> Elab<'r, ()> {
    let Some(ty) = ctx.cx().signature().global(global).map(|decl| decl.ty) else {
        return Ok(());
    };
    let zonked = zonked(ctx, ty)?;
    if zonked != ty {
        ctx.cx_mut().signature_mut().set_global_ty(global, zonked)?;
        // A type the body settled may end in a claim only now
        // (`lang.md` 1.5).
        let lemma = lus_core::class::lemma_by_type(ctx.cx(), zonked).unwrap_or(false);
        ctx.cx_mut().signature_mut().set_lemma(global, lemma)?;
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
        return Err(ElabError::Core(lus_term::error::CoreError::BadId));
    };
    Ok((term, ty))
}

/// The function a definition's value is, under the class written before it,
/// when the whole value is one.
pub(crate) fn function_of_value(
    ctx: &Ctx<'_, '_>,
    value: ExprId,
) -> Option<(lus_syntax::ast::FunctionId, PiClass)> {
    match ctx.expr(value) {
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
    }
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
    let function = function_of_value(ctx, value);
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
/// `ghost` (`lang.md` 1.2): `linear` makes a value of class `linear`, which the top level
/// has none of (LUS2031, `lang.md` 2.2), and `ghost` makes a ghost constant,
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
        builtins.ctor(Known::InvariantBoundTop),
    ) else {
        return;
    };
    let origin = Origin::CHECKER;
    let former = lus_core::make::add_global(ctx.cx_mut(), mask, origin);
    let thread = lus_core::make::add_global(ctx.cx_mut(), first, origin);
    let top = lus_core::make::add_ctor(ctx.cx_mut(), top, origin);
    let range = ctx.cx_mut().store_mut().add_terms(&[thread, top]);
    let ty = ctx.add(Term::App(former, range), origin);
    let name = ctx.made_name("Mask(invariant.first, .Top)");
    // A signature that does not know the global it made has no first root,
    // as one with no `Top`.
    let Ok(global) = ctx.declare_global(
        None,
        GlobalDecl::new(name, ty, None, Unfold::Transparent, GlobalKind::Extern),
    ) else {
        return;
    };
    ctx.cx_mut()
        .signature_mut()
        .builtins_mut()
        .set_first_root(Some(global));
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
    let ty = lus_core::make::add_global(ctx.cx_mut(), blocking, Origin::CHECKER);
    let name = ctx.made_name("Blocking");
    let Ok(global) = ctx.declare_global(
        None,
        GlobalDecl::new(name, ty, None, Unfold::Transparent, GlobalKind::Extern),
    ) else {
        return;
    };
    ctx.cx_mut()
        .signature_mut()
        .builtins_mut()
        .set_first_blocking(Some(global));
}

/// What the checker knows by name (`lang.md` 2.11).
pub enum Builtin {
    /// A definition, an `external` or an `axiom`.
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
/// more, a constant number of writes to the signature. A name of the `fixed_integers`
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
/// for `less`, `less_or_equal` and `not_equal` the proposition of the `Decision` and its negation,
/// for `equal` the negation, and for each checked form the refutation its `.Error` carries.
/// Of `floats.lus`, a comparison has both, and a test, whose claim is an
/// equation that `.Reflexivity` proves, the negation. Each goal is the extern's own
/// parameters over that part of its result type, so it is read off the
/// declaration and never written twice.
fn note_equations<'r>(ctx: &mut Ctx<'_, 'r>, known: Known, id: GlobalId) -> Elab<'r, ()> {
    if known.module() != "fixed_integers" && known.module() != "floats" {
        return Ok(());
    }
    use lus_term::term::{DecidedData, Range, Term};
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
    let origin = lus_term::ids::Origin::CHECKER;
    let negated = |ctx: &mut Ctx<'_, 'r>, body: TermId| -> Option<TermId> {
        let not = not?;
        let head = lus_core::make::add_global(ctx.cx_mut(), not, origin);
        let store = ctx.cx_mut().store_mut();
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
    let decided_float = lus_term::float::FloatOp::DECIDED
        .into_iter()
        .find(|op| op.known() == known);
    match (known, parts.as_slice()) {
        (_, [proposition]) if decided_float.is_some() => {
            let Some(op) = decided_float else {
                return Ok(());
            };
            let yes = match op.comparison() {
                Some(_) => {
                    let held = pi(ctx, *proposition);
                    Some(decided(ctx, held))
                }
                None => None,
            };
            let no = match negated(ctx, *proposition) {
                Some(body) => {
                    let refuted = pi(ctx, body);
                    Some(decided(ctx, refuted))
                }
                None => None,
            };
            let equations = ctx.cx_mut().signature_mut().builtins_mut().equations_mut();
            if let Some(slot) = op
                .comparison()
                .and_then(|at| equations.float_yes.get_mut(at))
            {
                *slot = yes;
            }
            if let Some(slot) = op.decided().and_then(|at| equations.float_no.get_mut(at)) {
                *slot = no;
            }
        }
        (
            Known::FixedIntegersDecideFixedIntegerLess
            | Known::FixedIntegersDecideFixedIntegerLessOrEqual
            | Known::FixedIntegersDecideFixedIntegerNotEqual,
            [proposition],
        ) => {
            let held = pi(ctx, *proposition);
            let yes = decided(ctx, held);
            let no = match negated(ctx, *proposition) {
                Some(body) => {
                    let refuted = pi(ctx, body);
                    Some(decided(ctx, refuted))
                }
                None => None,
            };
            let equations = ctx.cx_mut().signature_mut().builtins_mut().equations_mut();
            let (yes_slot, no_slot) = match known {
                Known::FixedIntegersDecideFixedIntegerLessOrEqual => {
                    (&mut equations.le_yes, &mut equations.le_no)
                }
                Known::FixedIntegersDecideFixedIntegerNotEqual => {
                    (&mut equations.ne_yes, &mut equations.ne_no)
                }
                _ => (&mut equations.lt_yes, &mut equations.lt_no),
            };
            *yes_slot = Some(yes);
            *no_slot = no;
        }
        (Known::FixedIntegersDecideFixedIntegerEqual, [proposition]) => {
            if let Some(body) = negated(ctx, *proposition) {
                let refuted = pi(ctx, body);
                let no = decided(ctx, refuted);
                ctx.cx_mut()
                    .signature_mut()
                    .builtins_mut()
                    .equations_mut()
                    .eq_no = Some(no);
            }
        }
        (_, [_, reason]) => {
            // The refutation a checked form carries in its `.Error`.
            let checked = ctx.cx().signature().builtins().globals(Known::CHECKED);
            if let Some(form) = checked.iter().position(|slot| *slot == Some(id)) {
                let refuted = pi(ctx, *reason);
                let misses = decided(ctx, refuted);
                let equations = ctx.cx_mut().signature_mut().builtins_mut().equations_mut();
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

/// The cycles of forward declarations of the run that no parameter proves
/// and that no run before knew (`lang.md` 2.14): each cycle the items read
/// off the text, of two members or more, all defined, whose recursion the
/// structural check refuses. The run after this one fills their tables.
fn found_cycles<'r>(run: &mut Elaboration<'_, 'r>) {
    let session = run.ctx.session();
    let mut groups: BTreeMap<(ModuleId, u32), Vec<ItemRef>> = BTreeMap::new();
    for module in session.modules() {
        if module.state != ModuleState::Ok {
            continue;
        }
        for (index, item) in session.items(module.id).iter().enumerate() {
            let Some(cycle) = item.cycle else {
                continue;
            };
            let index = u32::try_from(index).unwrap_or(u32::MAX);
            groups.entry((module.id, cycle)).or_default().push(ItemRef {
                module: module.id,
                index,
            });
        }
    }
    for members in groups.into_values() {
        if members.len() < 2
            || members
                .iter()
                .any(|item| run.ctx.cycles().cycle_of(*item).is_some())
        {
            continue;
        }
        let globals: Option<Vec<GlobalId>> = members
            .iter()
            .map(|item| run.ctx.global_of_item(*item))
            .collect();
        let Some(globals) = globals else {
            continue;
        };
        let defined = globals.iter().all(|global| {
            run.ctx
                .cx()
                .signature()
                .global(*global)
                .is_some_and(|decl| decl.body().is_some())
        });
        if !defined {
            continue;
        }
        // The text reads every name, a mention in a type too; the cycles of
        // recursion are those of the bodies, as the passes group them.
        let edges = crate::passes::global_edges(&run.ctx, &globals);
        for group in lus_core::components::components(globals.len(), &edges) {
            if group.len() < 2 {
                continue;
            }
            let cycle: Vec<GlobalId> = group
                .iter()
                .filter_map(|at| globals.get(*at).copied())
                .collect();
            let refused = {
                let (cx, levels) = run.ctx.core_mut();
                recursion::unproved(cx, levels, &cycle)
            };
            let refused = refused.is_ok_and(|found| {
                found
                    .iter()
                    .any(|one| matches!(one, Unproved::Global(global) if cycle.contains(global)))
            });
            if refused {
                let items = group
                    .iter()
                    .filter_map(|at| members.get(*at).copied())
                    .collect();
                run.ctx.cycles_mut().found.push(items);
            }
        }
    }
}

/// LUS2006: the universe levels of the run go around a cycle (`lang.md` 1.4).
/// The types the checker wrote in the bodies are types of the program as
/// much as the ones the source wrote: each statement put theirs in the graph
/// before its levels were named at their least
/// (`crate::generalize::close`).
fn universe_cycle<'r>(run: &mut Elaboration<'_, 'r>) {
    let Err(cycle) = run.ctx.levels().check() else {
        return;
    };
    if lus_term::debug_on!("LUS_LEVEL_TRACE") {
        for edge in cycle.edges() {
            eprintln!(
                "LUSCYCLE {} -> {} +{} origin={}",
                edge.from.index(),
                edge.to.index(),
                edge.steps,
                edge.origin.0
            );
        }
    }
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
        let step = if edge.steps > 0 {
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
