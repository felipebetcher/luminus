//! The items of a module elaborated ahead, in processes forked from the
//! run, and taken into the run in source order.
//!
//! A process is given a run of items, a batch, and the frontier: the
//! items before the batch that the run has not taken yet. It makes the
//! frontier's items as declarations only (`Ctx::set_declarations_only`),
//! each definition with its type and no body, as a forward declaration,
//! then the batch whole, and notes every read of what a declaration stands
//! for (`lus_core::watch`): the force of its body, whether it has one,
//! whether it is an action. What the batch made it builds in its slot of
//! shared memory (`crate::shared`): the store past the fork, cut back to
//! what the signature reaches, the names, strings, origins and levels it
//! added, and what each item left.
//!
//! The run takes the batches in order. A read is checked against what the
//! run holds now: a body forced, or an answer the run would not give, means
//! the item may differ from the one the run makes, and the run makes it
//! itself, with every item after it in the batch. An item that is no
//! definition written as a function or with a declared type, such as a
//! `type`, the run always makes itself. The rest it takes as the process
//! made them: their terms are written again into the run's store
//! (`Tail::term_into`), with each id of what the process made read as the
//! id the run gave the same thing.

use std::collections::VecDeque;

use lus_core::error::CoreError;
use lus_core::ids::{CtorId, GlobalId, LevelId, Name, Origin, StrId, TypeConId};
use lus_core::level::LevelEdge;
use lus_core::signature::{Compile, GlobalDecl};
use lus_core::store::{Remap, Tail};
use lus_core::term::{Form, Term};
use lus_core::watch::Read;
use lus_diag::diagnostic::Diagnostic;
use lus_syntax::ast::StmtId;

use crate::ctx::{Definition, SiteParts, SourceExpr};
use crate::items::ItemRef;
use crate::session::ModuleId;
use crate::top::{Declared, Elaboration, Left, NotChecked};

/// One statement of a module that is an item: its place among the
/// statements, the statement, the item.
pub(crate) type Item = (u32, StmtId, ItemRef);

/// How many of each id the run had handed out.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
struct Counts {
    globals: u32,
    type_cons: u32,
    ctors: u32,
    levels: u32,
    edges: u32,
    origins: u32,
    definitions: u32,
    names: u32,
    strings: u32,
}

impl Counts {
    fn of(run: &Elaboration) -> Counts {
        let ctx = run.ctx();
        let signature = ctx.cx().signature();
        Counts {
            globals: signature.global_count(),
            type_cons: signature.type_con_count(),
            ctors: signature.ctor_count(),
            levels: ctx.levels().level_count(),
            edges: ctx.levels().edge_count(),
            origins: ctx.origin_count(),
            definitions: ctx.definition_count(),
            names: ctx.name_count(),
            strings: u32::try_from(ctx.cx().store().mark().strings()).unwrap_or(u32::MAX),
        }
    }

    /// What was handed out from `self` to `after`, as one count each.
    fn made(self, after: Counts) -> [u32; 7] {
        [
            after.globals - self.globals,
            after.type_cons - self.type_cons,
            after.ctors - self.ctors,
            after.levels - self.levels,
            after.edges - self.edges,
            after.origins - self.origins,
            after.definitions - self.definitions,
        ]
    }
}

/// What the signature says of a global past its type and body.
#[derive(Clone, Copy, Debug)]
struct Flags {
    action: bool,
    ghost: bool,
    checker: bool,
    variadic: Option<u32>,
    compile: Compile,
}

/// What one item left in a process.
#[derive(Clone)]
struct Done {
    place: usize,
    /// It stopped at its declaration.
    declared: bool,
    before: Counts,
    after: Counts,
    global: Option<GlobalId>,
    decl: Option<GlobalDecl>,
    flags: Option<Flags>,
    definition: Option<Definition>,
    diagnostics: Vec<Diagnostic>,
    not_checked: Vec<NotChecked>,
    failed: bool,
    absent: bool,
    fuels: Option<Vec<SourceExpr>>,
    reads: Vec<Read>,
}

/// What a process made of its frontier and its batch.
#[derive(Clone)]
struct Batch {
    /// The run's counts where the process was forked.
    frontier: Counts,
    /// The store past the fork.
    tail: Tail,
    strings: Vec<Vec<u8>>,
    names: Vec<String>,
    origins: Vec<SiteParts>,
    edges: Vec<LevelEdge>,
    /// The frontier's items, then the batch's.
    items: Vec<Done>,
    /// Where the batch begins in `items`.
    first: usize,
    /// What the frontier read of the declarations before it, other than a
    /// body: it holds for the whole batch.
    reads: Vec<Read>,
    /// The time the process spent on its frontier, on its batch, and on
    /// building what it hands back, in milliseconds.
    spent: [f64; 3],
}

/// A process at work on a batch.
struct Flight {
    pid: i32,
    slot: usize,
    /// The first item of the batch, and one past its last.
    start: usize,
    end: usize,
}

/// The processes of a run, as the environment asks: `LUS_AHEAD` is how
/// many work at once, `LUS_AHEAD_BATCH` how many items each is given, and
/// `LUS_AHEAD_OWN` how many the run makes itself when no process has the
/// next one.
pub(crate) struct Parallel {
    stats: Stats,
    /// Items a process makes whole in its frontier: one whose body an
    /// item after it was found to force, and one shorter than `small`
    /// bytes, which costs little to make again.
    whole: std::collections::BTreeSet<ItemRef>,
    small: u32,
    batch: usize,
    own: usize,
    free: Vec<usize>,
}

/// What a run's processes cost and gave, printed with `LUS_AHEAD_STATS`.
#[derive(Default, Debug)]
struct Stats {
    forks: u32,
    fork_ms: f64,
    wait_ms: f64,
    bring_ms: f64,
    brought: u32,
    own: u32,
    own_ms: f64,
    remade: u32,
    remade_ms: f64,
    lost: u32,
    frontier_ms: f64,
    batch_ms: f64,
    build_ms: f64,
    /// Why the run made an item of a batch itself.
    by_read: u32,
    by_kind: u32,
    by_bring: u32,
    by_earlier: u32,
    by_count: u32,
    kind_ms: std::collections::BTreeMap<String, f64>,
    forced: std::collections::BTreeMap<String, u32>,
    bring_errors: Vec<String>,
}

/// The bytes of one slot of shared memory.
const SLOT: usize = 1 << 30;

impl Parallel {
    pub(crate) fn from_env() -> Option<Parallel> {
        let jobs: usize = std::env::var("LUS_AHEAD").ok()?.parse().ok()?;
        if jobs == 0 {
            return None;
        }
        let read = |name: &str, default: usize| {
            std::env::var(name)
                .ok()
                .and_then(|value| value.parse().ok())
                .unwrap_or(default)
        };
        let batch = read("LUS_AHEAD_BATCH", 8).max(1);
        let own = read("LUS_AHEAD_OWN", batch).max(1);
        if !crate::shared::map(jobs, SLOT) {
            return None;
        }
        Some(Parallel {
            stats: Stats::default(),
            whole: std::collections::BTreeSet::new(),
            small: u32::try_from(read("LUS_AHEAD_SMALL", 0)).unwrap_or(u32::MAX),
            batch,
            own,
            free: (0..jobs).rev().collect(),
        })
    }

    /// Forks a process for each batch after `next`, while one is free.
    fn top_up(
        &mut self,
        run: &mut Elaboration,
        items: &[Item],
        frontier: usize,
        next: &mut usize,
        flights: &mut VecDeque<Flight>,
    ) {
        while *next < items.len() {
            let Some(slot) = self.free.pop() else {
                return;
            };
            let start = *next;
            let end = (start + self.batch).min(items.len());
            let clock = std::time::Instant::now();
            let forked = crate::ahead::process::fork_pid();
            self.stats.forks += 1;
            self.stats.fork_ms += clock.elapsed().as_secs_f64() * 1e3;
            match forked {
                Some(0) => work(run, items, frontier, (start, end), slot, self),
                Some(pid) => {
                    flights.push_back(Flight {
                        pid,
                        slot,
                        start,
                        end,
                    });
                    *next = end;
                }
                None => {
                    self.free.push(slot);
                    return;
                }
            }
        }
    }
}

/// Every item of one module, in source order, the later ones in processes.
pub(crate) fn module_items<'s>(
    run: &mut Elaboration<'s>,
    module: ModuleId,
    first: (u32, u32),
    items: &[Item],
    left: &mut Left<'_, 's>,
    parallel: &mut Parallel,
) {
    let mut taken = Taken {
        module,
        first,
        ranges: vec![None; items.len()],
    };
    let mut flights: VecDeque<Flight> = VecDeque::new();
    let mut next = 0;
    let mut at = 0;
    while at < items.len() {
        if let Some(flight) = flights.pop_front() {
            if flight.start == at {
                at = take(
                    run,
                    items,
                    &mut taken,
                    &flight,
                    left,
                    (&mut parallel.stats, &mut parallel.whole),
                );
                parallel.free.push(flight.slot);
                parallel.top_up(run, items, at, &mut next, &mut flights);
                continue;
            }
            flights.push_front(flight);
        }
        let own = flights
            .front()
            .map_or(items.len(), |flight| flight.start)
            .min(at + parallel.own);
        next = next.max(own);
        parallel.top_up(run, items, at, &mut next, &mut flights);
        let clock = std::time::Instant::now();
        for place in at..own {
            taken.make(run, items, place, left);
        }
        parallel.stats.own += u32::try_from(own - at).unwrap_or(0);
        parallel.stats.own_ms += clock.elapsed().as_secs_f64() * 1e3;
        at = own;
    }
    if std::env::var_os("LUS_AHEAD_STATS").is_some() {
        eprintln!("ahead module {} {:?}", module.index(), parallel.stats);
    }
}

/// What the run made or took of each item of the module: the counts before
/// and after it.
struct Taken {
    module: ModuleId,
    first: (u32, u32),
    ranges: Vec<Option<(Counts, Counts)>>,
}

impl Taken {
    /// The run makes one item itself.
    fn make<'s>(
        &mut self,
        run: &mut Elaboration<'s>,
        items: &[Item],
        place: usize,
        left: &mut Left<'_, 's>,
    ) {
        let (at, stmt, item) = items[place];
        run.ctx_mut().set_statement(at);
        let before = Counts::of(run);
        crate::top::item_statement(run, item, stmt);
        self.ranges[place] = Some((before, Counts::of(run)));
        self.left(run, left);
    }

    /// Hands the run on, as after each statement.
    fn left<'s>(&self, run: &mut Elaboration<'s>, left: &mut Left<'_, 's>) {
        let signature = run.ctx().cx().signature();
        let so_far = Declared {
            module: self.module,
            globals: (self.first.0, signature.global_count()),
            type_cons: (self.first.1, signature.type_con_count()),
        };
        left(run, &so_far, false);
    }
}

/// Takes the batch of one process: each item as the process made it where
/// that holds, made again here where not. Gives the first item after the
/// batch.
fn take<'s>(
    run: &mut Elaboration<'s>,
    items: &[Item],
    taken: &mut Taken,
    flight: &Flight,
    left: &mut Left<'_, 's>,
    (stats, whole): (&mut Stats, &mut std::collections::BTreeSet<ItemRef>),
) -> usize {
    let clock = std::time::Instant::now();
    crate::ahead::process::wait_for(flight.pid);
    let batch: Option<Batch> = crate::shared::take_built(flight.slot);
    stats.wait_ms += clock.elapsed().as_secs_f64() * 1e3;
    let Some(mut batch) = batch else {
        stats.lost += 1;
        for place in flight.start..flight.end {
            taken.make(run, items, place, left);
        }
        return flight.end;
    };
    stats.frontier_ms += batch.spent[0];
    stats.batch_ms += batch.spent[1];
    stats.build_ms += batch.spent[2];
    let mut tail = std::mem::replace(&mut batch.tail, empty_tail());
    let batch = batch;
    // The names and strings the process made, as the run has them.
    let names: Vec<Name> = batch
        .names
        .iter()
        .map(|text| run.ctx_mut().made_name(text))
        .collect();
    let strings: Vec<StrId> = batch
        .strings
        .iter()
        .map(|bytes| run.ctx_mut().cx_mut().store_mut().add_str(bytes))
        .collect();
    let made = (names.as_slice(), strings.as_slice());
    // A body forced anywhere in the process belongs to an item that later
    // processes make whole.
    for done in &batch.items {
        for read in &done.reads {
            if let Read::Body(global, _) = read
                && let Some(owner) = batch.items.iter().find(|done| done.global == Some(*global))
            {
                whole.insert(items[owner.place].2);
            }
        }
    }
    let mut holds = batch
        .reads
        .iter()
        .all(|read| read_holds(run, &batch, &taken.ranges, *read));
    for at in batch.first..batch.items.len() {
        let place = batch.items[at].place;
        let reads_hold = batch.items[at]
            .reads
            .iter()
            .all(|read| read_holds(run, &batch, &taken.ranges, *read));
        let kind = takes_as_made(run, items, &batch, at);
        match (holds, reads_hold, kind) {
            (false, _, _) => stats.by_earlier += 1,
            (true, false, _) => {
                stats.by_read += 1;
                for read in &batch.items[at].reads {
                    if !read_holds(run, &batch, &taken.ranges, *read) {
                        if let Read::Body(global, _) = read
                            && let Some(done) =
                                batch.items.iter().find(|done| done.global == Some(*global))
                        {
                            whole.insert(items[done.place].2);
                        }
                        let global = match read {
                            Read::Body(global, _)
                            | Read::Action(global, _)
                            | Read::Assumed(global) => *global,
                        };
                        let name = batch
                            .items
                            .iter()
                            .find(|done| done.global == Some(global))
                            .map_or(String::from("?"), |done| {
                                let (_, stmt, _) = items[done.place];
                                let shape = match run.ctx().stmt(stmt) {
                                    lus_syntax::ast::Stmt::Def {
                                        ty,
                                        value: Some(value),
                                        ..
                                    } => format!(
                                        "{}{}{}",
                                        if ty.is_some() { "typed " } else { "" },
                                        if crate::top::written_as_function(run.ctx(), value) {
                                            "fn "
                                        } else {
                                            ""
                                        },
                                        match run.ctx().expr(value) {
                                            lus_syntax::ast::Expr::Marked { mark, .. } =>
                                                format!("{mark:?}"),
                                            _ => String::new(),
                                        },
                                    ),
                                    _ => String::from("other"),
                                };
                                let name = done.decl.map_or(String::new(), |decl| {
                                    batch
                                            .names
                                            .get(decl.name.0.wrapping_sub(batch.frontier.names)
                                                as usize)
                                            .cloned()
                                            .unwrap_or_else(|| run.ctx().text_of(decl.name))
                                });
                                format!("{} {} {} {}", read_kind(read), shape, done.declared, name)
                            });
                        *stats.forced.entry(name).or_default() += 1;
                    }
                }
            }
            (true, true, false) => stats.by_kind += 1,
            _ => {}
        }
        // An item made again here whose type the process may have read
        // otherwise, one written with neither a declared type nor as a
        // function, leaves the items after it unsure.
        if !reads_hold && !typed(run, items, &batch, at) {
            holds = false;
        }
        if holds && reads_hold && kind {
            let clock = std::time::Instant::now();
            let made = bring(run, items, taken, &batch, made, &mut tail, at);
            stats.bring_ms += clock.elapsed().as_secs_f64() * 1e3;
            if made.is_ok() {
                stats.brought += 1;
                taken.left(run, left);
                continue;
            }
            stats.by_bring += 1;
            if let Err(error) = &made
                && stats.bring_errors.len() < 5
            {
                stats.bring_errors.push(format!("{error:?}"));
            }
            holds = false;
        }
        let clock = std::time::Instant::now();
        taken.make(run, items, place, left);
        stats.remade += 1;
        let spent = clock.elapsed().as_secs_f64() * 1e3;
        stats.remade_ms += spent;
        let why = match (holds, reads_hold, kind) {
            (true, true, false) => {
                let (_, stmt, item) = items[place];
                match run.ctx().stmt(stmt) {
                    lus_syntax::ast::Stmt::Def {
                        ty,
                        value: Some(value),
                        ..
                    } => {
                        if crate::top::is_known(run.ctx(), item) {
                            "known".to_string()
                        } else {
                            format!(
                                "def ty {} fn {} {:?}",
                                ty.is_some(),
                                crate::top::written_as_function(run.ctx(), value),
                                std::mem::discriminant(&run.ctx().expr(value))
                            )
                        }
                    }
                    _ => "decl".to_string(),
                }
            }
            (_, false, _) => "read".to_string(),
            _ => "other".to_string(),
        };
        *stats.kind_ms.entry(why).or_default() += spent;
        // What the run made of an item the process made too has to be the
        // same for the items after it to hold: the same count of each id.
        let done = &batch.items[at];
        if let Some((before, after)) = taken.ranges[place]
            && before.made(after) != done.before.made(done.after)
        {
            if holds {
                stats.by_count += 1;
            }
            holds = false;
        }
    }
    flight.end
}

fn read_kind(read: &Read) -> &'static str {
    match read {
        Read::Body(..) => "body",
        Read::Action(..) => "action",
        Read::Assumed(..) => "assumed",
    }
}

/// A tail that holds nothing, to stand in while the batch's is lent.
fn empty_tail() -> Tail {
    let mut store = lus_core::store::TermStore::new();
    let mark = store.mark();
    store.cut_back(mark)
}

/// Whether a read the process made of a declaration still reads the same
/// in the run.
fn read_holds(
    run: &Elaboration,
    batch: &Batch,
    ranges: &[Option<(Counts, Counts)>],
    read: Read,
) -> bool {
    let map = Map {
        batch,
        ranges,
        names: &[],
        strings: &[],
        origins: &[],
    };
    let signature = run.ctx().cx().signature();
    match read {
        Read::Body(..) => false,
        Read::Action(global, answer) => map
            .global(global)
            .is_ok_and(|global| signature.is_action(global) == answer),
        Read::Assumed(global) => map.global(global).is_ok_and(|global| {
            signature
                .global(global)
                .is_some_and(|decl| decl.body.is_some())
        }),
    }
}

/// Whether an item's type is written before its body: a definition with a
/// declared type, or written as a function.
fn typed(run: &Elaboration, items: &[Item], batch: &Batch, at: usize) -> bool {
    let (_, stmt, _) = items[batch.items[at].place];
    match run.ctx().stmt(stmt) {
        lus_syntax::ast::Stmt::Def {
            ty,
            value: Some(value),
            ..
        } => ty.is_some() || crate::top::written_as_function(run.ctx(), value),
        _ => false,
    }
}

/// Whether the run takes an item as the process made it: a definition
/// made whole that gave one global, its own, or the body of one declared
/// before, and nothing else of the signature, and that is no name of the
/// library.
fn takes_as_made(run: &Elaboration, items: &[Item], batch: &Batch, at: usize) -> bool {
    let done = &batch.items[at];
    let made = done.before.made(done.after);
    let (_, stmt, item) = items[done.place];
    let written = match run.ctx().stmt(stmt) {
        lus_syntax::ast::Stmt::Def {
            ty,
            value: Some(value),
            ..
        } => ty.is_some() || crate::top::written_as_function(run.ctx(), value),
        _ => false,
    };
    let own = match done.global {
        Some(global) if global.index() >= done.before.globals => made[0] == 1,
        Some(_) => made[0] == 0,
        None => made[0] == 0,
    };
    written
        && own
        && made[1] == 0
        && made[2] == 0
        && made[6] == 1
        && !crate::top::is_known(run.ctx(), item)
}

/// Writes one item the process made into the run.
fn bring(
    run: &mut Elaboration,
    items: &[Item],
    taken: &mut Taken,
    batch: &Batch,
    (names, strings): (&[Name], &[StrId]),
    tail: &mut Tail,
    at: usize,
) -> Result<(), CoreError> {
    let done = &batch.items[at];
    let (_, _, item) = items[done.place];
    let frontier = batch.frontier;
    let before = Counts::of(run);
    // What this item adds, at the run's next ids.
    let new_global = done
        .global
        .is_some_and(|global| global.index() >= done.before.globals);
    let mut after = before;
    after.globals += u32::from(new_global);
    after.levels += done.after.levels - done.before.levels;
    after.edges += done.after.edges - done.before.edges;
    after.origins += done.after.origins - done.before.origins;
    after.definitions += 1;
    taken.ranges[done.place] = Some((before, after));
    // Its origins, each with its definition read in the run.
    let first_origin = (done.before.origins - frontier.origins) as usize;
    let last_origin = (done.after.origins - frontier.origins) as usize;
    for at in first_origin..last_origin {
        let (loc, definition, key) = batch.origins[at];
        let definition = match definition {
            Some(definition) => Some(map_definition(batch, &taken.ranges, definition)?),
            None => None,
        };
        run.ctx_mut().push_origin_site(loc, definition, key);
    }
    for _ in done.before.levels..done.after.levels {
        run.ctx_mut().levels_mut().fresh();
    }
    let origins = origin_map(run, batch, &taken.ranges, done.after.origins)?;
    let mut map = Map {
        batch,
        ranges: &taken.ranges,
        names,
        strings,
        origins: &origins,
    };
    let (Some(global), Some(decl)) = (done.global, done.decl) else {
        return Err(CoreError::BadId);
    };
    let store = run.ctx_mut().cx_mut().store_mut();
    let ty = tail.term_into(store, &mut map, decl.ty)?;
    let body = match decl.body {
        Some(body) => Some(tail.term_into(store, &mut map, body)?),
        None => None,
    };
    let name = map.name(decl.name)?;
    let global = match new_global {
        true => {
            let made = run.ctx_mut().declare_item(item, name, ty, decl.kind);
            if made.index() != before.globals {
                return Err(CoreError::BadId);
            }
            made
        }
        false => {
            let here = map.global(global)?;
            let signature = run.ctx_mut().cx_mut().signature_mut();
            if signature.global(here).map(|decl| decl.ty) != Some(ty) {
                signature.set_global_ty(here, ty)?;
            }
            here
        }
    };
    let signature = run.ctx_mut().cx_mut().signature_mut();
    if let Some(body) = body {
        signature.set_global_body(global, body)?;
    }
    if let Some(flags) = done.flags {
        if flags.action && !signature.is_action(global) {
            signature.set_action(global)?;
        }
        if flags.ghost && !signature.is_ghost(global) {
            signature.set_ghost(global)?;
        }
        if flags.checker && !signature.runs_in_checker(global) {
            signature.set_runs_in_checker(global)?;
        }
        if let Some(fixed) = flags.variadic {
            signature.set_variadic(global, fixed)?;
        }
        signature.set_compile(global, flags.compile)?;
    }
    // Its levels' constraints.
    let first_edge = (done.before.edges - frontier.edges) as usize;
    let last_edge = (done.after.edges - frontier.edges) as usize;
    for at in first_edge..last_edge {
        let edge = batch.edges[at];
        let from = map.level(edge.from)?;
        let to = map.level(edge.to)?;
        let origin = map.origin(edge.origin)?;
        let levels = run.ctx_mut().levels_mut();
        match edge.strict {
            true => levels.add_lt(from, to, origin)?,
            false => levels.add_le(from, to, origin)?,
        }
    }
    if let Some(definition) = done.definition {
        let made = Definition {
            name: map.name(definition.name)?,
            global: Some(global),
            ..definition
        };
        run.ctx_mut().push_definition(made);
    }
    crate::top::took(
        run,
        item,
        global,
        crate::top::TookItem {
            diagnostics: &done.diagnostics,
            not_checked: &done.not_checked,
            failed: done.failed,
            absent: done.absent,
            fuels: done.fuels.as_deref(),
        },
    );
    Ok(())
}

/// The definition the run has for one the process began.
fn map_definition(
    batch: &Batch,
    ranges: &[Option<(Counts, Counts)>],
    definition: u32,
) -> Result<u32, CoreError> {
    if definition < batch.frontier.definitions {
        return Ok(definition);
    }
    let (done, here) = owner(batch, ranges, |counts| counts.definitions, definition)?;
    Ok(here.0.definitions + (definition - done.before.definitions))
}

/// The origin the run has for each origin the process made past the
/// fork, where the run has one yet: a site with a key is the run's site of
/// that key, and any other the one at the same place among its item's.
fn origin_map(
    run: &Elaboration,
    batch: &Batch,
    ranges: &[Option<(Counts, Counts)>],
    last: u32,
) -> Result<Vec<Option<Origin>>, CoreError> {
    let wanted = (last - batch.frontier.origins) as usize;
    let mut found = Vec::with_capacity(wanted);
    for (at, (loc, _, key)) in batch.origins.iter().take(wanted).enumerate() {
        let number = batch.frontier.origins + 1 + u32::try_from(at).unwrap_or(u32::MAX);
        let here = owner(batch, ranges, |counts| counts.origins, number - 1)
            .ok()
            .and_then(|(done, here)| {
                let offset = number - 1 - done.before.origins;
                let by_place = Origin(here.0.origins + offset + 1);
                let by_key = key.and_then(|key| run.ctx().origin_of_key(key));
                let origin = by_key.unwrap_or(by_place);
                (offset < here.1.origins - here.0.origins || by_key.is_some())
                    .then_some(origin)
                    .filter(|origin| run.ctx().origin_loc(*origin) == Some(*loc))
            });
        found.push(here);
    }
    Ok(found)
}

/// The item of the batch that made the id `id` of a kind `of` reads, and
/// the run's counts before and after the same item.
fn owner<'b>(
    batch: &'b Batch,
    ranges: &[Option<(Counts, Counts)>],
    of: impl Fn(&Counts) -> u32,
    id: u32,
) -> Result<(&'b Done, (Counts, Counts)), CoreError> {
    let done = batch
        .items
        .iter()
        .find(|done| of(&done.before) <= id && id < of(&done.after))
        .ok_or(CoreError::BadId)?;
    let here = ranges
        .get(done.place)
        .copied()
        .flatten()
        .ok_or(CoreError::BadId)?;
    Ok((done, here))
}

/// The ids of a batch read as the run's.
struct Map<'a> {
    batch: &'a Batch,
    ranges: &'a [Option<(Counts, Counts)>],
    names: &'a [Name],
    strings: &'a [StrId],
    origins: &'a [Option<Origin>],
}

impl Map<'_> {
    /// An id of a kind `of` reads: itself before the fork, and past it the
    /// one at the same place among those the run gave the same item.
    fn id(&self, of: impl Fn(&Counts) -> u32, id: u32) -> Result<u32, CoreError> {
        if id < of(&self.batch.frontier) {
            return Ok(id);
        }
        let (done, here) = owner(self.batch, self.ranges, &of, id)?;
        let offset = id - of(&done.before);
        if offset >= of(&here.1) - of(&here.0) {
            return Err(CoreError::BadId);
        }
        Ok(of(&here.0) + offset)
    }

    fn global(&self, id: GlobalId) -> Result<GlobalId, CoreError> {
        self.id(|counts| counts.globals, id.index())
            .map(GlobalId::new)
    }

    fn string(&self, id: StrId) -> Result<StrId, CoreError> {
        match id.index().checked_sub(self.batch.frontier.strings) {
            None => Ok(id),
            Some(at) => self
                .strings
                .get(at as usize)
                .copied()
                .ok_or(CoreError::BadId),
        }
    }

    fn level(&self, id: LevelId) -> Result<LevelId, CoreError> {
        self.id(|counts| counts.levels, id.index())
            .map(LevelId::new)
    }
}

impl Remap for Map<'_> {
    fn leaf(&mut self, term: Term) -> Result<Term, CoreError> {
        Ok(match term {
            Term::Global(id) => Term::Global(self.global(id)?),
            Term::TypeCon(id) => Term::TypeCon(self.type_con(id)?),
            Term::Ctor(id) => Term::Ctor(self.ctor(id)?),
            Term::Sort(level, class) => Term::Sort(self.level(level)?, class),
            Term::Str(id) => Term::Str(self.string(id)?),
            Term::Meta(_) | Term::MetaIn(..) => return Err(CoreError::BadId),
            other => other,
        })
    }

    fn name(&mut self, name: Name) -> Result<Name, CoreError> {
        match name.0.checked_sub(self.batch.frontier.names) {
            None => Ok(name),
            Some(at) => self.names.get(at as usize).copied().ok_or(CoreError::BadId),
        }
    }

    fn ctor(&mut self, ctor: CtorId) -> Result<CtorId, CoreError> {
        self.id(|counts| counts.ctors, ctor.index())
            .map(CtorId::new)
    }

    fn type_con(&mut self, type_con: TypeConId) -> Result<TypeConId, CoreError> {
        self.id(|counts| counts.type_cons, type_con.index())
            .map(TypeConId::new)
    }

    fn form(&mut self, form: Form) -> Result<Form, CoreError> {
        Ok(match form {
            Form::Field(at, field, name) => Form::Field(at, field, self.name(name)?),
            Form::Arm(at, ctor, number) => Form::Arm(at, self.ctor(ctor)?, number),
            Form::Bytes(id) => Form::Bytes(self.string(id)?),
            Form::Frozen(id) => Form::Frozen(self.string(id)?),
            Form::ConstantRef(id) => Form::ConstantRef(self.global(id)?),
            Form::ConstantFrozen(id) => Form::ConstantFrozen(self.global(id)?),
            form => form,
        })
    }

    fn origin(&mut self, origin: Origin) -> Result<Origin, CoreError> {
        if origin.0 <= self.batch.frontier.origins {
            return Ok(origin);
        }
        let at = (origin.0 - self.batch.frontier.origins - 1) as usize;
        self.origins
            .get(at)
            .copied()
            .flatten()
            .ok_or(CoreError::BadId)
    }
}

/// In the forked process: the frontier as declarations, the batch whole,
/// and what they made built in the slot. It never returns.
fn work(
    run: &mut Elaboration,
    items: &[Item],
    frontier: usize,
    batch: (usize, usize),
    slot: usize,
    parallel: &Parallel,
) -> ! {
    std::panic::set_hook(Box::new(|_| {}));
    let worked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        work_in(run, items, frontier, batch, slot, parallel);
    }));
    let _ = worked;
    crate::ahead::process::exit_now()
}

fn work_in(
    run: &mut Elaboration,
    items: &[Item],
    frontier: usize,
    (start, end): (usize, usize),
    slot: usize,
    parallel: &Parallel,
) {
    let clock = std::time::Instant::now();
    let counts = Counts::of(run);
    let store = run.ctx().cx().store().mark();
    let mut done = Vec::with_capacity(end - frontier);
    let mut reads = Vec::new();
    run.ctx_mut().set_declarations_only(true);
    lus_core::watch::start();
    for place in frontier..start {
        let (_, stmt, item) = items[place];
        let short = run
            .ctx()
            .ast()
            .is_some_and(|ast| ast.stmt_span(stmt).len() < parallel.small);
        let declared = !short && !parallel.whole.contains(&item);
        run.ctx_mut().set_declarations_only(declared);
        let one = one(run, items, place);
        // A declaration stands for a body that comes later; a definition
        // made whole that forced one may differ from the run's.
        let forced = one.reads.iter().any(|read| matches!(read, Read::Body(..)));
        reads.extend(
            one.reads
                .iter()
                .filter(|read| !matches!(read, Read::Body(..)))
                .copied(),
        );
        if one.declared || forced {
            let (_, stmt, _) = items[place];
            let function = match run.ctx().stmt(stmt) {
                lus_syntax::ast::Stmt::Def {
                    value: Some(value), ..
                } => crate::top::written_as_function(run.ctx(), value),
                _ => false,
            };
            let made = (one.before.globals..one.after.globals).map(GlobalId::new);
            for global in made.chain(one.global) {
                lus_core::watch::watch(global, one.declared, function);
            }
        }
        done.push(one);
    }
    run.ctx_mut().set_declarations_only(false);
    let frontier_ms = clock.elapsed().as_secs_f64() * 1e3;
    for place in start..end {
        let one = one(run, items, place);
        // An item that read a declaration may be made again by the run,
        // and differ: what reads it after is noted too.
        if !one.reads.is_empty() {
            let made = (one.before.globals..one.after.globals).map(GlobalId::new);
            for global in made.chain(one.global) {
                lus_core::watch::watch(global, false, false);
            }
        }
        done.push(one);
    }
    lus_core::watch::stop();
    let batch_ms = clock.elapsed().as_secs_f64() * 1e3 - frontier_ms;
    let tail = run.ctx_mut().cx_mut().store_mut().cut_back(store);
    let ctx = run.ctx();
    let last_string = u32::try_from(ctx.cx().store().mark().strings()).unwrap_or(u32::MAX);
    let strings: Vec<Vec<u8>> = (counts.strings..last_string)
        .map(|at| {
            ctx.cx()
                .store()
                .str_bytes(StrId::new(at))
                .unwrap_or_default()
                .to_vec()
        })
        .collect();
    let names = ctx.name_texts_from(counts.names);
    let origins = ctx.origin_sites_from(counts.origins);
    let edges = ctx.levels().edges()[counts.edges as usize..].to_vec();
    crate::shared::begin(slot);
    let built = Box::new(Batch {
        frontier: counts,
        tail: tail.clone(),
        strings: strings.clone(),
        names: names.clone(),
        origins: origins.clone(),
        edges: edges.clone(),
        items: done.clone(),
        first: start - frontier,
        reads: reads.clone(),
        spent: [
            frontier_ms,
            batch_ms,
            clock.elapsed().as_secs_f64() * 1e3 - frontier_ms - batch_ms,
        ],
    });
    let built = Box::into_raw(built);
    if crate::shared::end() {
        crate::shared::publish(slot, built);
    }
}

/// One item made in the process, and what it left.
fn one(run: &mut Elaboration, items: &[Item], place: usize) -> Done {
    let (at, stmt, item) = items[place];
    run.ctx_mut().set_statement(at);
    let before = Counts::of(run);
    let diagnostics = run.diagnostics().len();
    let not_checked = run.not_checked().len();
    crate::top::item_statement(run, item, stmt);
    let declared = run.ctx_mut().take_was_declared_only();
    let reads = lus_core::watch::take();
    let after = Counts::of(run);
    let ctx = run.ctx();
    let signature = ctx.cx().signature();
    let global = ctx.global_of_item(item);
    let flags = global.map(|global| Flags {
        action: signature.is_action(global),
        ghost: signature.is_ghost(global),
        checker: signature.runs_in_checker(global),
        variadic: signature.variadic(global),
        compile: signature.compile(global),
    });
    Done {
        place,
        declared,
        before,
        after,
        global,
        decl: global.and_then(|global| signature.global(global).copied()),
        flags,
        definition: ctx.definitions_from(before.definitions).first().copied(),
        diagnostics: run.diagnostics()[diagnostics..].to_vec(),
        not_checked: run.not_checked()[not_checked..].to_vec(),
        failed: run.failed(item),
        absent: ctx.is_absent(item),
        fuels: run.fuels().of(item).map(<[SourceExpr]>::to_vec),
        reads,
    }
}
