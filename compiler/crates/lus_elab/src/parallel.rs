//! The items of every module made by several processes at once, and taken
//! into the run in source order.
//!
//! The run is the spine. It reads each item once, in order, as a
//! declaration only (`Ctx::set_declarations_only`): a definition whose type
//! is written before its body stops there, with its global and its type,
//! as a forward declaration does. Every other item, a value that is no
//! function, and a definition shorter than [`SMALL`] bytes, it makes
//! whole. A name of the library, and a type former a forward declaration
//! stood for, it makes whole only once every body before it came in: what
//! is made before such an item never sees it. A body still to come is
//! watched (`lus_core::watch`): a read of it takes the statement back, and
//! the spine reads the statement again once that body came in. A read of
//! whether such a body is there or is an action is checked when the body
//! comes in, and one that turns out wrong has the run made again in order.
//!
//! The bodies are made in processes forked from the spine, a batch of
//! items each. A process sees each item before its batch as the spine left
//! it, a declaration whose body is still to come where no body came in
//! yet, and the items from its batch on as the run in order sees them. It
//! gives each item of its batch its body over that declaration, noting
//! every read of a body still to come and of a body it made itself. What it
//! made it builds in its slot of shared memory (`crate::shared`).
//!
//! The run takes the batches in order, when the spine cannot go on: each
//! item as the process made it where every read it noted still holds. A
//! body made in the same batch reads the same where the run took that body
//! from the batch too. An item whose reads do not hold is made again in a
//! process of its own, forked once every body before it is in, and the
//! rest of its batch waits behind it and is read again then. Where and when
//! the run takes a batch, and what each process is given, depend on the
//! counts of items alone, never on time, so a run is the same each time.

use std::collections::{BTreeSet, VecDeque};

use lus_core::error::CoreError;
use lus_core::ids::{CtorId, GlobalId, LevelId, Name, Origin, StrId, TypeConId};
use lus_core::level::LevelEdge;
use lus_core::signature::{Compile, GlobalDecl};
use lus_core::store::{Remap, Tail};
use lus_core::term::{Form, Term};
use lus_core::watch::Read;
use lus_diag::diagnostic::Diagnostic;
use lus_syntax::ast::{Stmt, StmtId};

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
    fn of(run: &Elaboration<'_, '_>) -> Counts {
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

/// What a process made of its batch.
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
    items: Vec<Done>,
}

/// A process at work on a batch.
struct Flight {
    pid: i32,
    slot: usize,
    places: Vec<usize>,
    /// Whether it makes one item again, first in order.
    again: bool,
}

/// How many declared items a process is given at once. A batch costs a
/// fork, and after it every page of the run that the run or one of its
/// threads writes is copied once; a run waits for the slowest batch where
/// it waits for every body. Of 8, 16 and 32, 16 was the fastest on the
/// library.
const BATCH: usize = 16;

/// How many batches of declared items the spine reads ahead of the
/// processes when none is free. Each item the spine declares ahead is one
/// more body still to come for the processes forked after it.
const OPEN: usize = 1;

/// The length in bytes under which the spine makes a definition whole. A
/// short definition costs the spine little, and is most often a helper
/// that what follows unfolds.
const SMALL: u32 = 800;

/// The bytes of one slot of shared memory.
const SLOT: usize = 1 << 30;

/// The processes of a run: the slots of shared memory free for one.
pub(crate) struct Parallel {
    free: Vec<usize>,
    faults: Faults,
}

impl Parallel {
    /// The processes of a run with `jobs` at once, where there are any and
    /// the shared memory could be had.
    pub(crate) fn new(jobs: usize) -> Option<Parallel> {
        if jobs == 0 || !crate::shared::map(jobs, SLOT) {
            return None;
        }
        Some(Parallel {
            free: (0..jobs).rev().collect(),
            faults: Faults::asked(),
        })
    }
}

/// The variable that names the faults a run forces on itself, in a build
/// with debug assertions, so that the tests take each way a body comes in
/// when no process gives it: `fork` (no process can be forked), `again` (no
/// process can be forked to make a body again), `lost` (every process ends
/// with nothing built) and `import` (every body fails as it is written into
/// the run), separated by commas.
pub const FAULTS_VARIABLE: &str = "LUS_JOBS_FAULT";

/// The faults a run forces on itself ([`FAULTS_VARIABLE`]).
#[derive(Clone, Copy, Default)]
struct Faults {
    fork: bool,
    again: bool,
    lost: bool,
    import: bool,
}

impl Faults {
    /// What [`FAULTS_VARIABLE`] asks; none in a build with no debug
    /// assertions.
    fn asked() -> Faults {
        if !cfg!(debug_assertions) {
            return Faults::default();
        }
        let asked = std::env::var(FAULTS_VARIABLE).unwrap_or_default();
        let named = |name: &str| asked.split(',').any(|one| one.trim() == name);
        Faults {
            fork: named("fork"),
            again: named("again"),
            lost: named("lost"),
            import: named("import"),
        }
    }
}

/// Where each item of the module stands.
#[derive(Clone, Copy, PartialEq, Eq)]
enum State {
    /// The spine has not read it.
    Unread,
    /// The spine made it whole.
    Whole,
    /// The spine declared it; its body is to come.
    Declared,
    /// Its body came in.
    Done,
}

/// The run of every module.
struct Spine {
    items: Vec<Item>,
    /// Each module that is checked, in order, with its first item and one
    /// past its last.
    modules: Vec<(ModuleId, usize, usize)>,
    /// The run's counts where the spine came to each module.
    entered: Vec<Option<Counts>>,
    /// How many modules were handed on whole.
    handed: usize,
    state: Vec<State>,
    /// Whether the spine made the item's global: its body is given over
    /// its own declaration.
    own: Vec<bool>,
    /// The run's counts where the spine read each item.
    counts: Vec<Option<Counts>>,
    /// The run's counts before and after each body that came in.
    ranges: Vec<Option<(Counts, Counts)>>,
    /// The first item that is not final.
    committed: usize,
    /// The next item the spine reads.
    next: usize,
    /// Items declared and given to no process yet.
    open: Vec<usize>,
    flights: VecDeque<Queued>,
    /// What the spine read of a body still to come other than the body,
    /// checked when the body comes in.
    guessed: Vec<Read>,
    /// The item of each global the spine declared.
    places: lus_core::ids::IdMap<GlobalId, usize>,
}

/// Every item of every module that is checked, the bodies in processes.
/// Each module is handed on whole, in order, once its last item is final.
pub(crate) fn every_module<'s>(
    run: &mut Elaboration<'s, 'static>,
    left: &mut Left<'_, 's>,
    parallel: &mut Parallel,
) {
    let session = run.ctx().session();
    let checked: Vec<ModuleId> = session
        .modules()
        .iter()
        .filter(|module| module.state == crate::session::ModuleState::Ok)
        .map(|module| module.id)
        .collect();
    let mut items = Vec::new();
    let mut modules = Vec::with_capacity(checked.len());
    for module in checked {
        let first = items.len();
        items.extend(crate::top::items_of(run, module));
        modules.push((module, first, items.len()));
    }
    let n = items.len();
    let mut spine = Spine {
        items,
        entered: vec![None; modules.len()],
        modules,
        handed: 0,
        state: vec![State::Unread; n],
        own: vec![false; n],
        counts: vec![None; n],
        ranges: vec![None; n],
        committed: 0,
        next: 0,
        open: Vec::new(),
        flights: VecDeque::new(),
        guessed: Vec::new(),
        places: lus_core::ids::IdMap::default(),
    };
    lus_core::watch::start();
    let cap = BATCH * OPEN;
    loop {
        if spine.next < n && spine.open.len() < cap {
            if let Err(until) = read_next(run, &mut spine) {
                drain(run, &mut spine, left, parallel, until);
                continue;
            }
            dispatch(run, &mut spine, parallel, false);
            hand_on(run, &mut spine, left);
            continue;
        }
        if dispatch(run, &mut spine, parallel, false) {
            continue;
        }
        if let Some(queued) = spine.flights.pop_front() {
            take(run, &mut spine, queued, left, parallel);
            continue;
        }
        if !spine.open.is_empty() {
            make_open_here(run, &mut spine, left);
            continue;
        }
        break;
    }
    hand_on(run, &mut spine, left);
    lus_core::watch::stop();
    run.later.clear();
}

/// Puts the context in the module of an item.
fn in_module(run: &mut Elaboration<'_, 'static>, item: ItemRef) {
    if run.ctx().module() != item.module {
        run.ctx_mut().set_module(item.module);
    }
}

/// The spine reads the next item. An error where it cannot yet: it read
/// a body still to come, and is read again once that body came in, or it
/// waits for every body before it.
fn read_next(run: &mut Elaboration<'_, 'static>, spine: &mut Spine) -> Result<(), Option<usize>> {
    let place = spine.next;
    let (at, stmt, item) = spine.items[place];
    in_module(run, item);
    run.ctx_mut().set_statement(at);
    let counts = Counts::of(run);
    spine.counts[place] = Some(counts);
    for (module, entered) in spine.modules.iter().zip(spine.entered.iter_mut()) {
        if module.1 <= place && entered.is_none() {
            *entered = Some(counts);
        }
    }
    // A definition that follows its forward declaration stops at once:
    // what stands between them reads it with no body, and its body is
    // given over that declaration.
    let had_global = run.ctx().global_of_item(item).is_some();
    // A name of the library is one the checker asks for by itself, to state
    // a fact or to write a move: a body made before it is read never sees
    // it. A type former that a forward declaration stood for is one a body
    // made before its definition never sees whole. Every body before such
    // an item comes in first, and it is made whole.
    let known = crate::top::is_known(run.ctx(), item);
    let former = had_global && crate::top::defines_a_type(run.ctx(), stmt);
    if (known || former) && (!spine.open.is_empty() || !spine.flights.is_empty()) {
        return Err(None);
    }
    let short = run
        .ctx()
        .ast()
        .is_some_and(|ast| ast.stmt_span(stmt).len() < SMALL);
    // A value that is no function is read where it is mentioned, and is
    // made whole.
    let value = match run.ctx().stmt(stmt) {
        Stmt::Def {
            value: Some(value), ..
        } => !crate::top::written_as_function(run.ctx(), value),
        _ => false,
    };
    let whole = known || former || (!had_global && (short || value));
    run.ctx_mut().set_declarations_only(!whole);
    run.ctx_mut().set_takes_back(true);
    let mark = run.mark();
    crate::top::in_own_region(run, |run| crate::top::item_statement(run, item, stmt));
    run.ctx_mut().set_takes_back(false);
    run.ctx_mut().set_declarations_only(false);
    let declared = run.ctx_mut().take_was_declared_only();
    let reads = lus_core::watch::take();
    if reads.iter().any(|read| matches!(read, Read::Body(..))) {
        // What `item_statement` left past the context, which its own
        // checkpoint took back.
        run.go_back(&mark, &[item]);
        run.made_ahead.read_again += 1;
        // The last body it read that is still to come.
        let until = reads
            .iter()
            .filter_map(|read| match read {
                Read::Body(global, _) => spine.places.get(global).copied(),
                _ => None,
            })
            .max();
        return Err(until);
    }
    spine.guessed.extend(reads);
    match (declared, run.ctx().global_of_item(item)) {
        (true, Some(global)) => {
            let function = match run.ctx().stmt(stmt) {
                Stmt::Def {
                    value: Some(value), ..
                } => crate::top::written_as_function(run.ctx(), value),
                _ => false,
            };
            lus_core::watch::watch(global, true, function);
            spine.places.insert(global, place);
            spine.state[place] = State::Declared;
            spine.own[place] = !had_global;
            spine.open.push(place);
        }
        _ => {
            spine.state[place] = State::Whole;
            run.later.insert(item);
        }
    }
    spine.next += 1;
    Ok(())
}

/// Hands the open items to processes while one is free: a batch at a time,
/// and once the spine has read every item, what is left spread over the
/// free processes. True where it forked one.
fn dispatch(
    run: &mut Elaboration<'_, 'static>,
    spine: &mut Spine,
    parallel: &mut Parallel,
    all: bool,
) -> bool {
    let mut forked = false;
    while !parallel.free.is_empty() && !spine.open.is_empty() {
        let last = all || spine.next == spine.items.len();
        let take = match last {
            true => spine.open.len().div_ceil(parallel.free.len()).min(BATCH),
            false if spine.open.len() >= BATCH => BATCH,
            false => break,
        };
        let places: Vec<usize> = spine.open.drain(..take).collect();
        let Some(slot) = parallel.free.pop() else {
            break;
        };
        let pid = match parallel.faults.fork {
            true => None,
            false => crate::process::fork_pid(),
        };
        match pid {
            Some(0) => work(run, spine, &places, slot, parallel.faults),
            Some(pid) => {
                spine.flights.push_back(Queued::Flight(Flight {
                    pid,
                    slot,
                    places,
                    again: false,
                }));
                forked = true;
            }
            None => {
                // No process could be made: the run makes the batch itself.
                parallel.free.push(slot);
                let mut back = places;
                back.append(&mut spine.open);
                spine.open = back;
                return forked;
            }
        }
    }
    forked
}

/// The bodies the spine waits for come in: every one up to the item
/// `until`, or every one before the item it stopped at. The open items go
/// to processes first.
fn drain<'s>(
    run: &mut Elaboration<'s, 'static>,
    spine: &mut Spine,
    left: &mut Left<'_, 's>,
    parallel: &mut Parallel,
    until: Option<usize>,
) {
    run.made_ahead.waited += 1;
    let came = |spine: &Spine| until.is_some_and(|place| spine.state[place] == State::Done);
    while !came(spine) {
        dispatch(run, spine, parallel, true);
        let Some(queued) = spine.flights.pop_front() else {
            break;
        };
        take(run, spine, queued, left, parallel);
    }
    if !came(spine) {
        make_open_here(run, spine, left);
    }
}

/// The open items, each made here in order.
fn make_open_here<'s>(
    run: &mut Elaboration<'s, 'static>,
    spine: &mut Spine,
    left: &mut Left<'_, 's>,
) {
    let open = std::mem::take(&mut spine.open);
    for place in open {
        hand_on_to(run, spine, place, left);
        make_here(run, spine, place);
        settle(run, spine, place);
        run.made_ahead.here += 1;
    }
    hand_on(run, spine, left);
}

/// The run gives one declared item its body itself, over its declaration,
/// with every body before it in.
fn make_here(run: &mut Elaboration<'_, 'static>, spine: &mut Spine, place: usize) {
    let (at, stmt, item) = spine.items[place];
    in_module(run, item);
    run.ctx_mut().set_statement(at);
    let before = Counts::of(run);
    let was = lus_core::watch::pause();
    run.ctx_mut().set_over_own_declaration(spine.own[place]);
    crate::top::in_own_region(run, |run| crate::top::item_statement(run, item, stmt));
    run.ctx_mut().set_over_own_declaration(false);
    lus_core::watch::resume(was);
    let after = Counts::of(run);
    spine.ranges[place] = Some((before, after));
}

/// An item whose body came in: it is watched no more, and what the spine
/// guessed of it is checked.
fn settle(run: &mut Elaboration<'_, 'static>, spine: &mut Spine, place: usize) {
    spine.state[place] = State::Done;
    let (_, _, item) = spine.items[place];
    // A body that made a global or a type former put it past what the
    // spine declared since, out of the order of the modules: the run is
    // made again in order.
    if let Some((before, after)) = spine.ranges[place]
        && (after.globals > before.globals || after.type_cons > before.type_cons)
    {
        run.made_ahead_wrong();
    }
    let Some(global) = run.ctx().global_of_item(item) else {
        return;
    };
    lus_core::watch::unwatch(global);
    let signature = run.ctx().cx().signature();
    let wrong = spine.guessed.iter().any(|read| match *read {
        Read::Action(of, answer) => of == global && signature.is_action(global) != answer,
        Read::Assumed(of) => {
            of == global
                && signature
                    .global(global)
                    .is_none_or(|decl| decl.body.is_none())
        }
        Read::Body(..) => false,
    });
    spine.guessed.retain(|read| match *read {
        Read::Action(of, _) | Read::Assumed(of) | Read::Body(of, _) => of != global,
    });
    if wrong {
        // The spine read the item as the body it has would not have it
        // read: the run is made again in order.
        run.made_ahead_wrong();
    }
}

/// Moves the first item that is not final past every item that is, up to
/// `place`.
fn advance(run: &mut Elaboration<'_, 'static>, spine: &mut Spine, until: usize) {
    while spine.committed < spine.next.min(until) {
        let place = spine.committed;
        match spine.state[place] {
            State::Whole => {
                let (_, _, item) = spine.items[place];
                run.later.remove(&item);
            }
            State::Done => {}
            State::Unread | State::Declared => break,
        }
        spine.committed += 1;
    }
    debug_assert!(
        later_holds(run, spine),
        "the items made whole past the first not final"
    );
}

/// Whether `later` holds the items the spine made whole past the first item
/// that is not final, and no other: what `note_late_action` leaves out.
fn later_holds(run: &Elaboration<'_, '_>, spine: &Spine) -> bool {
    let whole: BTreeSet<ItemRef> = (spine.committed..spine.next)
        .filter(|&place| spine.state[place] == State::Whole)
        .map(|place| spine.items[place].2)
        .collect();
    whole == run.later
}

/// Hands on what is final up to `place`, before that item comes in.
fn hand_on_to<'s>(
    run: &mut Elaboration<'s, 'static>,
    spine: &mut Spine,
    place: usize,
    left: &mut Left<'_, 's>,
) {
    let before = spine.committed;
    advance(run, spine, place);
    if spine.committed > before {
        give(run, spine, left);
    }
}

/// Hands on the modules as far as they are final.
fn hand_on<'s>(run: &mut Elaboration<'s, 'static>, spine: &mut Spine, left: &mut Left<'_, 's>) {
    let before = spine.committed;
    advance(run, spine, usize::MAX);
    if spine.committed > before || spine.committed == spine.items.len() {
        give(run, spine, left);
    }
}

/// Hands on each module whose items are all final, whole, and the module
/// after them so far, up to the first item that is not final: what the
/// spine had made before it read that item.
fn give<'s>(run: &mut Elaboration<'s, 'static>, spine: &mut Spine, left: &mut Left<'_, 's>) {
    let now = Counts::of(run);
    let done = spine.committed == spine.items.len();
    while let Some(&(module, first, last)) = spine.modules.get(spine.handed) {
        if last > spine.committed || (last == spine.items.len() && !done) {
            break;
        }
        // Each module after the one at hand that the spine has not come to
        // starts where the run stands.
        let start = spine.entered[spine.handed].unwrap_or(now);
        let end = match spine.entered.get(spine.handed + 1) {
            Some(Some(counts)) => *counts,
            Some(None) => {
                spine.entered[spine.handed + 1] = Some(now);
                now
            }
            None => now,
        };
        let _ = first;
        let whole = Declared {
            module,
            globals: (start.globals, end.globals),
            type_cons: (start.type_cons, end.type_cons),
        };
        run.push_declared(whole);
        crate::top::in_own_region(run, |run| left(run, &whole, true));
        spine.handed += 1;
    }
    if let Some(&(module, first, _)) = spine.modules.get(spine.handed)
        && spine.committed > first
        && let (Some(start), Some(end)) = (
            spine.entered[spine.handed],
            spine.counts.get(spine.committed).copied().flatten(),
        )
    {
        let so_far = Declared {
            module,
            globals: (start.globals, end.globals),
            type_cons: (start.type_cons, end.type_cons),
        };
        crate::top::in_own_region(run, |run| left(run, &so_far, false));
    }
}

/// What the run takes in order: the batch of a process, or what is left of
/// one after an item of it was given to a process again.
enum Queued {
    Flight(Flight),
    Parked(Box<Parked>),
}

/// A batch the run is taking: what is left of it, with the names and
/// strings the run gave what its process made.
struct Parked {
    batch: Batch,
    tail: Tail,
    names: Vec<Name>,
    strings: Vec<StrId>,
    /// The bodies of this batch the run took as the process made them.
    taken: BTreeSet<GlobalId>,
    /// The first item not taken.
    from: usize,
    /// Whether the process made each item again with every body before it
    /// in: an item it made that does not hold is made here.
    again: bool,
}

/// Takes what is first in order.
fn take<'s>(
    run: &mut Elaboration<'s, 'static>,
    spine: &mut Spine,
    queued: Queued,
    left: &mut Left<'_, 's>,
    parallel: &mut Parallel,
) {
    match queued {
        Queued::Flight(flight) => take_flight(run, spine, &flight, left, parallel),
        Queued::Parked(parked) => go_on(run, spine, *parked, left, parallel),
    }
}

/// Waits for the process of one batch and takes its batch.
fn take_flight<'s>(
    run: &mut Elaboration<'s, 'static>,
    spine: &mut Spine,
    flight: &Flight,
    left: &mut Left<'_, 's>,
    parallel: &mut Parallel,
) {
    crate::process::wait_for(flight.pid);
    let batch: Option<Batch> = crate::shared::take_built(flight.slot);
    parallel.free.push(flight.slot);
    let Some(mut batch) = batch else {
        for &place in &flight.places {
            hand_on_to(run, spine, place, left);
            make_here(run, spine, place);
            settle(run, spine, place);
            run.made_ahead.here += 1;
        }
        hand_on(run, spine, left);
        return;
    };
    let tail = std::mem::replace(&mut batch.tail, empty_tail());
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
    let parked = Parked {
        batch,
        tail,
        names,
        strings,
        taken: BTreeSet::new(),
        from: 0,
        again: flight.again,
    };
    go_on(run, spine, parked, left, parallel);
}

/// Takes the items of a batch from the first not taken: each as the
/// process made it where every read it noted holds. The first that does
/// not hold is given to a process again, made with every body before it
/// in, and the rest of the batch waits behind it; one made so already is
/// made here.
fn go_on<'s>(
    run: &mut Elaboration<'s, 'static>,
    spine: &mut Spine,
    parked: Parked,
    left: &mut Left<'_, 's>,
    parallel: &mut Parallel,
) {
    let mut parked = parked;
    while parked.from < parked.batch.items.len() {
        let at = parked.from;
        parked.from += 1;
        let place = parked.batch.items[at].place;
        hand_on_to(run, spine, place, left);
        let done = &parked.batch.items[at];
        let holds = done
            .reads
            .iter()
            .all(|read| read_holds(run, &parked.taken, *read));
        let kind = takes_as_made(run, spine, done);
        if holds && kind {
            let made = (parked.names.as_slice(), parked.strings.as_slice());
            let brought = bring(
                run,
                spine,
                (&parked.batch, made, &mut parked.tail, at),
                parallel.faults,
            );
            if brought.is_ok() {
                if let Some(global) = parked.batch.items[at].global {
                    parked.taken.insert(global);
                }
                run.made_ahead.taken += 1;
                settle(run, spine, place);
                continue;
            }
        }
        // Made again in a process, with every body before it in, while the
        // run goes on with the spine.
        if !holds && !parked.again {
            let rest = parked.from < parked.batch.items.len();
            if again(run, spine, place, parallel) {
                if rest {
                    spine.flights.insert(1, Queued::Parked(Box::new(parked)));
                }
                run.made_ahead.again += 1;
                return;
            }
        }
        make_here(run, spine, place);
        settle(run, spine, place);
        run.made_ahead.here += 1;
    }
    hand_on(run, spine, left);
}

/// Forks a process that makes one item again, first in order. False where
/// none could be made.
fn again(
    run: &mut Elaboration<'_, 'static>,
    spine: &mut Spine,
    place: usize,
    parallel: &mut Parallel,
) -> bool {
    let Some(slot) = parallel.free.pop() else {
        return false;
    };
    let pid = match parallel.faults.fork || parallel.faults.again {
        true => None,
        false => crate::process::fork_pid(),
    };
    match pid {
        Some(0) => work(run, spine, &[place], slot, parallel.faults),
        Some(pid) => {
            let flight = Flight {
                pid,
                slot,
                places: vec![place],
                again: true,
            };
            spine.flights.push_front(Queued::Flight(flight));
            true
        }
        None => {
            parallel.free.push(slot);
            false
        }
    }
}

/// A tail that holds nothing, to stand in while the batch's is lent.
fn empty_tail() -> Tail {
    let mut store = lus_core::store::TermStore::new();
    let mark = store.mark();
    store.cut_back(mark)
}

/// Whether a read the process made still reads the same in the run, where
/// every item before the one that read it is final. A body is the same
/// only where the run took it from the same batch.
fn read_holds(run: &Elaboration<'_, '_>, taken: &BTreeSet<GlobalId>, read: Read) -> bool {
    let signature = run.ctx().cx().signature();
    match read {
        Read::Body(global, _) => taken.contains(&global),
        Read::Action(global, answer) => signature.is_action(global) == answer,
        Read::Assumed(global) => signature
            .global(global)
            .is_some_and(|decl| decl.body.is_some()),
    }
}

/// Whether the run takes an item as the process made it: a body over a
/// declaration that made no global, type former or constructor, and is no
/// name of the library.
fn takes_as_made(run: &Elaboration<'_, '_>, spine: &Spine, done: &Done) -> bool {
    let made = done.before.made(done.after);
    let (_, _, item) = spine.items[done.place];
    made[0] == 0
        && made[1] == 0
        && made[2] == 0
        && made[6] == 1
        && done.global.is_some()
        && !crate::top::is_known(run.ctx(), item)
}

/// The batch an item is brought from: the batch, the names and strings the
/// run gave what its process made, its store past the fork, and the place
/// of the item in it.
type From<'b> = (&'b Batch, (&'b [Name], &'b [StrId]), &'b mut Tail, usize);

/// Writes one item the process made into the run. Where it fails, nothing
/// it wrote stays: the run is as it was before, and makes the item itself.
///
/// # Cost
///
/// One [`crate::ctx::Ctx::checkpoint`] between two statements, where it
/// copies next to nothing, and what [`bring_into`] writes; a failure costs
/// one [`crate::ctx::Ctx::rewind`] more.
fn bring(
    run: &mut Elaboration<'_, 'static>,
    spine: &mut Spine,
    from: From<'_>,
    faults: Faults,
) -> Result<(), CoreError> {
    let stood = (Counts::of(run), run.ctx().cx().store().mark());
    let checkpoint = run.ctx_mut().checkpoint();
    let brought = bring_into(run, spine, from, faults);
    if brought.is_err() {
        run.ctx_mut().rewind(checkpoint);
        debug_assert_eq!(
            stood,
            (Counts::of(run), run.ctx().cx().store().mark()),
            "a body that failed as it was written in left something behind"
        );
    }
    brought
}

/// What [`bring`] does before it knows whether it fails.
fn bring_into(
    run: &mut Elaboration<'_, 'static>,
    spine: &mut Spine,
    (batch, (names, strings), tail, at): From<'_>,
    faults: Faults,
) -> Result<(), CoreError> {
    let done = &batch.items[at];
    let (_, _, item) = spine.items[done.place];
    let frontier = batch.frontier;
    let before = Counts::of(run);
    // What this item adds, at the run's next ids.
    let mut after = before;
    after.levels += done.after.levels - done.before.levels;
    after.edges += done.after.edges - done.before.edges;
    after.origins += done.after.origins - done.before.origins;
    after.definitions += 1;
    spine.ranges[done.place] = Some((before, after));
    // Its origins, each with its definition read in the run.
    let first_origin = (done.before.origins - frontier.origins) as usize;
    let last_origin = (done.after.origins - frontier.origins) as usize;
    for at in first_origin..last_origin {
        let (loc, definition, key) = batch.origins[at];
        let definition = match definition {
            Some(definition) => Some(map_definition(batch, &spine.ranges, definition)?),
            None => None,
        };
        run.ctx_mut().push_origin_site(loc, definition, key);
    }
    for _ in done.before.levels..done.after.levels {
        run.ctx_mut().levels_mut().fresh();
    }
    let origins = origin_map(run, batch, &spine.ranges, done.after.origins)?;
    let mut map = Map {
        batch,
        ranges: &spine.ranges,
        names,
        strings,
        origins: &origins,
    };
    let (Some(global), Some(decl)) = (done.global, done.decl) else {
        return Err(CoreError::BadId);
    };
    let store = run.ctx_mut().cx_mut().store_mut();
    let ty = tail.term_into(store, &mut map, decl.ty)?;
    if faults.import {
        return Err(CoreError::BadId);
    }
    let body = match decl.body {
        Some(body) => Some(tail.term_into(store, &mut map, body)?),
        None => None,
    };
    let global = map.global(global)?;
    let signature = run.ctx_mut().cx_mut().signature_mut();
    if signature.global(global).map(|decl| decl.ty) != Some(ty) {
        signature.set_global_ty(global, ty)?;
    }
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
    run: &Elaboration<'_, '_>,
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

/// In the forked process: the bodies of the batch, and what they made
/// built in the slot. It never returns.
fn work(
    run: &mut Elaboration<'_, 'static>,
    spine: &Spine,
    places: &[usize],
    slot: usize,
    faults: Faults,
) -> ! {
    if faults.lost {
        crate::process::exit_now()
    }
    std::panic::set_hook(Box::new(|_| {}));
    let worked = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        work_in(run, spine, places, slot);
    }));
    let _ = worked;
    crate::process::exit_now()
}

fn work_in(run: &mut Elaboration<'_, 'static>, spine: &Spine, places: &[usize], slot: usize) {
    let counts = Counts::of(run);
    let store = run.ctx().cx().store().mark();
    let mut done = Vec::with_capacity(places.len());
    lus_core::watch::resume(true);
    // What the spine declared from the batch on stands, for the batch, as
    // the run in order has it: with no body yet, read as any global.
    let first = places.first().copied().unwrap_or(0);
    for place in first..spine.next {
        let (_, _, item) = spine.items[place];
        if spine.state[place] == State::Declared
            && let Some(global) = run.ctx().global_of_item(item)
        {
            lus_core::watch::unwatch(global);
        }
    }
    for &place in places {
        let one = one(run, spine, place);
        // The run may make this body again and differ: what reads it is
        // noted.
        if let Some(global) = one.global {
            lus_core::watch::watch(global, false, false);
        }
        done.push(one);
    }
    lus_core::watch::stop();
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
    });
    let built = Box::into_raw(built);
    if crate::shared::end() {
        crate::shared::publish(slot, built);
    }
}

/// One body made in the process, over the declaration, and what it left.
fn one(run: &mut Elaboration<'_, 'static>, spine: &Spine, place: usize) -> Done {
    let (at, stmt, item) = spine.items[place];
    in_module(run, item);
    run.ctx_mut().set_statement(at);
    let before = Counts::of(run);
    let diagnostics = run.diagnostics().len();
    let not_checked = run.not_checked().len();
    run.ctx_mut().set_over_own_declaration(spine.own[place]);
    crate::top::in_own_region(run, |run| crate::top::item_statement(run, item, stmt));
    run.ctx_mut().set_over_own_declaration(false);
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
