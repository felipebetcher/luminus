//! Definitions elaborated ahead of the ones before them, each in a process
//! of its own forked from the run, and what that run would have made of
//! them compared with what the run in order makes.
//!
//! A process for item `k`, forked where the run stands before item `c`,
//! makes the items `c..k` as declarations only, as forward declarations
//! are (`Ctx::set_declarations_only`), then item `k` whole, and notes every
//! read of the bodies and of the actions of those declarations
//! (`lus_core::watch`). It writes what item `k` made, as text that does not
//! depend on ids ([`crate::dump::print_made`]), and what it read.

use std::fmt::Write as _;
use std::time::Instant;

use lus_core::ids::GlobalId;
use lus_core::watch::Read;
use lus_syntax::ast::StmtId;

use crate::items::ItemRef;
use crate::session::ModuleId;
use crate::top::Elaboration;

/// The processes of one run, as the environment asks: `LUS_AHEAD_CHECK` is
/// how many items ahead each one elaborates, `LUS_AHEAD_DIR` where each
/// writes, and `LUS_AHEAD_JOBS` how many run at once.
pub(crate) struct Ahead {
    /// How many items ahead.
    distance: usize,
    /// Where the files go.
    dir: String,
    /// How many processes may run at once.
    jobs: usize,
    /// How many run now.
    running: usize,
}

/// What the run held before one item: what the item added is read past it.
#[derive(Clone, Copy)]
pub(crate) struct Before {
    globals: u32,
    type_cons: u32,
    diagnostics: usize,
    not_checked: usize,
    started: Option<Instant>,
}

impl Before {
    /// The run as it stands now.
    pub(crate) fn of(run: &Elaboration) -> Before {
        let signature = run.ctx().cx().signature();
        Before {
            globals: signature.global_count(),
            type_cons: signature.type_con_count(),
            diagnostics: run.diagnostics().len(),
            not_checked: run.not_checked().len(),
            started: Some(Instant::now()),
        }
    }
}

impl Ahead {
    /// The processes the environment asks for, if any.
    pub(crate) fn from_env() -> Option<Ahead> {
        let distance = std::env::var("LUS_AHEAD_CHECK").ok()?.parse().ok()?;
        let dir = std::env::var("LUS_AHEAD_DIR").ok()?;
        let jobs = std::env::var("LUS_AHEAD_JOBS")
            .ok()
            .and_then(|jobs| jobs.parse().ok())
            .unwrap_or(3);
        Some(Ahead {
            distance,
            dir,
            jobs,
            running: 0,
        })
    }

    /// Forks the process for the item `distance` past `at`, where the run
    /// stands before item `at` of `items`. The process never returns.
    pub(crate) fn fork_for(
        &mut self,
        run: &mut Elaboration,
        module: ModuleId,
        items: &[(u32, StmtId, ItemRef)],
        at: usize,
    ) {
        let target = at + self.distance;
        if target >= items.len() {
            return;
        }
        while self.running >= self.jobs {
            process::wait_one();
            self.running -= 1;
        }
        if !process::fork_here() {
            self.running += 1;
            return;
        }
        let text = ahead(run, items, at, target);
        let path = format!("{}/{}.{}.ahead", self.dir, module.index(), target);
        let _ = std::fs::write(path, text);
        process::exit_now();
    }

    /// Writes what the run in order made of item `at`.
    pub(crate) fn write_in_order(
        &self,
        run: &Elaboration,
        module: ModuleId,
        item: ItemRef,
        at: usize,
        before: Before,
    ) {
        let elapsed = before
            .started
            .map_or(0, |started| started.elapsed().as_micros());
        let mut text = format!("time {elapsed}\n");
        text.push_str(&made(run, item, before));
        let path = format!("{}/{}.{}.order", self.dir, module.index(), at);
        let _ = std::fs::write(path, text);
    }

    /// Waits for every process.
    pub(crate) fn finish(&mut self) {
        while self.running > 0 {
            process::wait_one();
            self.running -= 1;
        }
    }
}

/// In the forked process: the items `at..target` as declarations, then
/// `target` whole.
fn ahead(
    run: &mut Elaboration,
    items: &[(u32, StmtId, ItemRef)],
    at: usize,
    target: usize,
) -> String {
    let mut out = String::new();
    run.ctx_mut().set_declarations_only(true);
    lus_core::watch::start();
    let mut assumed: Vec<Read> = Vec::new();
    for (place, &(statement, stmt, item)) in items.iter().enumerate().take(target).skip(at) {
        run.ctx_mut().set_statement(statement);
        let before = Before::of(run);
        crate::top::item_statement(run, item, stmt);
        let stopped = run.ctx_mut().take_was_declared_only();
        let reads = lus_core::watch::take();
        // A declaration stands for a body that comes later; a definition
        // made whole that read a declaration may differ from the one the
        // run in order makes.
        // What a declaration was read as is checked with the rest of the
        // reads where the item is taken.
        let tainted = reads.iter().any(|read| matches!(read, Read::Body(..)));
        assumed.extend(reads.iter().filter(|read| !matches!(read, Read::Body(..))));
        let mut made_here: Vec<GlobalId> = (before.globals
            ..run.ctx().cx().signature().global_count())
            .map(GlobalId::new)
            .collect();
        made_here.extend(run.ctx().global_of_item(item));
        let function = match run.ctx().stmt(stmt) {
            lus_syntax::ast::Stmt::Def {
                value: Some(value), ..
            } => crate::top::written_as_function(run.ctx(), value),
            _ => false,
        };
        if stopped || tainted {
            for global in made_here {
                lus_core::watch::watch(global, stopped, function);
            }
        }
        let _ = writeln!(out, "prefix {place} declared {stopped} tainted {tainted}");
        for read in &reads {
            let _ = writeln!(out, "  taint {read:?}");
        }
        for line in made(run, item, before).lines() {
            let _ = writeln!(out, "  {line}");
        }
    }
    run.ctx_mut().set_declarations_only(false);
    let (statement, stmt, item) = items[target];
    run.ctx_mut().set_statement(statement);
    let before = Before::of(run);
    crate::top::item_statement(run, item, stmt);
    let mut reads = lus_core::watch::take();
    lus_core::watch::stop();
    reads.extend(assumed);
    let elapsed = before
        .started
        .map_or(0, |started| started.elapsed().as_micros());
    let _ = writeln!(out, "time {elapsed}");
    for read in reads {
        let signature = run.ctx().cx().signature();
        let name = |global: GlobalId| {
            signature
                .global(global)
                .map_or(String::new(), |decl| run.ctx().text_of(decl.name))
        };
        match read {
            Read::Body(global, at) => {
                let _ = writeln!(
                    out,
                    "read body {} {}:{}",
                    name(global),
                    at.file(),
                    at.line()
                );
            }
            Read::Action(global, answer) => {
                let _ = writeln!(out, "read action {} {answer}", name(global));
            }
            Read::Assumed(global) => {
                let _ = writeln!(out, "read assumed {}", name(global));
            }
        }
    }
    out.push_str("made\n");
    out.push_str(&made(run, item, before));
    out
}

/// What one item made, past what the run held before it.
fn made(run: &Elaboration, item: ItemRef, before: Before) -> String {
    let signature = run.ctx().cx().signature();
    let mut globals: Vec<GlobalId> = (before.globals..signature.global_count())
        .map(GlobalId::new)
        .collect();
    if let Some(global) = run.ctx().global_of_item(item)
        && global.index() < before.globals
    {
        globals.insert(0, global);
    }
    let mut out =
        crate::dump::print_made(run, &globals, before.type_cons..signature.type_con_count());
    for diagnostic in &run.diagnostics()[before.diagnostics..] {
        let _ = writeln!(out, "diagnostic {diagnostic:?}");
    }
    for not_checked in &run.not_checked()[before.not_checked..] {
        let _ = writeln!(out, "not checked {not_checked:?}");
    }
    let _ = writeln!(out, "failed {}", run.failed(item));
    let _ = writeln!(out, "absent {}", run.ctx().is_absent(item));
    if let Some(fuels) = run.fuels().of(item) {
        let _ = writeln!(out, "fuels {fuels:?}");
    }
    out
}

/// Processes: a fork of this one, its end, and the wait for one.
#[allow(unsafe_code)]
pub(crate) mod process {
    unsafe extern "C" {
        fn fork() -> i32;
        fn _exit(status: i32) -> !;
        fn waitpid(pid: i32, status: *mut i32, options: i32) -> i32;
    }

    /// Forks this process. True in the child, false in the parent, and
    /// false where no child could be made (the parent goes on alone).
    pub(super) fn fork_child() -> Option<bool> {
        // SAFETY: `fork` takes no argument. The child holds only the thread
        // that forked; it touches no lock another thread may hold but the
        // allocator's, which jemalloc takes and gives back around a fork
        // (its `pthread_atfork` handlers), and it ends with `_exit`, so no
        // destructor or handler of the parent runs in it.
        let pid = unsafe { fork() };
        match pid {
            0 => Some(true),
            pid if pid > 0 => Some(false),
            _ => None,
        }
    }

    /// The same, as a flag.
    pub(super) fn fork_here() -> bool {
        fork_child().unwrap_or(false)
    }

    /// Forks this process: `Some(0)` in the child, the child's id in the
    /// parent, and `None` where no child could be made.
    pub(crate) fn fork_pid() -> Option<i32> {
        // SAFETY: as in `fork_child`.
        let pid = unsafe { fork() };
        (pid >= 0).then_some(pid)
    }

    /// Waits for one child to end.
    pub(crate) fn wait_for(pid: i32) {
        let mut status = 0;
        // SAFETY: `status` is a live `i32` the call writes once; `pid` is a
        // child of this process and `0` blocks until it ends.
        let _ = unsafe { waitpid(pid, &raw mut status, 0) };
    }

    /// Ends the child at once, with no destructor, no handler of `atexit`
    /// and no flush of buffers it shares with its parent.
    pub(crate) fn exit_now() -> ! {
        // SAFETY: `_exit` takes a status and never returns; it is safe in a
        // forked child, where `exit` would run the parent's handlers.
        unsafe { _exit(0) }
    }

    /// Waits for any one child to end.
    pub(super) fn wait_one() {
        let mut status = 0;
        // SAFETY: `status` is a live `i32` the call writes once; `-1` asks
        // for any child and `0` blocks until one ends.
        let _ = unsafe { waitpid(-1, &raw mut status, 0) };
    }
}
