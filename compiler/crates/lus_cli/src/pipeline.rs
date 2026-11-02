//! The passes over the core and the kernel on threads of their own, a few
//! definitions behind the elaborator.
//!
//! What a top-level statement made is final once the elaborator leaves it:
//! a statement rewinds and overwrites only what it made, and no module is
//! elaborated before one it imports. Only a forward declaration waits for
//! its body. So a module so far in which nothing waits is closed: nothing
//! in it mentions what is not final, and no cycle reaches past it. On such
//! a piece the elaborator fills the table of actions, which it reads back
//! (`lus_elab::passes::hand`), and every term added since the piece before
//! is copied to the thread of the passes. That thread holds a whole copy
//! of the store, runs the passes over the piece on it
//! (`lus_elab::passes::Beside`), and copies on to the kernel's thread what
//! the kernel reads, with the signature and the tables of the passes as
//! they stand; the kernel checks the piece there. A piece is handed over at
//! the end of each module, and inside one once the store has grown enough
//! to be worth a copy of the signature.
//!
//! The passes beside are a guess too. Only the elaborator can place what
//! they refuse, so when they refuse anything, or their copy cannot follow
//! the run, every pass runs again on the elaborator's thread at the end,
//! and the run reports what it would with no thread.
//!
//! The kernel's copy holds only what the kernel reads: the nodes, term
//! lists and telescopes that the signature reaches for the piece
//! (`roots_of`), and no origins, since the kernel reads a place only to
//! report a refusal. A copy asked for what it does not hold says so, and
//! its answer does not count. A refusal is a fault of the compiler, so it
//! is rare, and the kernel then runs again here on the whole run, which
//! knows every place.
//!
//! The kernel's thread is a guess, and its answer counts only when it is the answer
//! the kernel gives at the end on the whole run (`lang.md` section 8):
//!
//! - the run ends with no error, since the kernel runs on no other;
//! - every copy was a prefix of the core at the end: no list of the store
//!   was cut back and no node overwritten below a copy, and each signature
//!   extends the one before on every global checked so far
//!   (`Signature::extends_up_to`): a global declared ahead of its body, past
//!   them, may get its body later, and nothing checked mentions it;
//! - the signature and the tables of the passes at the end are the last
//!   ones sent;
//! - the run was not made again from the start, and the globals and the
//!   `main`s the thread checked are those of the run;
//! - the kernel refused nothing there, and asked the copy for nothing it
//!   does not hold.
//!
//! Then each global was checked against what the kernel would read of it at
//! the end. Otherwise the thread's answer is dropped and the kernel runs at
//! the end, as it would with no thread.
//!
//! The kernel's thread starts helpers, one for each kernel past the first.
//! The kernels share one copy of the store: the thread adds the terms of
//! each piece the thread of the passes sends it, once no kernel reads the
//! copy, and hands the rest of the piece to every helper. Each kernel
//! checks the share of its globals that a `lus_kernel::Deal` gives it, the
//! same deal in each. At the end the helpers hand over their levels and
//! refusals, and the thread reads the levels of all as one graph.

use std::panic;
use std::sync::{Arc, Once, PoisonError, RwLock, mpsc};
use std::thread;

use lus_core::check::CheckInfo;
use lus_core::ids::{GlobalId, Name, TypeConId};
use lus_core::signature::Signature;
use lus_core::store::{Reached, Roots, StoreAdded, StoreCopy, StoreDelta, StoreMark};
use lus_diag::diagnostic::Diagnostic;
use lus_elab::Session;
use lus_elab::passes::{Beside, Handed, Passed};
use lus_elab::top::{Declared, Elaboration};
use lus_kernel::{Checking, Refusal};

use crate::BIG_STACK;

/// What the kernel answers on a whole run.
pub(crate) type Answer = Result<(), Vec<Refusal>>;

/// How many nodes the store grows by, at least, between two pieces handed
/// over inside a module: a count, so that one program is cut alike on every
/// machine.
const PIECE: usize = 1 << 15;

/// The name of the kernel's thread, by which its panics are known.
const KERNEL_THREAD: &str = "lus kernel";

/// The name of the thread of the passes, by which its panics are known.
const PASSES_THREAD: &str = "lus passes";

/// The side of the run that elaborates: it hands each closed piece to the
/// thread of the passes as it is left, which hands it on to the kernel's,
/// and asks for the tables of the passes and the kernel's answer at the
/// end.
pub(crate) struct Pipeline {
    /// Where pieces go. `None` once the passes there can no longer follow
    /// the run, and then nothing more is sent.
    to_passes: Option<mpsc::Sender<ToPasses>>,
    /// Whether the run hands its pieces over ([`Pipeline::beside`]): it
    /// had a thread for the passes when it started, even if that thread
    /// was stopped since.
    handing: bool,
    /// Whether the kernel's answer can still count, and pieces still go on
    /// to it.
    kernel: bool,
    /// Where the kernel's answer comes back.
    answer: Option<thread::JoinHandle<Option<Answer>>>,
    /// Where the store stood when the last piece was copied.
    mark: StoreMark,
    /// Where the run stood then: the modules it had left and the globals
    /// it held. A run made again from the start stands before.
    at: (usize, u32),
    /// How many nodes the store grows by, at least, between two pieces
    /// inside a module.
    piece: usize,
}

/// What the elaborator sends the thread of the passes.
enum ToPasses {
    /// One closed piece, with the terms added since the piece before.
    Piece(Box<Piece>),
    /// Every piece was sent: the tables of the passes, when they refused
    /// nothing, go back on the channel given.
    Done(mpsc::Sender<Option<CheckInfo>>),
    /// The run ended with no error: for the kernel.
    End(Box<End>),
}

/// One closed piece, as the elaborator left it.
struct Piece {
    /// Every term added since the piece before, origins and all.
    added: StoreAdded,
    /// What the passes read of the run besides the terms.
    handed: Handed,
    /// What the kernel reads besides, while its answer can count.
    kernel: Option<ForKernel>,
}

/// What the kernel reads of a piece that the passes do not give.
struct ForKernel {
    /// The signature, whole, with the table of actions filled.
    signature: Signature,
    /// The globals of the piece that are `main` (`lang.md` 4.2).
    mains: Vec<GlobalId>,
}

/// What the thread of the passes sends the kernel's.
enum Message {
    /// One module, as the elaborator and the passes left it.
    Module(Box<Module>),
    /// The run ended with no error: what the thread's answer has to agree
    /// with.
    End(Box<End>),
}

/// One module and the core as it stood when the elaborator left it.
struct Module {
    /// The terms the kernel reads that the copy does not hold yet, with no
    /// origins.
    delta: StoreDelta,
    /// The signature, whole, with the table of actions the passes filled.
    signature: Signature,
    /// The tables of the passes, whole.
    info: CheckInfo,
    /// The globals and the type formers of the module.
    declared: Declared,
    /// The globals of the module that are `main` (`lang.md` 4.2).
    mains: Vec<GlobalId>,
}

/// The run as it ended.
struct End {
    /// The signature.
    signature: Signature,
    /// The tables of the passes.
    info: CheckInfo,
    /// Every global the kernel checks, in order.
    globals: Vec<GlobalId>,
    /// Every `main`.
    mains: Vec<GlobalId>,
}

impl Pipeline {
    /// Starts the threads. With no thread to be had, the passes and the
    /// kernel run on the run as it ends.
    pub(crate) fn start() -> Pipeline {
        Pipeline::start_with(PIECE)
    }

    /// The same, with pieces inside a module once the store has grown by
    /// `piece` nodes.
    fn start_with(piece: usize) -> Pipeline {
        quiet_thread_panics();
        let (to_kernel, from_passes) = mpsc::channel();
        let kernel = thread::Builder::new()
            .name(KERNEL_THREAD.to_string())
            .stack_size(BIG_STACK)
            .spawn(move || check_as_left(&from_passes));
        let Ok(answer) = kernel else {
            return Pipeline::stopped();
        };
        let (to_passes, from_main) = mpsc::channel();
        let passes = thread::Builder::new()
            .name(PASSES_THREAD.to_string())
            .stack_size(BIG_STACK)
            .spawn(move || pass_as_left(&from_main, to_kernel));
        match passes {
            Ok(_) => Pipeline {
                to_passes: Some(to_passes),
                handing: true,
                kernel: true,
                answer: Some(answer),
                mark: StoreMark::default(),
                at: (0, 0),
                piece,
            },
            Err(_) => Pipeline::stopped(),
        }
    }

    /// A pipeline with no thread: the passes run on the elaborator's
    /// thread, and the kernel at the end.
    pub(crate) fn stopped() -> Pipeline {
        Pipeline {
            to_passes: None,
            handing: false,
            kernel: false,
            answer: None,
            mark: StoreMark::default(),
            at: (0, 0),
            piece: PIECE,
        }
    }

    /// Whether pieces go to a thread of the passes: [`Pipeline::left`]
    /// takes what [`lus_elab::passes::hand`] gives. Otherwise the passes run
    /// on the elaborator's thread ([`lus_elab::passes::part`]). A run that
    /// started handing its pieces over goes on handing them, though the
    /// thread stopped: the passes then all run again at the end.
    pub(crate) fn beside(&self) -> bool {
        self.handing
    }

    /// Whether a piece is worth handing over now: the module is whole, or
    /// the store grew by [`PIECE`] nodes since the last piece. Each piece
    /// costs a copy of the signature, so a definition that adds little
    /// waits for the next one.
    pub(crate) fn wants(&self, run: &Elaboration, whole: bool) -> bool {
        let nodes = run.ctx().cx().store().term_count() as usize;
        whole || (self.to_passes.is_some() && nodes >= self.mark.terms().saturating_add(self.piece))
    }

    /// Hands to the thread of the passes the piece of a module the
    /// elaborator just left, with every term added since the piece before.
    /// A store that went back below that piece stops the thread: the copy
    /// could not follow. An error of the run, or a run made again from the
    /// start, stops the kernel: its answer would not count.
    pub(crate) fn left(&mut self, session: &Session, run: &mut Elaboration, handed: Handed) {
        if self.to_passes.is_none() {
            return;
        }
        let at = (run.declared().len(), handed.piece.globals.1);
        let made_again = at < self.at;
        self.at = at;
        let failed = !session.diagnostics().is_empty() || !run.diagnostics().is_empty();
        let added = run.ctx_mut().cx_mut().store_mut().added_since(self.mark);
        let (Some(added), false) = (added, made_again) else {
            self.stop();
            return;
        };
        self.mark = run.ctx().cx().store().mark();
        if failed {
            self.kernel = false;
        }
        let kernel = self.kernel.then(|| {
            let ctx = run.ctx();
            let globals = handed.piece.globals.0..handed.piece.globals.1;
            ForKernel {
                signature: ctx.cx().signature().clone(),
                mains: run
                    .definitions()
                    .iter()
                    .filter(|defined| globals.contains(&defined.global.index()))
                    .filter(|defined| ctx.text_of(defined.name) == "main")
                    .map(|defined| defined.global)
                    .collect(),
            }
        });
        let piece = Piece {
            added,
            handed,
            kernel,
        };
        self.send(ToPasses::Piece(Box::new(piece)));
    }

    /// Ends the passes of the run: with the tables the thread filled when
    /// it followed every piece and refused nothing, and otherwise every
    /// pass runs again here (`lus_elab::passes::finish_beside`). Then
    /// gives what the passes refused. A run with no thread passed its
    /// pieces as the elaborator left them, and only what is left runs
    /// here. A thread stopped on the way, as a run made again from the
    /// start stops it, gives no tables.
    pub(crate) fn passes(&mut self, run: &mut Elaboration, passed: Passed) -> Vec<Diagnostic> {
        if !self.handing {
            return lus_elab::passes::finish(run, passed);
        }
        let (reply, tables) = mpsc::channel();
        let sent = self
            .to_passes
            .as_ref()
            .is_some_and(|to_passes| to_passes.send(ToPasses::Done(reply)).is_ok());
        let beside = match sent {
            true => tables.recv().ok().flatten(),
            false => None,
        };
        if beside.is_none() {
            self.stop();
        }
        lus_elab::passes::finish_beside(run, passed, beside)
    }

    /// The kernel's answer on the run as it ended, or `None` where it does
    /// not count and the kernel has to run on the whole run.
    pub(crate) fn end(
        mut self,
        run: &mut Elaboration,
        globals: &[GlobalId],
        mains: &[GlobalId],
    ) -> Option<Answer> {
        if !self.kernel {
            self.stop();
            return None;
        }
        self.to_passes.as_ref()?;
        // What the passes added at the end is no part of what the kernel
        // reads; what counts is that nothing copied changed.
        if run
            .ctx_mut()
            .cx_mut()
            .store_mut()
            .added_since(self.mark)
            .is_none()
        {
            self.stop();
            return None;
        }
        let end = End {
            signature: run.ctx().cx().signature().clone(),
            info: run.check_info().clone(),
            globals: globals.to_vec(),
            mains: mains.to_vec(),
        };
        self.send(ToPasses::End(Box::new(end)));
        self.to_passes = None;
        // A panic of the thread says nothing the kernel run here would not
        // say again, and the run reports that one.
        self.answer.take()?.join().ok().flatten()
    }

    /// Sends to the thread of the passes, and stops it if it is gone.
    fn send(&mut self, message: ToPasses) {
        let sent = self
            .to_passes
            .as_ref()
            .is_some_and(|to_passes| to_passes.send(message).is_ok());
        if !sent {
            self.stop();
        }
    }

    /// Tells the threads to stop after the piece at hand, and forgets
    /// them: nothing waits for them.
    fn stop(&mut self) {
        self.to_passes = None;
        self.kernel = false;
        self.answer = None;
    }
}

/// The thread of the passes: a whole copy of the store, the passes over
/// each piece on it (`lus_elab::passes::Beside`), and the copy the kernel
/// reads, made from it. A piece the passes refused anything in, or one the
/// copy could not follow, stops the kernel's thread: the kernel runs only
/// on a run with no error, and the passes then run again on the
/// elaborator's thread.
fn pass_as_left(from_main: &mpsc::Receiver<ToPasses>, to_kernel: mpsc::Sender<Message>) {
    let mut beside = Beside::default();
    let mut to_kernel = Some(to_kernel);
    let mut mark = StoreMark::default();
    let mut reached = Reached::default();
    while let Ok(message) = from_main.recv() {
        match message {
            ToPasses::Piece(piece) => {
                let Piece {
                    added,
                    handed,
                    kernel,
                } = *piece;
                let declared = handed.piece;
                let clean = beside.piece(added, handed);
                let (Some(kernel), true, Some(sender)) = (kernel, clean, to_kernel.as_ref()) else {
                    to_kernel = None;
                    continue;
                };
                let roots = roots_of(&kernel.signature, &declared);
                let store = beside.store_mut();
                let Some(delta) = store.delta_since(mark, &roots, &mut reached) else {
                    to_kernel = None;
                    continue;
                };
                mark = store.mark();
                let module = Module {
                    delta,
                    signature: kernel.signature,
                    info: beside.info().clone(),
                    declared,
                    mains: kernel.mains,
                };
                if sender.send(Message::Module(Box::new(module))).is_err() {
                    to_kernel = None;
                }
            }
            ToPasses::Done(reply) => {
                let tables = std::mem::take(&mut beside).finish();
                let _ = reply.send(tables);
            }
            ToPasses::End(end) => {
                if let Some(sender) = to_kernel.take() {
                    let _ = sender.send(Message::End(end));
                }
                return;
            }
        }
    }
}

/// Where the copy of a piece starts reading: what the signature names for
/// its globals and its type formers, and the proofs the library's names give
/// on literals. The kernel reads what these reach and nothing else of the
/// store; a copy that is asked for more says so, and its answer does not
/// count.
/// The roots of every global and every type of the signature: what a later
/// reader of the run can reach.
pub(crate) fn roots_of_all(signature: &Signature) -> Roots {
    let globals = (0, signature.global_count());
    roots_in(signature, globals, (0, signature.type_con_count()))
}

fn roots_of(signature: &Signature, piece: &Declared) -> Roots {
    roots_in(signature, piece.globals, piece.type_cons)
}

/// The roots of the globals and the types in these ranges.
fn roots_in(signature: &Signature, globals: (u32, u32), type_cons: (u32, u32)) -> Roots {
    let mut roots = Roots::default();
    for at in globals.0..globals.1 {
        let id = GlobalId::new(at);
        if let Some(decl) = signature.global(id) {
            roots.terms.push(decl.ty);
            roots.terms.extend(decl.body);
        }
        if let Some(cell) = signature.static_cell(id) {
            roots.terms.extend([cell.ty, cell.value]);
        }
    }
    for at in type_cons.0..type_cons.1 {
        let Some(decl) = signature.type_con(TypeConId::new(at)) else {
            continue;
        };
        roots.telescopes.extend([decl.params, decl.indices]);
        for ctor in &decl.ctors {
            if let Some(ctor) = signature.ctor(*ctor) {
                roots.telescopes.push(ctor.fields);
                roots.lists.push(ctor.result_indices);
            }
        }
    }
    let equations = signature.builtins().equations;
    roots.decided.extend(
        [equations.lt_yes, equations.lt_no, equations.eq_no]
            .into_iter()
            .chain(equations.misses)
            .flatten(),
    );
    roots
}

/// Keeps the hook of a panic quiet on the threads of the passes and of the
/// kernel. Their answers are guesses: when one panics, the passes or the
/// kernel run again on the whole run, and a panic there is the one the run
/// reports, once.
fn quiet_thread_panics() {
    static QUIET: Once = Once::new();
    QUIET.call_once(|| {
        let before = panic::take_hook();
        panic::set_hook(Box::new(move |info| {
            let name = thread::current().name().map(str::to_string);
            if name.as_deref() != Some(KERNEL_THREAD) && name.as_deref() != Some(PASSES_THREAD) {
                before(info);
            }
        }));
    });
}

/// The thread: the copy of the core and the kernel, a module at a time.
/// `None` when its answer would not be the kernel's on the whole run.
fn check_as_left(from_main: &mpsc::Receiver<Message>) -> Option<Answer> {
    let count = kernel_count();
    let store = Arc::new(RwLock::new(StoreCopy::new()));
    let mut helpers = Vec::new();
    for index in 1..count {
        let (to_helper, from_here) = mpsc::channel::<Arc<Shown>>();
        let shared = Arc::clone(&store);
        let started = thread::Builder::new()
            .name(KERNEL_THREAD.to_string())
            .stack_size(BIG_STACK)
            .spawn(move || help(&from_here, shared, index, count));
        helpers.push((to_helper, started.ok()?));
    }
    let mut copy = Copy::dealt(store, 0, count);
    loop {
        match from_main.recv().ok()? {
            Message::Module(module) => {
                let shown = Arc::new(copy.take_in(*module)?);
                for (to_helper, _) in &helpers {
                    to_helper.send(Arc::clone(&shown)).ok()?;
                }
                copy.module(&shown)?;
            }
            Message::End(end) => {
                let mut handed = Vec::new();
                for (to_helper, helper) in helpers {
                    drop(to_helper);
                    handed.push(helper.join().ok().flatten()?);
                }
                return copy.end(*end, handed);
            }
        }
    }
}

/// How many kernels check a program at once when nothing says otherwise.
const KERNELS: usize = 4;

/// How many kernels check a program at once: `LUS_X_THREADS`, [`KERNELS`]
/// when it is not set. A count, never the cores of the machine, so that one
/// program is dealt alike everywhere.
pub(crate) fn kernel_count() -> usize {
    std::env::var("LUS_X_THREADS")
        .ok()
        .and_then(|count| count.parse().ok())
        .unwrap_or(KERNELS)
        .clamp(1, 64)
}

/// A kernel beside the first: its share of each module, then what it hands
/// over once the modules stop. `None` when its answer cannot count.
fn help(
    from: &mpsc::Receiver<Arc<Shown>>,
    store: Arc<RwLock<StoreCopy>>,
    index: usize,
    count: usize,
) -> Option<lus_kernel::Handed> {
    let mut copy = Copy::dealt(store, index, count);
    while let Ok(shown) = from.recv() {
        copy.module(&shown)?;
    }
    Some(copy.checking.hand_over())
}

/// One module as every kernel reads it, once its terms are in the copy of
/// the store they share: [`Module`] but its delta.
struct Shown {
    /// The signature, whole, with the table of actions the passes filled.
    signature: Arc<Signature>,
    /// The tables of the passes, whole.
    info: Arc<CheckInfo>,
    /// The globals and the type formers of the module.
    declared: Declared,
    /// The globals of the module that are `main` (`lang.md` 4.2).
    mains: Vec<GlobalId>,
}

/// What a kernel holds.
///
/// The kernels share one copy of the store. The first kernel adds each
/// module's terms to it, and waits to do so until no kernel reads it: a
/// kernel holds the copy for reading while it checks its share of a module.
/// A kernel that comes to a module late reads a copy that holds more than
/// that module, which reads the same: a copy only ever grows, under the ids
/// of the store.
#[derive(Default)]
struct Copy {
    /// Which of the kernels this is, and how many there are.
    dealt: (usize, usize),
    /// How the globals are dealt to the kernels, the same in each.
    deal: Option<lus_kernel::Deal>,
    /// The copy of the store, one for every kernel.
    store: Arc<RwLock<StoreCopy>>,
    /// The signature as last sent.
    signature: Arc<Signature>,
    /// The tables of the passes as last sent.
    info: Arc<CheckInfo>,
    /// What the kernel computed and refused so far.
    checking: Checking,
    /// The globals checked, in order.
    globals: Vec<GlobalId>,
    /// The `main`s met so far.
    mains: Vec<GlobalId>,
}

impl Copy {
    /// The copy of kernel `index` of `count`, over the copy of the store
    /// the kernels share.
    fn dealt(store: Arc<RwLock<StoreCopy>>, index: usize, count: usize) -> Copy {
        Copy {
            dealt: (index, count),
            deal: (count > 1).then(|| lus_kernel::Deal::new(count)),
            store,
            ..Copy::default()
        }
    }

    /// Adds the terms of one module to the copy of the store, and gives
    /// what every kernel reads of it besides. `None` when the copy is not a
    /// prefix of the run. Only the first kernel calls it.
    ///
    /// # Cost
    ///
    /// One [`Signature::extends_up_to`] and one [`StoreCopy::apply`], once
    /// no kernel reads the copy.
    fn take_in(&self, module: Module) -> Option<Shown> {
        let Module {
            delta,
            signature,
            info,
            declared,
            mains,
        } = module;
        // Before the first global is checked, nothing read can have changed.
        // A global past the ones checked may have been declared ahead of its
        // definition, and given its body since: no global checked mentions
        // it.
        let checked = self
            .globals
            .iter()
            .map(|global| global.index() as usize + 1)
            .max()
            .unwrap_or(0);
        let kept = self.globals.is_empty() || signature.extends_up_to(&self.signature, checked);
        let mut store = self.store.write().unwrap_or_else(PoisonError::into_inner);
        if !kept || !store.apply(delta) {
            return None;
        }
        Some(Shown {
            signature: Arc::new(signature),
            info: Arc::new(info),
            declared,
            mains,
        })
    }

    /// Checks this kernel's share of one module. `None` when the kernel
    /// refused a global, or asked the copy for what it does not hold: a
    /// refusal is placed where the whole run is known.
    fn module(&mut self, shown: &Shown) -> Option<()> {
        self.signature = Arc::clone(&shown.signature);
        self.info = Arc::clone(&shown.info);
        self.mains.extend(shown.mains.iter().copied());
        let declared = shown.declared;
        let globals: Vec<GlobalId> = (declared.globals.0..declared.globals.1)
            .map(GlobalId::new)
            .collect();
        let store = self.store.read().unwrap_or_else(PoisonError::into_inner);
        let some_value = self.signature.builtins().some_value;
        let some_value = |name: Name| Some(name) == some_value;
        let mine = match self.deal.as_mut() {
            Some(deal) => {
                let owners = deal.module(&*store, &self.signature, &self.info, &globals);
                lus_kernel::share_of(&globals, &owners, self.dealt.0)
            }
            None => globals.clone(),
        };
        self.checking.module(
            &*store,
            &self.signature,
            &self.info,
            &mine,
            &some_value,
            &self.mains,
        );
        self.globals.extend(globals);
        (!self.checking.refused() && !store.missed()).then_some(())
    }

    /// The answer, when the run ended as the copy says and the kernel
    /// refused nothing.
    fn end(mut self, end: End, handed: Vec<lus_kernel::Handed>) -> Option<Answer> {
        let store = Arc::clone(&self.store);
        let store = store.read().unwrap_or_else(PoisonError::into_inner);
        let agrees = !store.missed()
            && end.signature.extends(&self.signature)
            && self.signature.global_count() == end.signature.global_count()
            && end.info == *self.info
            && end.globals == self.globals
            && end.mains == self.mains;
        if !agrees {
            return None;
        }
        for one in handed {
            self.checking.take_in(one);
        }
        if self.dealt.1 > 1 {
            self.checking.set_globals(self.globals.clone());
        }
        let some_value = self.signature.builtins().some_value;
        let some_value = |name: Name| Some(name) == some_value;
        let answer = self.checking.finish(
            &*store,
            &self.signature,
            &self.info,
            &some_value,
            &self.mains,
        );
        answer.is_ok().then_some(answer)
    }
}

#[cfg(test)]
mod tests {
    use lus_core::check::CheckInfo;
    use lus_core::ids::GlobalId;
    use lus_diag::diagnostic::Diagnostic;
    use lus_elab::top::{Declared, Elaboration, elaborate_each};
    use lus_elab::{Session, passes};
    use lus_kernel::Why;

    use super::{Answer, Pipeline};

    const BIT: &str = "\
pub Bit = * type { pub off, pub on };
pub flip = function (b: Bit) -> Bit {
    match b {
        .off { .on }
        .on { .off }
    }
};
pub one = function (b: Bit) -> Bit { flip(b) };
pub two = function (b: Bit, c: Bit) -> Bit { flip(b = c) };
";

    const LATER: &str = "\
(Bit, flip) = std.a;
pub three = function (b: Bit) -> Bit { flip(b) };
pub four = function (b: Bit, c: Bit) -> Bit { flip(b = c) };
";

    /// A definition of `std.c` that calls one forward-declared before it
    /// and defined after it.
    const CYCLE: &str = "\
(Bit) = std.a;
later: function (b: Bit) -> Bit;
pub even = function (b: Bit) -> Bit { later(b) };
later = function (b: Bit) -> Bit { b };
";

    /// A definition of `std.d` that never uses a binder of class `1`
    /// (LUS4001, `lang.md` 1.1).
    const UNUSED: &str = "\
Heap = 1 type { Heap };
bad = function (heap: Heap, spare: Heap) -> Heap { heap };
";

    /// Definitions of `std.d` that each break a rule of a pass: a binder of
    /// class `1` never used (LUS4001, `lang.md` 1.1), in two definitions,
    /// and a call of a `0 function` in code that runs (LUS4002, 1.2),
    /// between them and above a definition with no error.
    const SEVERAL: &str = "\
(Bit) = std.a;
Heap = 1 type { Heap };
worse = function (heap: Heap, a: Heap, b: Heap) -> Heap { heap };
same = 0 function (b: Bit) -> Bit { b };
runs = function (b: Bit) -> Bit { same(b) };
bad = function (heap: Heap, spare: Heap) -> Heap { heap };
good = function (heap: Heap) -> Heap { heap };
";

    /// A root `std` of its own: `a.lus`, then `b.lus` and `c.lus`, which
    /// import it, beside an empty `prelude` and `machine`.
    fn session_of_two(name: &str) -> (std::path::PathBuf, Session) {
        session_with(name, "")
    }

    /// The same, with `d.lus` too.
    fn session_with(name: &str, more: &str) -> (std::path::PathBuf, Session) {
        let dir = std::env::temp_dir().join(format!("lus-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let files = [
            ("prelude.lus", ""),
            ("machine.lus", ""),
            ("a.lus", BIT),
            ("b.lus", LATER),
            ("c.lus", CYCLE),
            ("d.lus", more),
        ];
        for (file, text) in files {
            let path = dir.join(file);
            if let Some(parent) = path.parent() {
                let _ = std::fs::create_dir_all(parent);
            }
            std::fs::write(&path, text)
                .unwrap_or_else(|error| panic!("cannot write {}: {error}", path.display()));
        }
        let path = dir.to_string_lossy().into_owned();
        let session = crate::session_of(
            &[("std".to_string(), path.clone())],
            &[path],
            crate::build::default_target(),
        );
        (dir, session)
    }

    /// The global of the top-level definition `name`.
    fn global_named(run: &Elaboration, name: &str) -> Option<GlobalId> {
        run.definitions()
            .iter()
            .find(|defined| run.ctx().text_of(defined.name) == name)
            .map(|defined| defined.global)
    }

    /// Gives `of` the declared type of `like` as soon as the elaborator
    /// leaves a statement of `std.b` with both declared, as a checker that
    /// was wrong would: the passes do not type a body against its type, and
    /// the kernel does.
    fn swap_type(
        session: &Session,
        run: &mut Elaboration,
        so_far: &Declared,
        of: &str,
        like: &str,
    ) {
        let left_b = session.name_of(so_far.module) == "std.b";
        let (Some(of), Some(like), true) = (global_named(run, of), global_named(run, like), left_b)
        else {
            return;
        };
        let signature = run.ctx_mut().cx_mut().signature_mut();
        let ty = signature.global(like).map(|decl| decl.ty);
        if let Some(ty) = ty {
            assert_eq!(signature.set_global_ty(of, ty), Ok(()));
        }
    }

    /// The run with `of` given the type of `like` in `std.b`, with the passes
    /// over each closed part as the command runs them, and what the passes
    /// found.
    fn changed_run<'s>(
        session: &'s Session,
        pipeline: &mut Pipeline,
        of: &str,
        like: &str,
    ) -> (Elaboration<'s, 'static>, Vec<Diagnostic>) {
        let mut passed = passes::Passed::default();
        let mut run = elaborate_each(session, 0, &mut |run, so_far, whole| {
            swap_type(session, run, so_far, of, like);
            crate::left(session, pipeline, run, &mut passed, so_far, whole);
        });
        let found = pipeline.passes(&mut run, passed);
        (run, found)
    }

    /// The run with `of` given the type of `like` in `std.b`: what
    /// the thread answered, what the kernel answers on the whole run, and
    /// what the command reports with the thread and with none.
    fn changed(
        name: &str,
        of: &str,
        like: &str,
    ) -> (Option<Answer>, Answer, Vec<Diagnostic>, Vec<Diagnostic>) {
        let (dir, session) = session_of_two(name);
        let mut pipeline = Pipeline::start_with(0);
        let (mut run, passes) = changed_run(&session, &mut pipeline, of, like);
        assert!(
            session.diagnostics().is_empty(),
            "{:?}",
            session.diagnostics()
        );
        assert!(run.diagnostics().is_empty(), "{:?}", run.diagnostics());
        assert!(passes.is_empty(), "{passes:?}");
        let globals = crate::kernel_globals(&run);
        let whole = {
            let ctx = run.ctx();
            let some_value = |name| ctx.text_of(name) == lus_core::term::SOME_VALUE;
            lus_kernel::check_program(
                ctx.cx().store(),
                ctx.cx().signature(),
                run.check_info(),
                &globals,
                &some_value,
                &[],
            )
        };
        let piped = pipeline.end(&mut run, &globals, &[]);

        let mut reported = Vec::new();
        for threaded in [true, false] {
            let mut pipeline = if threaded {
                Pipeline::start_with(0)
            } else {
                Pipeline::stopped()
            };
            let (mut run, passes) = changed_run(&session, &mut pipeline, of, like);
            reported.push(crate::kernel(&session, &mut run, &passes, pipeline));
        }
        let _ = std::fs::remove_dir_all(&dir);
        let none = reported.pop().unwrap_or_default();
        let threaded = reported.pop().unwrap_or_default();
        (piped, whole, threaded, none)
    }

    /// What the passes give on a run of `more` in `std.d`, with a thread
    /// for them and with none: the tables and the errors.
    fn passed_both_ways(name: &str, more: &str) -> [(CheckInfo, Vec<Diagnostic>); 2] {
        let (dir, session) = session_with(name, more);
        let passed = [true, false].map(|threaded| {
            let mut pipeline = if threaded {
                Pipeline::start_with(0)
            } else {
                Pipeline::stopped()
            };
            let (run, found) = changed_run(&session, &mut pipeline, "none", "none");
            (run.check_info().clone(), found)
        });
        let _ = std::fs::remove_dir_all(&dir);
        passed
    }

    #[test]
    fn the_passes_beside_fill_the_tables_the_elaborator_would() {
        let [beside, here] = passed_both_ways("beside-clean", "");
        assert!(beside.1.is_empty(), "{:?}", beside.1);
        assert!(beside.0 == here.0, "the tables differ");
        assert!(!beside.0.erased.is_empty());
    }

    #[test]
    fn a_refusal_beside_is_reported_as_the_elaborator_reports_it() {
        let [beside, here] = passed_both_ways("beside-refusal", UNUSED);
        assert_eq!(beside.1.len(), 1, "{:?}", beside.1);
        assert_eq!(beside.1, here.1);
        assert!(beside.0 == here.0, "the tables differ");
    }

    #[test]
    fn refusals_beside_come_in_the_order_the_elaborator_gives_them() {
        let [beside, here] = passed_both_ways("beside-order", SEVERAL);
        let codes: Vec<String> = here.1.iter().map(|diag| diag.code.to_string()).collect();
        assert_eq!(codes, ["LUS4001", "LUS4002", "LUS4001"], "{:?}", here.1);
        assert_eq!(beside.1, here.1);
        assert!(beside.0 == here.0, "the tables differ");
    }

    #[test]
    fn a_thread_stopped_on_the_way_leaves_every_pass_to_the_end() {
        let (dir, session) = session_with("beside-stopped", "");
        let mut pipeline = Pipeline::start_with(0);
        let mut passed = passes::Passed::default();
        let mut pieces = 0;
        let mut run = elaborate_each(&session, 0, &mut |run, so_far, whole| {
            if let Some(handed) = passes::hand(run, &mut passed, so_far, whole) {
                pipeline.left(&session, run, handed);
                pieces += 1;
                // As a run made again from the start stops it.
                if pieces == 2 {
                    pipeline.stop();
                }
            }
        });
        assert!(pieces > 2, "{pieces}");
        let found = pipeline.passes(&mut run, passed);
        let tables = run.check_info().clone();
        let _ = std::fs::remove_dir_all(&dir);
        let [_, here] = passed_both_ways("beside-stopped-here", "");
        assert!(found.is_empty(), "{found:?}");
        assert_eq!(found, here.1);
        assert!(tables == here.0, "the tables differ");
    }

    #[test]
    fn a_clean_run_takes_the_answer_of_the_thread() {
        let (piped, whole, threaded, none) = changed("clean", "none", "none");
        assert_eq!(whole, Ok(()));
        assert_eq!(piped, Some(Ok(())));
        assert!(threaded.is_empty() && none.is_empty());
    }

    #[test]
    fn a_refusal_in_a_later_module_is_reported_as_on_the_whole_run() {
        let (piped, whole, threaded, none) = changed("later-refusal", "four", "three");
        let Err(refusals) = &whole else {
            panic!("the kernel accepts `four` at the type of `three`");
        };
        assert_eq!(refusals.len(), 1, "{refusals:?}");
        assert_ne!(refusals[0].why, Why::Limit);
        // The copy knows no place, so the kernel runs again where every
        // place is known, and the refusal reads the same.
        assert_eq!(piped, None);
        assert_eq!(threaded.len(), 1, "{threaded:?}");
        assert_eq!(threaded, none);
    }

    #[test]
    fn a_change_to_a_module_checked_already_leaves_the_kernel_to_the_end() {
        // `one` of `std.a` is changed once `std.b` is left: the thread checked
        // it as it was, so its answer would be wrong, and it does not count.
        let (piped, whole, threaded, none) = changed("earlier-change", "one", "two");
        assert!(
            whole.is_err(),
            "the kernel accepts `one` at the type of `two`"
        );
        assert_eq!(piped, None);
        assert_eq!(threaded.len(), 1, "{threaded:?}");
        assert_eq!(threaded, none);
    }

    #[test]
    fn a_forward_declaration_keeps_its_piece_open_until_its_definition() {
        let (dir, session) = session_of_two("forward");
        let mut pipeline = Pipeline::start_with(0);
        let mut passed = passes::Passed::default();
        let mut pieces: Vec<Declared> = Vec::new();
        let mut run = elaborate_each(&session, 0, &mut |run, so_far, whole| {
            if let Some(handed) = passes::hand(run, &mut passed, so_far, whole) {
                pieces.push(handed.piece);
                pipeline.left(&session, run, handed);
            }
        });
        let found = pipeline.passes(&mut run, passed);
        assert!(run.diagnostics().is_empty(), "{:?}", run.diagnostics());
        assert!(found.is_empty(), "{found:?}");
        let (Some(even), Some(odd)) = (global_named(&run, "even"), global_named(&run, "later"))
        else {
            panic!("no `even` or `later`");
        };
        // `even` is left while `later` waits for its body, so the two are
        // one piece, handed over once `later` is defined.
        let holds = |piece: &Declared, id: GlobalId| {
            (piece.globals.0..piece.globals.1).contains(&id.index())
        };
        let Some(piece) = pieces.iter().find(|piece| holds(piece, even)) else {
            panic!("`even` in no piece: {pieces:?}");
        };
        assert!(holds(piece, odd), "{pieces:?}");
        // The pieces before are cut at statements: more than one per module.
        assert!(pieces.len() > run.declared().len(), "{pieces:?}");
        let globals = crate::kernel_globals(&run);
        assert_eq!(pipeline.end(&mut run, &globals, &[]), Some(Ok(())));
        let _ = std::fs::remove_dir_all(&dir);
    }
}
