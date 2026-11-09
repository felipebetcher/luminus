//! The kernel on a thread of its own, a few definitions behind the
//! elaborator.
//!
//! What a top-level statement made is final once the elaborator leaves it:
//! a statement rewinds and overwrites only what it made, and no module is
//! elaborated before one it imports. Only a forward declaration waits for
//! its body. So a module so far in which nothing waits is closed: nothing
//! in it mentions what is not final, and no cycle reaches past it. The
//! passes over the core run on such a piece (`lus_elab::passes::part`),
//! then the terms added since the piece before are copied to the thread,
//! with the signature and the tables of the passes as they stand, and the
//! kernel checks the piece there. A piece is handed over at the end of each
//! module, and inside one once the store has grown enough to be worth a
//! copy of the signature.
//!
//! The copy holds only what the kernel reads: the nodes, term lists and
//! telescopes that the signature reaches for the piece (`roots_of`), and no
//! origins, since the kernel reads a place only to report a refusal. Most
//! of the store is what elaboration tried and dropped, which no definition
//! reaches. A copy asked for what it does not hold says so, and its answer
//! does not count. A refusal is a fault of the compiler, so it is rare, and
//! the kernel then runs again here on the whole run, which knows every
//! place.
//!
//! The thread is a guess, and its answer counts only when it is the answer
//! the kernel gives at the end on the whole run (`lang.md` section 8):
//!
//! - the run ends with no error, since the kernel runs on no other;
//! - every copy was a prefix of the core at the end: no list of the store
//!   was cut back and no node overwritten below a copy, and each signature
//!   extends the one before (`Signature::extends`);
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
//! Each piece goes with the verdicts an earlier run kept for its globals
//! (`lus_elab::verdicts::offers`), which the kernel takes in place of a
//! check, and what the kernel checked and accepted is kept for a later run
//! (`lus_elab::verdicts::keep`) once the thread's answer counts. A refusal
//! is never kept.

use std::panic;
use std::sync::{Once, mpsc};
use std::thread;

use lus_elab::Session;
use lus_elab::top::{Declared, Elaboration};
use lus_kernel::{Accepted, Checking, Offered, Refusal};
use lus_term::check::CheckInfo;
use lus_term::ids::{GlobalId, Name, TypeConId};
use lus_term::signature::Signature;
use lus_term::store::{Reached, Roots, StoreCopy, StoreDelta, StoreMark};

use crate::BIG_STACK;

/// What the kernel answers on a whole run: its yes, which only it makes, or
/// its refusals.
pub(crate) type Answer = Result<lus_kernel::Checked, Vec<Refusal>>;

/// What the thread gives back: its answer, `None` where it does not count,
/// and what it checked and accepted.
type Ended = (Option<Answer>, Vec<Accepted>);

/// How many nodes the store grows by, at least, between two pieces handed
/// over inside a module: a count, so that one program is cut alike on every
/// machine.
const PIECE: usize = 1 << 15;

/// The name of the kernel's thread, by which its panics are known.
const KERNEL_THREAD: &str = "lus kernel";

/// The side of the run that elaborates: it hands each module to the thread
/// as it is left, and asks for the answer at the end.
pub(crate) struct Pipeline {
    /// Where modules go. `None` once the thread's answer can no longer
    /// count, and then nothing more is sent.
    to_thread: Option<mpsc::Sender<Message>>,
    /// Where the answer comes back.
    answer: Option<thread::JoinHandle<Option<Ended>>>,
    /// Where the store stood when the last piece was copied.
    mark: StoreMark,
    /// Where the run stood then: the modules it had left and the globals
    /// it held. A run made again from the start stands before.
    at: (usize, u32),
    /// How many nodes the store grows by, at least, between two pieces
    /// inside a module.
    piece: usize,
    /// What was copied to the thread so far.
    reached: Reached,
}

/// What the elaborator sends.
enum Message {
    /// One module, as the elaborator and the passes left it.
    Module(Box<Module>),
    /// The run ended with no error: what the thread's answer has to agree
    /// with.
    End(Box<End>),
}

/// One module and the core as it stood when the elaborator left it.
struct Module {
    /// The terms added since the module before, with no origins.
    delta: StoreDelta,
    /// The signature, whole, with the table of actions the passes filled.
    signature: Signature,
    /// The tables of the passes, whole.
    info: CheckInfo,
    /// The globals and the type formers of the module.
    declared: Declared,
    /// The globals of the module that are `main` (`lang.md` 4.2).
    mains: Vec<GlobalId>,
    /// The verdicts an earlier run kept for globals of the piece.
    /// The verdicts offered for the module, or `None` when the run keeps
    /// none and the kernel checks as it does with no verdict.
    offers: Option<Vec<Offered>>,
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
    /// Starts the thread. With no thread to be had, the kernel runs at the
    /// end.
    pub(crate) fn start() -> Pipeline {
        Pipeline::start_with(PIECE)
    }

    /// The same, with pieces inside a module once the store has grown by
    /// `piece` nodes.
    fn start_with(piece: usize) -> Pipeline {
        quiet_kernel_panics();
        let (to_thread, from_main) = mpsc::channel();
        let started = thread::Builder::new()
            .name(KERNEL_THREAD.to_string())
            .stack_size(BIG_STACK)
            .spawn(move || check_as_left(&from_main));
        match started {
            Ok(handle) => Pipeline {
                to_thread: Some(to_thread),
                answer: Some(handle),
                mark: StoreMark::default(),
                at: (0, 0),
                piece,
                reached: Reached::default(),
            },
            Err(_) => Pipeline::stopped(),
        }
    }

    /// A pipeline with no thread: the kernel runs at the end.
    pub(crate) fn stopped() -> Pipeline {
        Pipeline {
            to_thread: None,
            answer: None,
            mark: StoreMark::default(),
            at: (0, 0),
            piece: PIECE,
            reached: Reached::default(),
        }
    }

    /// Whether a piece is worth handing over now: the module is whole, or
    /// the store grew by [`PIECE`] nodes since the last piece. Each piece
    /// costs a copy of the signature and of the tables, so a definition
    /// that adds little waits for the next one.
    pub(crate) fn wants(&self, run: &Elaboration, whole: bool) -> bool {
        let nodes = run.ctx().cx().store().term_count() as usize;
        whole || (self.to_thread.is_some() && nodes >= self.mark.terms().saturating_add(self.piece))
    }

    /// Hands to the thread the piece of a module the elaborator just left
    /// and the passes just ran over. An error of the run, a run made again
    /// from the start, or a copy that would not be a prefix stops the
    /// thread: its answer would not count.
    pub(crate) fn left(&mut self, session: &Session, run: &mut Elaboration, piece: &Declared) {
        if self.answer.is_none() {
            return;
        }
        let at = (run.declared().len(), piece.globals.1);
        let made_again = at < self.at;
        self.at = at;
        // A thread that stopped at a refusal holds what it accepted of this
        // run, which a run made again from the start does not have.
        if made_again {
            self.stop();
            return;
        }
        if self.to_thread.is_none() {
            return;
        }
        let failed = crate::failing(session.diagnostics(), false) != 0
            || crate::failing(run.diagnostics(), false) != 0;
        let roots = roots_of(run.ctx().cx().signature(), piece);
        let delta =
            run.ctx_mut()
                .cx_mut()
                .store_mut()
                .delta_since(self.mark, &roots, &mut self.reached);
        let (Some(delta), false, false) = (delta, made_again, failed) else {
            self.stop();
            return;
        };
        self.mark = run.ctx().cx().store().mark();
        let ids: Vec<GlobalId> = (piece.globals.0..piece.globals.1)
            .map(GlobalId::new)
            .collect();
        let offers = lus_elab::verdicts::kept(run).then(|| {
            lus_elab::verdicts::offers(run, &ids)
                .into_iter()
                .map(offered)
                .collect()
        });
        let ctx = run.ctx();
        let globals = piece.globals.0..piece.globals.1;
        let module = Module {
            delta,
            signature: ctx.cx().signature().clone(),
            info: run.check_info().clone(),
            mains: run
                .definitions()
                .iter()
                .filter(|defined| globals.contains(&defined.global.index()))
                .filter(|defined| ctx.text_of(defined.name) == "main")
                .map(|defined| defined.global)
                .collect(),
            declared: *piece,
            offers,
        };
        self.send(Message::Module(Box::new(module)));
    }

    /// The thread's answer on the run as it ended, or `None` where it does
    /// not count and the kernel has to run on the whole run. Where it counts,
    /// what the thread checked and accepted is kept for a later run.
    pub(crate) fn end(
        mut self,
        run: &mut Elaboration,
        globals: &[GlobalId],
        mains: &[GlobalId],
    ) -> Option<Answer> {
        self.answer.as_ref()?;
        // A thread that stopped at a refusal is only joined.
        if self.to_thread.is_some() {
            // What the passes added at the end is no part of what the
            // kernel reads; what counts is that nothing copied changed.
            if run
                .ctx_mut()
                .cx_mut()
                .store_mut()
                .delta_since(self.mark, &Roots::default(), &mut self.reached)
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
            self.send(Message::End(Box::new(end)));
        }
        self.to_thread = None;
        // A panic of the thread says nothing the kernel run here would not
        // say again, and the run reports that one. What the thread accepted
        // is kept, though a refusal leaves its answer to the run.
        let (answer, accepted) = self.answer.take()?.join().ok().flatten()?;
        lus_elab::verdicts::keep(run, accepted.into_iter().map(found).collect());
        answer
    }

    /// Sends to the thread. A thread gone stopped at a refusal, and is
    /// joined at the end for what it accepted before.
    fn send(&mut self, message: Message) {
        let sent = self
            .to_thread
            .as_ref()
            .is_some_and(|to_thread| to_thread.send(message).is_ok());
        if !sent {
            self.to_thread = None;
        }
    }

    /// Tells the thread to stop after the module at hand, and forgets it:
    /// nothing waits for it.
    fn stop(&mut self) {
        self.to_thread = None;
        self.answer = None;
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
            roots.terms.extend(decl.body());
        }
        if let Some(cell) = signature.static_cell(id) {
            roots.terms.extend([cell.ty, cell.value]);
        }
    }
    for at in type_cons.0..type_cons.1 {
        let Some(decl) = signature.type_con(TypeConId::new(at)) else {
            continue;
        };
        roots.telescopes.extend([decl.own_params, decl.own_indices]);
        for ctor in &decl.ctors {
            if let Some(ctor) = signature.ctor(*ctor) {
                roots.telescopes.push(ctor.own_fields);
                roots.lists.push(ctor.own_result_indices);
            }
        }
    }
    let equations = signature.builtins().equations();
    roots.decided.extend(equations.holes());
    roots
}

/// A verdict the elaborator's side offers, as the kernel takes it.
pub(crate) fn offered(offer: lus_elab::verdicts::Offer) -> Offered {
    Offered {
        globals: offer.globals,
        payload: offer.payload,
        relocate: offer.relocate,
    }
}

/// What the kernel accepted, as the elaborator's side keeps it.
pub(crate) fn found(accepted: Accepted) -> lus_elab::verdicts::Found {
    lus_elab::verdicts::Found {
        globals: accepted.globals,
        reads: accepted.reads,
        payload: accepted.payload,
    }
}

/// Keeps the hook of a panic quiet on the kernel's thread. Its answer is a
/// guess: when it panics, the kernel runs again on the whole run, and a
/// panic there is the one the run reports, once.
fn quiet_kernel_panics() {
    static QUIET: Once = Once::new();
    QUIET.call_once(|| {
        let before = panic::take_hook();
        panic::set_hook(Box::new(move |info| {
            if thread::current().name() != Some(KERNEL_THREAD) {
                before(info);
            }
        }));
    });
}

/// The thread: the copy of the core and the kernel, a module at a time.
/// `None` when its answer would not be the kernel's on the whole run.
fn check_as_left(from_main: &mpsc::Receiver<Message>) -> Option<Ended> {
    let mut copy = Copy::default();
    loop {
        match from_main.recv().ok()? {
            Message::Module(module) => {
                if copy.module(*module).is_none() {
                    // A refusal stops the thread: what it accepted before
                    // stands, and the run checks the whole for its answer.
                    // A copy that went apart from the run keeps nothing.
                    let refused = copy.checking.refused() && !copy.store.missed();
                    return refused.then_some((None, copy.accepted));
                }
            }
            Message::End(end) => return copy.end(*end),
        }
    }
}

/// What the thread holds.
#[derive(Default)]
struct Copy {
    /// The copy of the store.
    store: StoreCopy,
    /// The signature as last sent.
    signature: Signature,
    /// The tables of the passes as last sent.
    info: CheckInfo,
    /// What the kernel computed and refused so far.
    checking: Checking,
    /// The globals checked, in order.
    globals: Vec<GlobalId>,
    /// The `main`s met so far.
    mains: Vec<GlobalId>,
    /// What the kernel checked and accepted so far.
    accepted: Vec<Accepted>,
}

impl Copy {
    /// Copies one module and checks it. `None` when the copy is not a
    /// prefix of the run, or the kernel refused a global: a refusal is
    /// placed where the whole run is known.
    fn module(&mut self, module: Module) -> Option<()> {
        let Module {
            delta,
            signature,
            info,
            declared,
            mains,
            offers,
        } = module;
        // Before the first global is checked, nothing read can have changed.
        let kept = self.globals.is_empty() || signature.extends(&self.signature);
        if !kept || !self.store.apply(delta) {
            return None;
        }
        self.signature = signature;
        self.info = info;
        self.mains.extend(mains);
        let globals: Vec<GlobalId> = (declared.globals.0..declared.globals.1)
            .map(GlobalId::new)
            .collect();
        let some_value = self.signature.some_value();
        let some_value = |name: Name| Some(name) == some_value;
        // The cache keys a verdict by identities that hash every body and
        // table a check can reach, so the kernel need not note what it
        // reads (`lus_elab::cache::verdict`).
        if offers.is_some() {
            self.checking.trace_reads(false);
        }
        match offers {
            Some(offers) => self.checking.module_offered(
                &self.store,
                &self.signature,
                &self.info,
                &globals,
                &some_value,
                &self.mains,
                offers,
            ),
            None => self.checking.module(
                &self.store,
                &self.signature,
                &self.info,
                &globals,
                &some_value,
                &self.mains,
            ),
        }
        self.accepted.extend(self.checking.accepted());
        self.globals.extend(globals);
        (!self.checking.refused() && !self.store.missed()).then_some(())
    }

    /// The answer, when the run ended as the copy says and the kernel
    /// refused nothing, and what the kernel checked and accepted.
    fn end(self, end: End) -> Option<Ended> {
        let agrees = !self.store.missed()
            && end.signature.extends(&self.signature)
            && self.signature.global_count() == end.signature.global_count()
            && end.info == self.info
            && end.globals == self.globals
            && end.mains == self.mains;
        if !agrees {
            return None;
        }
        let some_value = self.signature.some_value();
        let some_value = |name: Name| Some(name) == some_value;
        let answer = self.checking.finish_vouched(
            &self.store,
            &self.signature,
            &self.info,
            &some_value,
            &self.mains,
        );
        Some((answer.is_ok().then_some(answer), self.accepted))
    }
}

#[cfg(test)]
mod tests {
    use lus_elab::top::{Declared, Elaboration, elaborate_each};
    use lus_elab::{Session, passes};
    use lus_kernel::Refusal;
    use lus_kernel::Why;
    use lus_term::ids::GlobalId;

    use super::{Answer, Pipeline};

    const BIT: &str = "\
public Bit = free type { public off, public on };
public flip = function (b: Bit) -> Bit {
    match b {
        .off { .on }
        .on { .off }
    }
};
public one = function (b: Bit) -> Bit { flip(b) };
public two = function (b: Bit, c: Bit) -> Bit { flip(b = c) };
";

    const LATER: &str = "\
(Bit, flip) = std.a;
public three = function (b: Bit) -> Bit { flip(b) };
public four = function (b: Bit, c: Bit) -> Bit { flip(b = c) };
";

    /// A definition of `std.c` that calls one forward-declared before it
    /// and defined after it.
    const CYCLE: &str = "\
(Bit) = std.a;
later: function (b: Bit) -> Bit;
public even = function (b: Bit) -> Bit { later(b) };
later = function (b: Bit) -> Bit { b };
";

    /// A root `std` of its own: `a.lus`, then `b.lus` and `c.lus`, which
    /// import it, beside an empty `prelude` and `fixed_integers`.
    fn session_of_two(name: &str) -> (std::path::PathBuf, Session) {
        let dir = std::env::temp_dir().join(format!("lus-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let files = [
            ("prelude.lus", ""),
            ("fixed_integers.lus", ""),
            ("a.lus", BIT),
            ("b.lus", LATER),
            ("c.lus", CYCLE),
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
    ) -> (Elaboration<'s, 'static>, passes::Findings) {
        let mut passed = passes::Passed::default();
        let mut run = elaborate_each(session, None, &mut |run, so_far, whole| {
            swap_type(session, run, so_far, of, like);
            if !pipeline.wants(run, whole) {
                return;
            }
            if let Some(piece) = passes::part(run, &mut passed, so_far, whole) {
                pipeline.left(session, run, &piece);
            }
        });
        let found = passes::finish(&mut run, passed);
        (run, found)
    }

    /// The run with `of` given the type of `like` in `std.b`: what
    /// the thread answered, what the kernel answers on the whole run, and
    /// what the command reports with the thread and with none.
    fn changed(
        name: &str,
        of: &str,
        like: &str,
    ) -> (Option<Answer>, Answer, Vec<Refusal>, Vec<Refusal>) {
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
        let globals = lus_elab::kernel::globals(&run);
        let whole = {
            let ctx = run.ctx();
            let some_value = |name| ctx.text_of(name) == lus_term::term::SOME_VALUE;
            lus_kernel::check_program_vouched(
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
            let answer = crate::kernel(&session, &mut run, &passes, false, pipeline);
            reported.push(answer.err().unwrap_or_default());
        }
        let _ = std::fs::remove_dir_all(&dir);
        let none = reported.pop().unwrap_or_default();
        let threaded = reported.pop().unwrap_or_default();
        (piped, whole, threaded, none)
    }

    #[test]
    fn a_clean_run_takes_the_answer_of_the_thread() {
        let (piped, whole, threaded, none) = changed("clean", "none", "none");
        assert!(whole.is_ok());
        assert!(matches!(piped, Some(Ok(_))));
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
        let mut run = elaborate_each(&session, None, &mut |run, so_far, whole| {
            if let Some(piece) = passes::part(run, &mut passed, so_far, whole) {
                pieces.push(piece);
                pipeline.left(&session, run, &piece);
            }
        });
        let found = passes::finish(&mut run, passed);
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
        let globals = lus_elab::kernel::globals(&run);
        assert!(matches!(pipeline.end(&mut run, &globals, &[]), Some(Ok(_))));
        let _ = std::fs::remove_dir_all(&dir);
    }
}
