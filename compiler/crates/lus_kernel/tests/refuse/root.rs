//! The `Mask` of the first thread at `.Top` (`lang.md` 4.2, 4.8): it is
//! bound around the body of `main`, `main` may leave it, and nothing else
//! mentions it.

use lus_core::check::Kind;
use lus_core::ids::{Class, CtorId, GlobalId, TermId};
use lus_core::library::{Found, Known};
use lus_core::term::{SortClass, Written};
use lus_kernel::Why;

use crate::tokens::Tk;

/// The masks of `invariant.lus` and the `Host`. A bound is `.Top` or `.At`,
/// with no level: the rule reads `.Top` alone.
struct Masks {
    tk: Tk,
    host: TermId,
    first: GlobalId,
    mask: GlobalId,
    top: CtorId,
    at: CtorId,
    lower: GlobalId,
    raise: GlobalId,
    first_root: GlobalId,
}

impl Masks {
    fn new() -> Masks {
        let mut tk = Tk::new();
        let b = &mut tk.t.b;
        // extern Host: tracked Type;
        let tracked = b.sort_of(SortClass::Tracked);
        let host_id = b.declare("Host", tracked);
        let host = b.global(host_id);
        // extern ThreadId: 0 Type; extern first: ThreadId;
        let zero = b.sort_of(SortClass::Zero);
        let thread_id = b.declare("ThreadId", zero);
        let thread_ty = b.global(thread_id);
        let first = b.declare("first", thread_ty);
        // Bound = 0 type { Top, At };
        let bound = b.declare_type_of("Bound", &[], &[], Some(Class::Zero));
        let top = b.declare_ctor(bound, "Top", &[], &[]);
        let at = b.declare_ctor(bound, "At", &[], &[]);
        // extern Mask: function (thread: ThreadId, bound: Bound) -> tracked Type;
        let thread = b.written(Written::None, "thread", thread_ty);
        let bound_ty = b.type_con(bound);
        let bound_binder = b.written(Written::None, "bound", bound_ty);
        let tracked = b.sort_of(SortClass::Tracked);
        let ty = b.pi(&[thread, bound_binder], tracked);
        let mask = b.declare("Mask", ty);
        // What `open` does to the mask, and what `close` does:
        // extern lower: tracked function (thread: ThreadId, mask: Mask(thread, .Top))
        //     -> (mask: Mask(thread, .At));
        // extern raise: tracked function (thread: ThreadId, mask: Mask(thread, .At))
        //     -> (mask: Mask(thread, .Top));
        let mut moved = |name: &str, from: CtorId, to: CtorId| {
            let thread = b.written(Written::None, "thread", thread_ty);
            let of_thread = b.var(0);
            let from = b.ctor(from);
            let mask_ty = b.global(mask);
            let mask_ty = b.app(mask_ty, &[of_thread, from]);
            let taken = b.written(Written::None, "mask", mask_ty);
            let of_thread = b.var(1);
            let to = b.ctor(to);
            let mask_ty = b.global(mask);
            let mask_ty = b.app(mask_ty, &[of_thread, to]);
            let given = b.written(Written::None, "mask", mask_ty);
            let given = b.tuple_ty(&[given]);
            let ty = b.tracked_pi(&[thread, taken], given);
            b.declare(name, ty)
        };
        let lower = moved("lower", top, at);
        let raise = moved("raise", at, top);
        // The `Mask` of the first thread at `.Top`, a declared value with no
        // name a program reaches.
        let of_first = b.global(first);
        let at_top = b.ctor(top);
        let root_ty = b.global(mask);
        let root_ty = b.app(root_ty, &[of_first, at_top]);
        let first_root = b.declare("Mask(invariant.first, .Top)", root_ty);
        let builtins = b.signature.builtins_mut();
        builtins.set(Known::EffectsHost, Found::Global(host_id));
        builtins.set(Known::InvariantFirst, Found::Global(first));
        builtins.set(Known::InvariantMask, Found::Global(mask));
        builtins.set(Known::InvariantBound, Found::Type(bound));
        builtins.set(Known::InvariantBoundCtorTop, Found::Ctor(top));
        builtins.first_root = Some(first_root);
        for id in [lower, raise] {
            tk.kind(id, Kind::Tracked);
            tk.action(id);
        }
        Masks {
            tk,
            host,
            first,
            mask,
            top,
            at,
            lower,
            raise,
            first_root,
        }
    }

    /// `Mask(first, bound)`.
    fn mask_ty(&mut self, bound: CtorId) -> TermId {
        let first = self.tk.t.b.global(self.first);
        let bound = self.tk.t.b.ctor(bound);
        self.tk.call(self.mask, &[first, bound])
    }

    /// `Mask(first, .Top)`.
    fn root_ty(&mut self) -> TermId {
        self.mask_ty(self.top)
    }

    /// `(host)`, the result of `main`, with the `Host` at the index `host`.
    fn result(&mut self, host: u32) -> TermId {
        let ty = self.result_ty();
        let host = self.tk.var(host);
        self.tk.t.b.tuple(ty, &[host])
    }

    /// `(done: List(Event), host: Host(done))`.
    fn result_ty(&mut self) -> TermId {
        let field = self.tk.plain("host", self.host);
        self.tk.t.b.tuple_ty(&[field])
    }

    /// `lower(first, mask); rest`, with the `Mask` at `.Top` given as
    /// `mask`. `rest` stands under the binding of what `lower` gives.
    fn lower(&mut self, mask: TermId, rest: TermId) -> TermId {
        let ty = self.mask_ty(self.at);
        let field = self.tk.plain("mask", ty);
        let lowered = self.tk.t.b.tuple_ty(&[field]);
        let first = self.tk.t.b.global(self.first);
        let call = self.tk.call(self.lower, &[first, mask]);
        self.tk
            .binding(Written::None, "lowered", lowered, call, rest)
    }

    /// `raise(first, lowered.mask); rest`, with what `lower` gave at the
    /// index `lowered`. `rest` stands under the binding of what `raise`
    /// gives.
    fn raise(&mut self, lowered: u32, rest: TermId) -> TermId {
        let ty = self.root_ty();
        let field = self.tk.plain("mask", ty);
        let raised = self.tk.t.b.tuple_ty(&[field]);
        let first = self.tk.t.b.global(self.first);
        let whole = self.tk.var(lowered);
        let mask = self.tk.t.b.proj(whole, 0, "mask");
        let call = self.tk.call(self.raise, &[first, mask]);
        self.tk.binding(Written::None, "raised", raised, call, rest)
    }

    /// `name = function (done: List(Event), host: Host(done)) -> (host: Host(append(_, done))) { body };`, where `body`
    /// stands under `host`.
    fn function(&mut self, name: &str, body: TermId) -> GlobalId {
        let host = self.tk.plain("host", self.host);
        let result = self.result_ty();
        let id = self.tk.function(name, &[host], result, body, Kind::Runs);
        self.tk.action(id);
        id
    }

    /// `main`, with the `Mask` of the first thread bound around `body`,
    /// which stands under `host` and then `root`.
    fn main(&mut self, body: TermId) -> GlobalId {
        self.starts_as_main("main", body)
    }

    /// A function of the type of `main` with that name, with the `Mask` of
    /// the first thread bound around `body` as `main` has it. The value
    /// bound stands at the place a test names.
    fn starts_as_main(&mut self, name: &str, body: TermId) -> GlobalId {
        let ty = self.root_ty();
        let value = self.tk.t.b.global(self.first_root);
        let value = self.tk.here(value);
        let bound = self.tk.binding(Written::None, "root", ty, value, body);
        self.function(name, bound)
    }
}

#[test]
fn main_leaves_the_first_root_untouched() {
    let mut m = Masks::new();
    let body = m.result(1);
    m.main(body);
    m.tk.accepted();
}

#[test]
fn main_lowers_the_mask_raises_it_again_and_leaves_it() {
    let mut m = Masks::new();
    // host, root, lowered, raised
    let end = m.result(3);
    let raise = m.raise(0, end);
    let root = m.tk.var(0);
    let body = m.lower(root, raise);
    m.main(body);
    m.tk.accepted();
}

#[test]
fn a_mask_below_the_top_left_in_main_is_refused() {
    // An invariant is open where the `Mask` is below `.Top`: `main` does
    // not leave it so (`lang.md` 4.2, 4.8).
    let mut m = Masks::new();
    // host, root, lowered
    let end = m.result(2);
    let root = m.tk.var(0);
    let body = m.lower(root, end);
    let body = m.tk.here(body);
    let main = m.main(body);
    m.tk.refused(main, Why::Marks);
}

#[test]
fn a_root_left_by_a_function_that_is_not_main_is_refused() {
    // `other = function (done: List(Event), host: Host(done), root: Mask(first, .Top)) -> (host: Host(append(_, done))) { (host) };`
    let mut m = Masks::new();
    let host = m.tk.plain("host", m.host);
    let root_ty = m.root_ty();
    let root = m.tk.plain("root", root_ty);
    let result = m.result_ty();
    let body = m.result(1);
    let lam_ty = m.tk.t.b.pi(&[host, root], result);
    let lam = m.tk.t.b.lam(&[host, root], body);
    let lam = m.tk.here(lam);
    let other = m.tk.define("other", lam_ty, lam, Kind::Runs);
    m.tk.action(other);
    m.tk.refused(other, Why::Marks);
}

#[test]
fn the_first_root_mentioned_in_another_function_is_refused() {
    // `other` takes the mask of the first thread from the hidden value
    // itself, and gives it back: a second `Mask` of one thread.
    let mut m = Masks::new();
    // host, lowered, raised
    let end = m.result(2);
    let raise = m.raise(0, end);
    let root = m.tk.t.b.global(m.first_root);
    let root = m.tk.here(root);
    let body = m.lower(root, raise);
    let other = m.function("other", body);
    m.tk.refused(other, Why::Root);
}

#[test]
fn the_first_root_bound_by_a_second_function_of_the_type_of_main_is_refused() {
    // `other` has the type of `main` and starts with the binding `main`
    // starts with: a second `Mask` of the first thread.
    let mut m = Masks::new();
    let body = m.result(1);
    m.main(body);
    let body = m.result(1);
    let other = m.starts_as_main("other", body);
    m.tk.refused(other, Why::Root);
}

#[test]
fn the_first_root_bound_where_no_function_is_main_is_refused() {
    let mut m = Masks::new();
    let body = m.result(1);
    let other = m.starts_as_main("other", body);
    m.tk.refused(other, Why::Root);
}

#[test]
fn a_program_with_no_main_that_binds_no_root_is_accepted() {
    // `other = function (done: List(Event), host: Host(done)) -> (host: Host(append(_, done))) { (host) };`
    let mut m = Masks::new();
    let body = m.result(0);
    m.function("other", body);
    m.tk.accepted();
}

#[test]
fn the_first_root_mentioned_twice_in_main_is_refused() {
    let mut m = Masks::new();
    // host, root, lowered, raised
    let end = m.result(3);
    let raise = m.raise(0, end);
    let root = m.tk.t.b.global(m.first_root);
    let root = m.tk.here(root);
    let body = m.lower(root, raise);
    let main = m.main(body);
    m.tk.refused(main, Why::Root);
}

#[test]
fn the_first_root_bound_by_a_function_of_another_type_is_refused() {
    // `other = function (done: List(Event), host: Host(done), at: u64) -> (host: Host(append(_, done))) { root = ...; (host) };`
    let mut m = Masks::new();
    let host = m.tk.plain("host", m.host);
    let at = m.tk.plain("at", m.tk.t.u64_ty);
    let result = m.result_ty();
    let end = m.result(2);
    let ty = m.root_ty();
    let value = m.tk.t.b.global(m.first_root);
    let value = m.tk.here(value);
    let body = m.tk.binding(Written::None, "root", ty, value, end);
    let other =
        m.tk.function("other", &[host, at], result, body, Kind::Runs);
    m.tk.action(other);
    m.tk.refused(other, Why::Root);
}

#[test]
fn the_first_root_in_an_erased_binding_is_refused() {
    // `main = function (host: Host(.Nil)) -> (host: Host(_)) { 0 kept: Mask(first, .Top) = ...; (host) };`
    // under the binding of `main`: a mention that nothing runs is one too.
    let mut m = Masks::new();
    // host, root, kept
    let end = m.result(2);
    let ty = m.root_ty();
    let value = m.tk.t.b.global(m.first_root);
    let value = m.tk.here(value);
    let kept = m.tk.binding(Written::Ghost, "kept", ty, value, end);
    let main = m.main(kept);
    m.tk.refused(main, Why::Root);
}

#[test]
fn a_function_written_in_main_does_not_leave_a_root() {
    // `drop = function (done: List(Event), host: Host(done), root: Mask(first, .Top)) -> (host: Host(append(_, done))) { (host) };`
    // in the body of `main`: only `main` itself leaves one.
    let mut m = Masks::new();
    let host = m.tk.plain("host", m.host);
    let root_ty = m.root_ty();
    let root = m.tk.plain("root", root_ty);
    let result = m.result_ty();
    let inner = m.result(1);
    let lam_ty = m.tk.t.b.pi(&[host, root], result);
    let lam = m.tk.t.b.lam(&[host, root], inner);
    let lam = m.tk.here(lam);
    // host, root, drop
    let end = m.result(2);
    let body = m.tk.binding(Written::None, "drop", lam_ty, lam, end);
    let main = m.main(body);
    m.tk.refused(main, Why::Marks);
}

#[test]
fn a_root_left_at_the_exit_of_a_loop_in_main_is_refused() {
    // `main = function (host: Host(.Nil)) -> (host: Host(_)) {
    //     n: u64 = loop (r: Mask(first, .Top) = root) { 3 };
    //     (host)
    // };`
    // The loop takes the `Mask` as its state and drops it where it
    // exits: that is no `}` of `main`, where alone it may be left
    // (`lang.md` 4.2).
    let mut m = Masks::new();
    let root_ty = m.root_ty();
    let state = m.tk.plain("r", root_ty);
    let word = m.tk.t.u64_ty;
    let three = m.tk.lit(3);
    let fix = m.tk.t.b.fix_of_kind(
        "again",
        lus_core::term::FixKind::Loop,
        &[state],
        word,
        three,
        lus_core::term::Unfold::Transparent,
    );
    let fix = m.tk.here(fix);
    let root = m.tk.var(0);
    let run = m.tk.t.b.app(fix, &[root]);
    // host, root, n
    let end = m.result(2);
    let body = m.tk.binding(Written::None, "n", word, run, end);
    let main = m.main(body);
    m.tk.refused(main, Why::Marks);
}
