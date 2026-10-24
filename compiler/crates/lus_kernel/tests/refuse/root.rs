//! The `RootMask` of the first thread (`lang.md` 4.2, 4.8): it is bound
//! around the body of `main`, `main` may leave it, and nothing else
//! mentions it.

use lus_core::check::Kind;
use lus_core::ids::{GlobalId, TermId};
use lus_core::library::{Found, Known};
use lus_core::term::{SortClass, Written};
use lus_kernel::Why;

use crate::tokens::Tk;

/// The masks of `invariant.lus`, without their bounds, and the `Host`.
struct Masks {
    tk: Tk,
    host: TermId,
    first: GlobalId,
    root_mask: GlobalId,
    mask: GlobalId,
    above: GlobalId,
    take_mask: GlobalId,
    give_mask: GlobalId,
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
        // extern RootMask, Mask, Above: function (thread: ThreadId) -> tracked Type;
        let mut former = |name: &str| {
            let thread = b.written(Written::None, "thread", thread_ty);
            let tracked = b.sort_of(SortClass::Tracked);
            let ty = b.pi(&[thread], tracked);
            b.declare(name, ty)
        };
        let root_mask = former("RootMask");
        let mask = former("Mask");
        let above = former("Above");
        // extern take_mask: tracked function (thread: ThreadId, root: RootMask(thread))
        //     -> (mask: Mask(thread), above: Above(thread));
        let thread = b.written(Written::None, "thread", thread_ty);
        let of_thread = b.var(0);
        let root_ty = b.global(root_mask);
        let root_ty = b.app(root_ty, &[of_thread]);
        let root = b.written(Written::None, "root", root_ty);
        let of_thread = b.var(1);
        let mask_ty = b.global(mask);
        let mask_ty = b.app(mask_ty, &[of_thread]);
        let mask_field = b.written(Written::None, "mask", mask_ty);
        let of_thread = b.var(2);
        let above_ty = b.global(above);
        let above_ty = b.app(above_ty, &[of_thread]);
        let above_field = b.written(Written::None, "above", above_ty);
        let taken = b.tuple_ty(&[mask_field, above_field]);
        let ty = b.tracked_pi(&[thread, root], taken);
        let take_mask = b.declare("take_mask", ty);
        // extern give_mask: tracked function (thread: ThreadId, mask: Mask(thread),
        //     above: Above(thread)) -> (root: RootMask(thread));
        let thread = b.written(Written::None, "thread", thread_ty);
        let of_thread = b.var(0);
        let mask_ty = b.global(mask);
        let mask_ty = b.app(mask_ty, &[of_thread]);
        let mask_binder = b.written(Written::None, "mask", mask_ty);
        let of_thread = b.var(1);
        let above_ty = b.global(above);
        let above_ty = b.app(above_ty, &[of_thread]);
        let above_binder = b.written(Written::None, "above", above_ty);
        let of_thread = b.var(2);
        let root_ty = b.global(root_mask);
        let root_ty = b.app(root_ty, &[of_thread]);
        let root_field = b.written(Written::None, "root", root_ty);
        let given = b.tuple_ty(&[root_field]);
        let ty = b.tracked_pi(&[thread, mask_binder, above_binder], given);
        let give_mask = b.declare("give_mask", ty);
        // The `RootMask` of the first thread, a declared value with no name
        // a program reaches.
        let of_first = b.global(first);
        let root_ty = b.global(root_mask);
        let root_ty = b.app(root_ty, &[of_first]);
        let first_root = b.declare("RootMask(invariant.first)", root_ty);
        let builtins = b.signature.builtins_mut();
        builtins.set(Known::EffectsHost, Found::Global(host_id));
        builtins.set(Known::InvariantFirst, Found::Global(first));
        builtins.set(Known::InvariantRootMask, Found::Global(root_mask));
        builtins.set(Known::InvariantMask, Found::Global(mask));
        builtins.set(Known::InvariantAbove, Found::Global(above));
        builtins.first_root = Some(first_root);
        for id in [take_mask, give_mask] {
            tk.kind(id, Kind::Tracked);
            tk.action(id);
        }
        Masks {
            tk,
            host,
            first,
            root_mask,
            mask,
            above,
            take_mask,
            give_mask,
            first_root,
        }
    }

    /// `former(first)`.
    fn of_first(&mut self, former: GlobalId) -> TermId {
        let first = self.tk.t.b.global(self.first);
        self.tk.call(former, &[first])
    }

    /// `RootMask(first)`.
    fn root_ty(&mut self) -> TermId {
        self.of_first(self.root_mask)
    }

    /// `(host)`, the result of `main`, with the `Host` at the index `host`.
    fn result(&mut self, host: u32) -> TermId {
        let ty = self.result_ty();
        let host = self.tk.var(host);
        self.tk.t.b.tuple(ty, &[host])
    }

    /// `(host: Host)`.
    fn result_ty(&mut self) -> TermId {
        let field = self.tk.plain("host", self.host);
        self.tk.t.b.tuple_ty(&[field])
    }

    /// `take_mask(first, root); rest`, with the `RootMask` given as `root`.
    /// `rest` stands under the binding of what `take_mask` gives.
    fn take(&mut self, root: TermId, rest: TermId) -> TermId {
        let mask_ty = self.of_first(self.mask);
        let mask = self.tk.plain("mask", mask_ty);
        let above_ty = self.of_first(self.above);
        let above = self.tk.plain("above", above_ty);
        let taken = self.tk.t.b.tuple_ty(&[mask, above]);
        let first = self.tk.t.b.global(self.first);
        let call = self.tk.call(self.take_mask, &[first, root]);
        self.tk.binding(Written::None, "taken", taken, call, rest)
    }

    /// `give_mask(first, taken.mask, taken.above); rest`, with what
    /// `take_mask` gave at the index `taken`. `rest` stands under the
    /// binding of what `give_mask` gives.
    fn give(&mut self, taken: u32, rest: TermId) -> TermId {
        let root_ty = self.root_ty();
        let root = self.tk.plain("root", root_ty);
        let given = self.tk.t.b.tuple_ty(&[root]);
        let first = self.tk.t.b.global(self.first);
        let whole = self.tk.var(taken);
        let mask = self.tk.t.b.proj(whole, 0, "mask");
        let whole = self.tk.var(taken);
        let above = self.tk.t.b.proj(whole, 1, "above");
        let call = self.tk.call(self.give_mask, &[first, mask, above]);
        self.tk.binding(Written::None, "given", given, call, rest)
    }

    /// `name = function (host: Host) -> (host) { body };`, where `body`
    /// stands under `host`.
    fn function(&mut self, name: &str, body: TermId) -> GlobalId {
        let host = self.tk.plain("host", self.host);
        let result = self.result_ty();
        let id = self.tk.function(name, &[host], result, body, Kind::Runs);
        self.tk.action(id);
        id
    }

    /// `main`, with the `RootMask` of the first thread bound around `body`,
    /// which stands under `host` and then `root`.
    fn main(&mut self, body: TermId) -> GlobalId {
        self.starts_as_main("main", body)
    }

    /// A function of the type of `main` with that name, with the `RootMask`
    /// of the first thread bound around `body` as `main` has it. The value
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
fn main_takes_a_mask_and_gives_it_back_and_leaves_the_root() {
    let mut m = Masks::new();
    // host, root, taken, given
    let end = m.result(3);
    let give = m.give(0, end);
    let root = m.tk.var(0);
    let body = m.take(root, give);
    m.main(body);
    m.tk.accepted();
}

#[test]
fn a_mask_left_in_main_is_refused() {
    let mut m = Masks::new();
    // host, root, taken
    let end = m.result(2);
    let root = m.tk.var(0);
    let body = m.take(root, end);
    let body = m.tk.here(body);
    let main = m.main(body);
    m.tk.refused(main, Why::Marks);
}

#[test]
fn a_root_left_by_a_function_that_is_not_main_is_refused() {
    // `other = function (host: Host, root: RootMask(first)) -> (host) { (host) };`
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
    // itself, and gives it back: a second `RootMask` of one thread.
    let mut m = Masks::new();
    // host, taken, given
    let end = m.result(2);
    let give = m.give(0, end);
    let root = m.tk.t.b.global(m.first_root);
    let root = m.tk.here(root);
    let body = m.take(root, give);
    let other = m.function("other", body);
    m.tk.refused(other, Why::Root);
}

#[test]
fn the_first_root_bound_by_a_second_function_of_the_type_of_main_is_refused() {
    // `other` has the type of `main` and starts with the binding `main`
    // starts with: a second `RootMask` of the first thread.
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
    // `other = function (host: Host) -> (host) { (host) };`
    let mut m = Masks::new();
    let body = m.result(0);
    m.function("other", body);
    m.tk.accepted();
}

#[test]
fn the_first_root_mentioned_twice_in_main_is_refused() {
    let mut m = Masks::new();
    // host, root, taken, given
    let end = m.result(3);
    let give = m.give(0, end);
    let root = m.tk.t.b.global(m.first_root);
    let root = m.tk.here(root);
    let body = m.take(root, give);
    let main = m.main(body);
    m.tk.refused(main, Why::Root);
}

#[test]
fn the_first_root_bound_by_a_function_of_another_type_is_refused() {
    // `other = function (host: Host, at: u64) -> (host) { root = ...; (host) };`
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
    // `main = function (host: Host) -> (host) { 0 kept: RootMask(first) = ...; (host) };`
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
    // `drop = function (host: Host, root: RootMask(first)) -> (host) { (host) };`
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
    // `main = function (host: Host) -> (host) {
    //     n: u64 = loop (r: RootMask(first) = root) { 3 };
    //     (host)
    // };`
    // The loop takes the `RootMask` as its state and drops it where it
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
