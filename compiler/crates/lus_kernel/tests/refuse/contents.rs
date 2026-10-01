//! The content discipline (`lang.md` 2.10): the twin an operation leaves,
//! what a read and a write ask of a content, what a cell may hold when it
//! dies, and where a `Ptr(T, stack)` may go (`lang.md` 4.2).
//!
//! Each case is built twice, once with the rule broken and once kept.

use lus_core::ids::{GlobalId, TermId};
use lus_core::signature::GlobalKind;
use lus_core::term::{Binder, LendKind, SortClass, Written};
use lus_kernel::Why;

use crate::cells::{Mem, RefusedIn, deref_key};
use crate::fixture::{Case, Count, count, count_hypotheses};

/// `.Init(value)` at `Content(elem)`.
fn init_of(m: &mut Mem, elem: TermId, value: TermId) -> TermId {
    let Some(init) = m.fx.b.signature.builtins().init else {
        panic!("the fixture has .Init");
    };
    m.fx.ctor_app(init, &[elem, value])
}

/// `name: 0 Eq(Content(elem), twin, content)`, a fact on the twin at `ix`.
fn fact(m: &mut Mem, name: &str, ix: u32, elem: TermId, content: TermId) -> Binder {
    let ty = m.content_of(elem);
    let twin = m.fx.var(ix);
    let eq = m.fx.eq_of(ty, twin, content);
    m.fx.erased(name, eq)
}

/// An extern `name: function (x: <0 or nothing> Ptr(u64)) -> Unit`.
fn taking_a_pointer(m: &mut Mem, name: &str, erased: bool) -> GlobalId {
    let word = m.word();
    let held = m.fx.ptr_of(word);
    let x = if erased {
        m.fx.erased("x", held)
    } else {
        m.fx.many("x", held)
    };
    let unit = m.unit();
    let ty = m.fx.b.pi(&[x], unit);
    m.fx.declare(name, ty, None, GlobalKind::Extern, false)
}

// ---- the twin after a write ------------------------------------------------------------

/// `f = function (p: Ptr(u64)) -> Ptr(u64) { mut p.deref = 5; twin p.deref =
/// .Init(<5 or 6>); p }`: the first twin of a cell no twin covered before.
fn first_twin_after_a_write(held: u64) -> Case {
    let mut m = Mem::new();
    let word = m.word();
    let ty = m.fx.ptr_of(word);
    let p = m.fx.many("p", ty);
    // Under `[p, _w, twin]`.
    let back = m.fx.var(2);
    // Under `[p, _w]`.
    let key = deref_key(&mut m, 1);
    let word = m.word();
    let content = m.content_of(word);
    let (word, number) = (m.word(), m.fx.u64_lit(held));
    let full = init_of(&mut m, word, number);
    let body = m.fx.b.twin_let(key, content, full, back);
    let body = m.fx.here(body);
    // Under `[p]`.
    let pointer = m.fx.b.cell(0);
    let pointee = m.fx.b.val_place(pointer);
    let five = m.fx.u64_lit(5);
    let write = m.fx.b.write(pointee, five);
    let unit = m.unit();
    let body = m.fx.binding("_w", Written::None, unit, write, body);
    let word = m.word();
    let result = m.fx.ptr_of(word);
    let f = m.func("f", &[p], result, body, false);
    m.case(f)
}

#[test]
fn a_twin_after_a_write_that_holds_another_value_is_refused() {
    first_twin_after_a_write(6).refused(Why::Twin);
}

#[test]
fn a_first_twin_after_a_write_holds_the_value_written() {
    first_twin_after_a_write(5).accepted();
}

/// `f = function (p: Ptr(u64), t: 0 Content(u64)) -> Ptr(u64)` with `t` the
/// twin of `p.deref`: `mut p.deref = 5;`, then, when `rebound`, the twin
/// bound to `.Init(5)`, then `p`.
fn write_under_a_twin(rebound: bool) -> Case {
    let mut m = Mem::new();
    let word = m.word();
    let ty = m.fx.ptr_of(word);
    let p = m.fx.many("p", ty);
    let word = m.word();
    let content = m.content_of(word);
    let key = deref_key(&mut m, 0);
    let t = m.fx.b.twin("t", content, key);
    let body = if rebound {
        // Under `[p, t, _w, twin]`.
        let back = m.fx.var(3);
        // Under `[p, t, _w]`.
        let key = deref_key(&mut m, 2);
        let word = m.word();
        let content = m.content_of(word);
        let (word, five) = (m.word(), m.fx.u64_lit(5));
        let full = init_of(&mut m, word, five);
        m.fx.b.twin_let(key, content, full, back)
    } else {
        // Under `[p, t, _w]`.
        let back = m.fx.var(2);
        m.fx.here(back)
    };
    // Under `[p, t]`.
    let pointer = m.fx.b.cell(1);
    let pointee = m.fx.b.val_place(pointer);
    let five = m.fx.u64_lit(5);
    let write = m.fx.b.write(pointee, five);
    let unit = m.unit();
    let body = m.fx.binding("_w", Written::None, unit, write, body);
    let word = m.word();
    let result = m.fx.ptr_of(word);
    let f = m.func("f", &[p, t], result, body, false);
    m.case(f)
}

#[test]
fn a_write_under_a_twin_not_followed_by_a_new_twin_is_refused() {
    write_under_a_twin(false).refused(Why::Twin);
}

#[test]
fn a_write_under_a_twin_followed_by_its_new_twin_passes() {
    write_under_a_twin(true).accepted();
}

// ---- a read needs the content full --------------------------------------------------------

/// `f = function (p: Ptr(u64), t: 0 Content(u64)[, full: 0 Eq(t,
/// .Init(0))]) -> Ptr(u64) { a = read p.deref; p }` with `t` the twin of
/// `p.deref`.
fn read_under_a_twin(with_fact: bool) -> Case {
    let mut m = Mem::new();
    let word = m.word();
    let ty = m.fx.ptr_of(word);
    let p = m.fx.many("p", ty);
    let word = m.word();
    let content = m.content_of(word);
    let key = deref_key(&mut m, 0);
    let t = m.fx.b.twin("t", content, key);
    let mut params = vec![p, t];
    if with_fact {
        let (word, zero) = (m.word(), m.fx.u64_lit(0));
        let full = init_of(&mut m, word, zero);
        let word = m.word();
        params.push(fact(&mut m, "full", 0, word, full));
    }
    let depth = u32::try_from(params.len()).unwrap_or(0);
    // Under the parameters and `a`.
    let back = m.fx.var(depth);
    // Under the parameters.
    let pointer = m.fx.b.cell(depth - 1);
    let pointee = m.fx.b.val_place(pointer);
    let read = m.fx.b.read(pointee);
    let read = m.fx.here(read);
    let word = m.word();
    let body = m.fx.binding("a", Written::None, word, read, back);
    let word = m.word();
    let result = m.fx.ptr_of(word);
    let f = m.func("f", &params, result, body, false);
    m.case(f)
}

#[test]
fn a_read_of_a_content_not_decided_full_is_refused() {
    read_under_a_twin(false).refused(Why::Content);
}

#[test]
fn a_read_of_a_content_a_fact_decides_full_passes() {
    read_under_a_twin(true).accepted();
}

// ---- a write to a linear cell needs it empty --------------------------------------------

/// `f = function (p: Ptr(Ptr(u64)), q: Ptr(u64), old: 0 Ptr(u64), t: 0
/// Content(Ptr(u64)), held: 0 Eq(t, <.Init(old) or .Uninit>)) ->
/// Ptr(Ptr(u64)) { mut p.deref = q; twin p.deref = .Init(q); p }` with `t`
/// the twin of `p.deref`.
fn write_over(full: bool) -> Case {
    let mut m = Mem::new();
    let pointer_ty = |m: &mut Mem| {
        let word = m.word();
        m.fx.ptr_of(word)
    };
    let inner = pointer_ty(&mut m);
    let ty = m.fx.ptr_of(inner);
    let p = m.fx.many("p", ty);
    let ty = pointer_ty(&mut m);
    let q = m.fx.many("q", ty);
    let ty = pointer_ty(&mut m);
    let old = m.fx.erased("old", ty);
    let elem = pointer_ty(&mut m);
    let content = m.content_of(elem);
    let key = deref_key(&mut m, 2);
    let t = m.fx.b.twin("t", content, key);
    let stated = if full {
        let (elem, old) = (pointer_ty(&mut m), m.fx.var(1));
        init_of(&mut m, elem, old)
    } else {
        let elem = pointer_ty(&mut m);
        m.uninit_of(elem)
    };
    let elem = pointer_ty(&mut m);
    let held = fact(&mut m, "held", 0, elem, stated);
    // Under `[p, q, old, t, held, _w, twin]`.
    let back = m.fx.var(6);
    // Under `[p, q, old, t, held, _w]`.
    let key = deref_key(&mut m, 5);
    let elem = pointer_ty(&mut m);
    let content = m.content_of(elem);
    let (elem, q_here) = (pointer_ty(&mut m), m.fx.var(4));
    let written = init_of(&mut m, elem, q_here);
    let body = m.fx.b.twin_let(key, content, written, back);
    // Under `[p, q, old, t, held]`.
    let pointer = m.fx.b.cell(4);
    let pointee = m.fx.b.val_place(pointer);
    let q_here = m.fx.var(3);
    let write = m.fx.b.write(pointee, q_here);
    let write = m.fx.here(write);
    let unit = m.unit();
    let body = m.fx.binding("_w", Written::None, unit, write, body);
    let inner = pointer_ty(&mut m);
    let result = m.fx.ptr_of(inner);
    let f = m.func("f", &[p, q, old, t, held], result, body, false);
    m.case(f)
}

#[test]
fn a_write_over_a_full_linear_content_is_refused() {
    write_over(true).refused(Why::Content);
}

#[test]
fn a_write_into_an_empty_linear_cell_passes() {
    write_over(false).accepted();
}

// ---- a read in an erased position ---------------------------------------------------------

/// `f = function (p: Ptr(Ptr(u64)), old: 0 Ptr(u64), t: 0 Content(Ptr(u64)),
/// full: 0 Eq(t, .Init(old))) -> Ptr(Ptr(u64)) { _u = look(x = read
/// p.deref); p }` with `t` the twin of `p.deref`, and `look` taking `x`
/// erased or at runtime. No twin is bound after the call.
fn read_as_an_argument(erased: bool) -> Case {
    let mut m = Mem::new();
    let look = taking_a_pointer(&mut m, "look", erased);
    let pointer_ty = |m: &mut Mem| {
        let word = m.word();
        m.fx.ptr_of(word)
    };
    let inner = pointer_ty(&mut m);
    let ty = m.fx.ptr_of(inner);
    let p = m.fx.many("p", ty);
    let ty = pointer_ty(&mut m);
    let old = m.fx.erased("old", ty);
    let elem = pointer_ty(&mut m);
    let content = m.content_of(elem);
    let key = deref_key(&mut m, 1);
    let t = m.fx.b.twin("t", content, key);
    let (elem, old_here) = (pointer_ty(&mut m), m.fx.var(1));
    let stated = init_of(&mut m, elem, old_here);
    let elem = pointer_ty(&mut m);
    let full = fact(&mut m, "full", 0, elem, stated);
    // Under `[p, old, t, full, _u]`.
    let back = m.fx.var(4);
    let back = m.fx.here(back);
    // Under `[p, old, t, full]`.
    let pointer = m.fx.b.cell(3);
    let pointee = m.fx.b.val_place(pointer);
    let read = m.fx.b.read(pointee);
    let call = m.fx.call(look, &[read]);
    let unit = m.unit();
    let body = m.fx.binding("_u", Written::None, unit, call, back);
    let inner = pointer_ty(&mut m);
    let result = m.fx.ptr_of(inner);
    let f = m.func("f", &[p, old, t, full], result, body, false);
    m.case(f)
}

#[test]
fn a_runtime_read_of_a_linear_content_owes_the_empty_twin_after_it() {
    read_as_an_argument(false).refused(Why::Twin);
}

#[test]
fn a_read_in_an_erased_position_moves_nothing() {
    read_as_an_argument(true).accepted();
}

// ---- the forget ---------------------------------------------------------------------------

/// `f = function (p: Ptr(E), old: 0 E, t: 0 Content(E), full: 0 Eq(t,
/// .Init(old))) -> Unit { twin p.deref = .Uninit; release(p) }` with `E` a
/// `u64` or a `Ptr(u64)`: the content let go with no operation, and the
/// empty cell given to a function that takes it as it is.
fn forget(linear: bool) -> Case {
    let mut m = Mem::new();
    let elem = |m: &mut Mem| {
        let word = m.word();
        if linear { m.fx.ptr_of(word) } else { word }
    };
    let inner = elem(&mut m);
    let ty = m.fx.ptr_of(inner);
    let x = m.fx.many("x", ty);
    let unit = m.unit();
    let release_ty = m.fx.b.pi(&[x], unit);
    let release =
        m.fx.declare("release", release_ty, None, GlobalKind::Extern, false);
    let inner = elem(&mut m);
    let ty = m.fx.ptr_of(inner);
    let p = m.fx.many("p", ty);
    let ty = elem(&mut m);
    let old = m.fx.erased("old", ty);
    let inner = elem(&mut m);
    let content = m.content_of(inner);
    let key = deref_key(&mut m, 1);
    let t = m.fx.b.twin("t", content, key);
    let (inner, old_here) = (elem(&mut m), m.fx.var(1));
    let stated = init_of(&mut m, inner, old_here);
    let inner = elem(&mut m);
    let full = fact(&mut m, "full", 0, inner, stated);
    // Under `[p, old, t, full, twin]`.
    let p_here = m.fx.var(4);
    let back = m.fx.call(release, &[p_here]);
    // Under `[p, old, t, full]`.
    let key = deref_key(&mut m, 3);
    let inner = elem(&mut m);
    let content = m.content_of(inner);
    let inner = elem(&mut m);
    let empty = m.uninit_of(inner);
    let body = m.fx.b.twin_let(key, content, empty, back);
    let body = m.fx.here(body);
    let result = m.unit();
    let f = m.func("f", &[p, old, t, full], result, body, false);
    m.case(f)
}

#[test]
fn a_forget_of_a_linear_content_is_refused() {
    forget(true).refused(Why::Twin);
}

#[test]
fn a_forget_of_a_copyable_content_passes() {
    forget(false).accepted();
}

// ---- a cell dies empty or copyable --------------------------------------------------------

/// `f = function (q: E, r: E) -> Unit { x: E = q; a = read x; twin x =
/// .Uninit; _u = drop(a); mut x = r; twin x = .Init(r); () }` with `E` a
/// `Ptr(u64)` or a `u64`: the cell of `x` holds `r` at its `}`.
fn local_at_its_end(linear: bool) -> Case {
    let mut m = Mem::new();
    let elem = move |m: &mut Mem| {
        let word = m.word();
        if linear { m.fx.ptr_of(word) } else { word }
    };
    let ty = elem(&mut m);
    let x = m.fx.many("x", ty);
    let unit = m.unit();
    let drop_ty = m.fx.b.pi(&[x], unit);
    let drop =
        m.fx.declare("drop", drop_ty, None, GlobalKind::Extern, false);
    let ty = elem(&mut m);
    let q = m.fx.many("q", ty);
    let ty = elem(&mut m);
    let r = m.fx.many("r", ty);
    let x_key = |m: &mut Mem, ix: u32| {
        let cell = m.fx.b.cell(ix);
        match m.fx.b.store.place(cell) {
            Some(place) => place,
            None => panic!("the place is in the store"),
        }
    };
    // Under `[q, r, x, a, twin, _u, _w, twin]`: `()`.
    let unit_value = m.unit_value();
    let body = m.fx.here(unit_value);
    // Under `[q, r, x, a, twin, _u, _w]`: the twin of `x` is `.Init(r)`.
    let key = x_key(&mut m, 4);
    let ty = elem(&mut m);
    let content = m.content_of(ty);
    let (ty, r_here) = (elem(&mut m), m.fx.var(5));
    let full = init_of(&mut m, ty, r_here);
    let body = m.fx.b.twin_let(key, content, full, body);
    // Under `[q, r, x, a, twin, _u]`: `mut x = r`.
    let x_here = m.fx.b.cell(3);
    let r_here = m.fx.var(4);
    let write = m.fx.b.write(x_here, r_here);
    let unit = m.unit();
    let body = m.fx.binding("_w", Written::None, unit, write, body);
    // Under `[q, r, x, a, twin]`: `_u = drop(a)`.
    let a_here = m.fx.var(1);
    let call = m.fx.call(drop, &[a_here]);
    let unit = m.unit();
    let body = m.fx.binding("_u", Written::None, unit, call, body);
    // Under `[q, r, x, a]`: the twin of `x` is `.Uninit`, moved out or let go.
    let key = x_key(&mut m, 1);
    let ty = elem(&mut m);
    let content = m.content_of(ty);
    let ty = elem(&mut m);
    let empty = m.uninit_of(ty);
    let body = m.fx.b.twin_let(key, content, empty, body);
    // Under `[q, r, x]`: `a = read x`.
    let x_here = m.fx.b.cell(0);
    let read = m.fx.b.read(x_here);
    let ty = elem(&mut m);
    let body = m.fx.binding("a", Written::None, ty, read, body);
    // Under `[q, r]`: `x = q`.
    let q_here = m.fx.var(1);
    let ty = elem(&mut m);
    let body = m.fx.binding("x", Written::None, ty, q_here, body);
    let unit = m.unit();
    let f = m.func("f", &[q, r], unit, body, false);
    m.case(f)
}

#[test]
fn a_cell_that_dies_holding_a_linear_content_is_refused() {
    local_at_its_end(true).refused(Why::Dies);
}

#[test]
fn a_cell_that_dies_holding_a_copyable_content_passes() {
    local_at_its_end(false).accepted();
}

// ---- a stack address stays in its frame ---------------------------------------------------

/// `Region`, `heap`, `stack` and `Ptr(T, id)`, declared as `memory.lus` does.
struct Regions {
    ptr: GlobalId,
    heap: GlobalId,
    stack: GlobalId,
}

fn regions(m: &mut Mem) -> Regions {
    let zero = m.fx.b.sort_of(SortClass::Zero);
    let region = m.fx.b.declare("Region", zero);
    let region_ty = m.fx.b.global(region);
    let heap = m.fx.b.declare("heap", region_ty);
    let region_ty = m.fx.b.global(region);
    let stack = m.fx.b.declare("stack", region_ty);
    let one = m.fx.b.sort_of(SortClass::One);
    let t = m.fx.erased("T", one);
    let region_ty = m.fx.b.global(region);
    let id = m.fx.many("id", region_ty);
    let one = m.fx.b.sort_of(SortClass::One);
    let ptr_ty = m.fx.b.pi(&[t, id], one);
    let ptr = m.fx.b.declare_global(
        "Ptr",
        ptr_ty,
        None,
        lus_core::term::Unfold::Transparent,
        GlobalKind::Extern,
    );
    let builtins = m.fx.b.signature.builtins_mut();
    builtins.ptr = Some(ptr);
    builtins.heap = Some(heap);
    builtins.stack = Some(stack);
    Regions { ptr, heap, stack }
}

/// `Ptr(held, region)`.
fn pointer(m: &mut Mem, regions: &Regions, held: TermId, region: GlobalId) -> TermId {
    let head = m.fx.b.global(regions.ptr);
    let region = m.fx.b.global(region);
    m.fx.b.app(head, &[held, region])
}

/// `f = function (p: Ptr(u64, R)) -> Ptr(u64, R) { p }`, with `R` the stack
/// or the heap.
fn returned(on_the_stack: bool) -> Case {
    let mut m = Mem::new();
    let regions = regions(&mut m);
    let region = if on_the_stack {
        regions.stack
    } else {
        regions.heap
    };
    let word = m.word();
    let ty = pointer(&mut m, &regions, word, region);
    let p = m.fx.many("p", ty);
    let body = m.fx.var(0);
    let word = m.word();
    let result = pointer(&mut m, &regions, word, region);
    let f = m.func("f", &[p], result, body, false);
    m.case(f)
}

#[test]
fn a_stack_address_returned_is_refused() {
    returned(true).refused_in(Why::Frame);
}

#[test]
fn a_heap_address_returned_passes() {
    returned(false).accepted();
}

/// `f = function (p: Ptr(Ptr(u64, R), heap), s: Ptr(u64, R)) -> Unit { mut
/// p.deref = s; release(p) }`, with `R` the stack or the heap.
fn stored(on_the_stack: bool) -> Case {
    let mut m = Mem::new();
    let regions = regions(&mut m);
    let region = if on_the_stack {
        regions.stack
    } else {
        regions.heap
    };
    let outer = |m: &mut Mem| {
        let word = m.word();
        let inner = pointer(m, &regions, word, region);
        pointer(m, &regions, inner, regions.heap)
    };
    let ty = outer(&mut m);
    let p = m.fx.many("p", ty);
    let unit = m.unit();
    let release_ty = m.fx.b.pi(&[p], unit);
    let release =
        m.fx.declare("release", release_ty, None, GlobalKind::Extern, false);
    let ty = outer(&mut m);
    let p = m.fx.many("p", ty);
    let word = m.word();
    let ty = pointer(&mut m, &regions, word, region);
    let s = m.fx.many("s", ty);
    // Under `[p, s, _w]`.
    let p_here = m.fx.var(2);
    let back = m.fx.call(release, &[p_here]);
    // Under `[p, s]`.
    let pointer_at = m.fx.b.cell(1);
    let pointee = m.fx.b.val_place(pointer_at);
    let s_here = m.fx.var(0);
    let write = m.fx.b.write(pointee, s_here);
    let write = m.fx.here(write);
    let unit = m.unit();
    let body = m.fx.binding("_w", Written::None, unit, write, back);
    let unit = m.unit();
    let f = m.func("f", &[p, s], unit, body, false);
    m.case(f)
}

#[test]
fn a_stack_address_stored_in_memory_is_refused() {
    stored(true).refused(Why::Frame);
}

#[test]
fn a_heap_address_stored_in_memory_passes() {
    stored(false).accepted();
}

/// `f = function (p: Ptr(u64, R)) -> Unit { release(loop (s: Ptr(u64, R) =
/// p) { s }) }`, with `R` the stack or the heap.
fn loop_state(on_the_stack: bool) -> Case {
    let mut m = Mem::new();
    let regions = regions(&mut m);
    let region = if on_the_stack {
        regions.stack
    } else {
        regions.heap
    };
    let word = m.word();
    let ty = pointer(&mut m, &regions, word, region);
    let x = m.fx.many("x", ty);
    let unit = m.unit();
    let release_ty = m.fx.b.pi(&[x], unit);
    let release =
        m.fx.declare("release", release_ty, None, GlobalKind::Extern, false);
    let word = m.word();
    let ty = pointer(&mut m, &regions, word, region);
    let p = m.fx.many("p", ty);
    let word = m.word();
    let ty = pointer(&mut m, &regions, word, region);
    let s = m.fx.many("s", ty);
    // Under `[p, s, self]`: the state leaves the loop.
    let body = m.fx.var(1);
    let word = m.word();
    let result = pointer(&mut m, &regions, word, region);
    let looped = m.fx.loop_fix(
        "loop",
        &[s],
        result,
        body,
        lus_core::term::Unfold::Transparent,
    );
    let looped = m.fx.here(looped);
    let p_here = m.fx.var(0);
    let run = m.fx.b.app(looped, &[p_here]);
    let body = m.fx.call(release, &[run]);
    let unit = m.unit();
    let f = m.func("f", &[p], unit, body, false);
    m.case(f)
}

#[test]
fn a_stack_address_as_the_state_of_a_loop_is_refused() {
    loop_state(true).refused_in(Why::Frame);
}

#[test]
fn a_heap_address_as_the_state_of_a_loop_passes() {
    loop_state(false).accepted();
}

/// `match n { stop => release(p), more(k) => other(p, k) }` under `[p, n]`,
/// each branch with its hypothesis: the call of `other` is in tail position.
fn release_or_pass(
    m: &mut Mem,
    count: &Count,
    (release, other): (GlobalId, GlobalId),
    mark: bool,
) -> TermId {
    // `stop` under `[p, n, same]`, `more` under `[p, n, k, same]`.
    let p_here = m.fx.var(2);
    let released = m.fx.call(release, &[p_here]);
    let (p_here, k) = (m.fx.var(3), m.fx.var(1));
    let passed = m.fx.call(other, &[p_here, k]);
    let passed = if mark { m.fx.here(passed) } else { passed };
    let scrutinee = m.fx.var(0);
    let unit = m.unit();
    let matched = m.fx.b.match_on(
        scrutinee,
        count.ty,
        unit,
        &[(count.stop, released), (count.more, passed)],
    );
    count_hypotheses(&mut m.fx, count, matched, 0)
}

/// `f = function (p: Ptr(u64, R), n: Count) -> Unit { match n { stop =>
/// release(p), more(k) => g(p, k) } }` and `g` the same with `f`: a cycle
/// of two definitions, each passing `p` to the other in a tail call, with
/// `R` the stack or the heap.
fn passed_around_a_cycle(on_the_stack: bool) -> Case {
    let mut m = Mem::new();
    let regions = regions(&mut m);
    let count = count(&mut m.fx);
    let region = if on_the_stack {
        regions.stack
    } else {
        regions.heap
    };
    let params = |m: &mut Mem| {
        let word = m.word();
        let ty = pointer(m, &regions, word, region);
        let p = m.fx.many("p", ty);
        let ty = m.fx.b.type_con(count.ty);
        let n = m.fx.many("n", ty);
        [p, n]
    };
    let word = m.word();
    let ty = pointer(&mut m, &regions, word, region);
    let x = m.fx.many("x", ty);
    let unit = m.unit();
    let release_ty = m.fx.b.pi(&[x], unit);
    let release =
        m.fx.declare("release", release_ty, None, GlobalKind::Extern, false);
    let binders = params(&mut m);
    let unit = m.unit();
    let f_ty = m.fx.b.pi(&binders, unit);
    let f = m.fx.declare("f", f_ty, None, GlobalKind::Def, false);
    let body = release_or_pass(&mut m, &count, (release, f), false);
    let binders = params(&mut m);
    let unit = m.unit();
    let g = m.func("g", &binders, unit, body, false);
    let body = release_or_pass(&mut m, &count, (release, g), true);
    let binders = params(&mut m);
    let value = m.fx.b.lam(&binders, body);
    if let Err(error) = m.fx.b.signature.set_global_body(f, value) {
        panic!("the core said: {error}");
    }
    m.case(f)
}

#[test]
fn a_stack_address_passed_to_a_tail_call_of_the_same_cycle_is_refused() {
    passed_around_a_cycle(true).refused(Why::Frame);
}

#[test]
fn a_heap_address_passed_to_a_tail_call_of_the_same_cycle_passes() {
    passed_around_a_cycle(false).accepted();
}

// ---- a write to a field ---------------------------------------------------------------------

/// `f = function (p: Ptr(R), old: 0 R, t: 0 Content(R), full: 0 Eq(t,
/// .Init(old))) -> Ptr(R) { mut p.a = 5; twin p.deref = .Init((<5 or 6>,
/// old.b)); p }` with `R = (a: u64, b: u64)` and `t` the twin of `p.deref`.
fn field_write(held: u64) -> Case {
    let mut m = Mem::new();
    let record = |m: &mut Mem| {
        let word = m.word();
        let a = m.fx.many("a", word);
        let word = m.word();
        let b = m.fx.many("b", word);
        m.fx.b.tuple_ty(&[a, b])
    };
    let inner = record(&mut m);
    let ty = m.fx.ptr_of(inner);
    let p = m.fx.many("p", ty);
    let ty = record(&mut m);
    let old = m.fx.erased("old", ty);
    let inner = record(&mut m);
    let content = m.content_of(inner);
    let key = deref_key(&mut m, 1);
    let t = m.fx.b.twin("t", content, key);
    let (inner, old_here) = (record(&mut m), m.fx.var(1));
    let stated = init_of(&mut m, inner, old_here);
    let inner = record(&mut m);
    let full = fact(&mut m, "full", 0, inner, stated);
    // Under `[p, old, t, full, _w, twin]`.
    let back = m.fx.var(5);
    // Under `[p, old, t, full, _w]`.
    let key = deref_key(&mut m, 4);
    let inner = record(&mut m);
    let content = m.content_of(inner);
    let old_here = m.fx.var(3);
    let old_b = m.fx.b.proj(old_here, 1, "b");
    let number = m.fx.u64_lit(held);
    let ty = record(&mut m);
    let replaced = m.fx.b.tuple(ty, &[number, old_b]);
    let inner = record(&mut m);
    let written = init_of(&mut m, inner, replaced);
    let body = m.fx.b.twin_let(key, content, written, back);
    let body = m.fx.here(body);
    // Under `[p, old, t, full]`: `mut p.a = 5`.
    let pointer_at = m.fx.b.cell(3);
    let pointee = m.fx.b.val_place(pointer_at);
    let field = m.fx.b.proj_place(pointee, 0, "a");
    let five = m.fx.u64_lit(5);
    let write = m.fx.b.write(field, five);
    let unit = m.unit();
    let body = m.fx.binding("_w", Written::None, unit, write, body);
    let inner = record(&mut m);
    let result = m.fx.ptr_of(inner);
    let f = m.func("f", &[p, old, t, full], result, body, false);
    m.case(f)
}

#[test]
fn a_twin_after_a_field_write_that_holds_another_value_is_refused() {
    field_write(6).refused(Why::Twin);
}

#[test]
fn a_twin_after_a_field_write_holds_the_record_with_the_field_replaced() {
    field_write(5).accepted();
}

// ---- the twin after a call with a writer ------------------------------------------------------

/// What a writer lends: a `u64`, or a token, a `1` type with no size.
#[derive(Clone, Copy, PartialEq)]
enum Lent {
    Word,
    Token,
}

/// The type a writer lends, as a term: `u64`, or the token `Heap` of the
/// world, declared the first time it is asked for.
fn lent_ty(m: &mut Mem, lent: Lent, token: &mut Option<GlobalId>) -> TermId {
    match lent {
        Lent::Word => m.word(),
        Lent::Token => {
            let heap = match *token {
                Some(heap) => heap,
                None => {
                    let one = m.fx.b.sort_of(SortClass::One);
                    let heap = m.fx.declare("Heap", one, None, GlobalKind::Extern, false);
                    *token = Some(heap);
                    heap
                }
            };
            m.fx.b.global(heap)
        }
    }
}

/// The binders `c: 0 Place, m: Mut(T, c), m_in: 0 Content(T)` with `m_in`
/// the twin of `m.deref`, and the result `(m_out: 0 Content(T), r: u64)`
/// with `m_out` the out twin of `m.deref` (`lang.md` 4.6).
fn writer_signature(
    m: &mut Mem,
    lent: Lent,
    token: &mut Option<GlobalId>,
    names: [&str; 3],
) -> (Vec<Binder>, TermId) {
    let place = m.place_ty();
    let c = m.fx.erased(names[0], place);
    let held = lent_ty(m, lent, token);
    let named = m.fx.b.abstract_place(0);
    let writer = m.fx.b.mut_ty(held, named);
    let w = m.fx.many(names[1], writer);
    let held = lent_ty(m, lent, token);
    let content = m.content_of(held);
    let key = deref_key(m, 0);
    let t = m.fx.b.twin(names[2], content, key);
    let result = out_tuple(m, lent, token, Some(1));
    (vec![c, w, t], result)
}

/// `(m_out: 0 Content(T), r: u64)`, with `m_out` the out twin of the
/// writer at `writer` when one is given.
fn out_tuple(m: &mut Mem, lent: Lent, token: &mut Option<GlobalId>, writer: Option<u32>) -> TermId {
    let held = lent_ty(m, lent, token);
    let content = m.content_of(held);
    let out = match writer {
        Some(ix) => {
            let key = deref_key(m, ix);
            m.fx.b.twin("m_out", content, key)
        }
        None => m.fx.erased("m_out", content),
    };
    let word = m.word();
    let r = m.fx.many("r", word);
    m.fx.b.tuple_ty(&[out, r])
}

/// How the caller of a writer binds the twin of the cell it lent, and
/// what it hands back as its own out twin.
#[derive(Clone, Copy, PartialEq)]
enum After {
    /// The twin is the callee's out twin, and it is handed back.
    Kept,
    /// The twin is bound to what it held before the call.
    Stale,
    /// No twin is bound after the call.
    Unbound,
    /// The twin is the callee's out twin, and the one it held on entry is
    /// handed back.
    HandsBackStale,
}

/// `g = extern function (c: 0 Place, m: Mut(T, c), m_in) -> (m_out, r:
/// u64)` and `f = function (c: 0 Place, w: Mut(T, c), t) -> (w_out, r: u64)
/// { res = g(c, w, t); twin w.deref = <res.m_out>; (<twin>, res.r) }`: the
/// writer passed on, and the twin after the call as `after` says.
fn writer_passed_on(lent: Lent, after: After) -> Case {
    let mut m = Mem::new();
    let mut token = None;
    let (params, result) = writer_signature(&mut m, lent, &mut token, ["c", "m", "m_in"]);
    let ty = m.fx.b.pi(&params, result);
    let g = m.fx.declare("g", ty, None, GlobalKind::Extern, false);

    let (params, result) = writer_signature(&mut m, lent, &mut token, ["c", "w", "t"]);
    // Under `[c, w, t, res, twin]`, or `[c, w, t, res]` with no twin.
    let depth = if after == After::Unbound { 4 } else { 5 };
    let handed = match after {
        After::Kept | After::Stale => m.fx.var(0),
        After::HandsBackStale => m.fx.var(2),
        After::Unbound => {
            let res = m.fx.var(0);
            m.fx.b.proj(res, 0, "m_out")
        }
    };
    let res = m.fx.var(depth - 4);
    let r = m.fx.b.proj(res, 1, "r");
    let tuple_ty = out_tuple(&mut m, lent, &mut token, Some(depth - 2));
    let tail = m.fx.b.tuple(tuple_ty, &[handed, r]);
    let body = if after == After::Unbound {
        tail
    } else {
        // Under `[c, w, t, res]`.
        let value = if after == After::Stale {
            m.fx.var(1)
        } else {
            let res = m.fx.var(0);
            m.fx.b.proj(res, 0, "m_out")
        };
        let key = deref_key(&mut m, 2);
        let held = lent_ty(&mut m, lent, &mut token);
        let content = m.content_of(held);
        m.fx.b.twin_let(key, content, value, tail)
    };
    // Under `[c, w, t]`.
    let args = [m.fx.var(2), m.fx.var(1), m.fx.var(0)];
    let call = m.fx.call(g, &args);
    let res_ty = out_tuple(&mut m, lent, &mut token, Some(1));
    let body = m.fx.binding("res", Written::None, res_ty, call, body);
    let f = m.func("f", &params, result, body, false);
    m.case(f)
}

#[test]
fn a_twin_after_a_call_with_a_writer_that_is_not_the_out_twin_is_refused() {
    writer_passed_on(Lent::Word, After::Stale).refused_in(Why::Twin);
}

#[test]
fn a_call_with_a_writer_not_followed_by_a_new_twin_is_refused() {
    writer_passed_on(Lent::Word, After::Unbound).refused_in(Why::Twin);
}

#[test]
fn an_out_twin_that_is_not_the_last_twin_of_the_cell_is_refused() {
    writer_passed_on(Lent::Word, After::HandsBackStale).refused_in(Why::Twin);
}

#[test]
fn a_twin_after_a_call_with_a_writer_is_the_callee_s_out_twin() {
    writer_passed_on(Lent::Word, After::Kept).accepted();
}

#[test]
fn a_twin_of_a_lent_token_after_a_call_that_is_not_the_out_twin_is_refused() {
    writer_passed_on(Lent::Token, After::Stale).refused_in(Why::Twin);
}

#[test]
fn an_out_twin_of_a_lent_token_that_is_not_the_last_twin_is_refused() {
    writer_passed_on(Lent::Token, After::HandsBackStale).refused_in(Why::Twin);
}

#[test]
fn a_lent_token_has_a_twin_checked_as_any() {
    writer_passed_on(Lent::Token, After::Kept).accepted();
}

/// `g` as in [`writer_passed_on`], and `f = function (p: Ptr(u64), t: 0
/// Content(u64)) -> Ptr(u64) { res = g(p.deref, mut p.deref, t); twin
/// p.deref = <res.m_out or t>; p }` with `t` the twin of `p.deref`: a lend
/// of a cell of the caller.
fn writer_of_a_pointee(kept: bool) -> Case {
    let mut m = Mem::new();
    let mut token = None;
    let (params, result) = writer_signature(&mut m, Lent::Word, &mut token, ["c", "m", "m_in"]);
    let ty = m.fx.b.pi(&params, result);
    let g = m.fx.declare("g", ty, None, GlobalKind::Extern, false);

    let word = m.word();
    let ty = m.fx.ptr_of(word);
    let p = m.fx.many("p", ty);
    let word = m.word();
    let content = m.content_of(word);
    let key = deref_key(&mut m, 0);
    let t = m.fx.b.twin("t", content, key);
    // Under `[p, t, res, twin]`.
    let tail = m.fx.var(3);
    // Under `[p, t, res]`.
    let value = if kept {
        let res = m.fx.var(0);
        m.fx.b.proj(res, 0, "m_out")
    } else {
        m.fx.var(1)
    };
    let key = deref_key(&mut m, 2);
    let word = m.word();
    let content = m.content_of(word);
    let body = m.fx.b.twin_let(key, content, value, tail);
    // Under `[p, t]`.
    let pointer = m.fx.b.cell(1);
    let pointee = m.fx.b.val_place(pointer);
    let named = m.fx.b.place_term(pointee);
    let pointer = m.fx.b.cell(1);
    let pointee = m.fx.b.val_place(pointer);
    let lent = m.fx.b.lend(LendKind::Mut, pointee);
    let twin = m.fx.var(0);
    let call = m.fx.call(g, &[named, lent, twin]);
    let res_ty = out_tuple(&mut m, Lent::Word, &mut token, Some(1));
    let body = m.fx.binding("res", Written::None, res_ty, call, body);
    let word = m.word();
    let result = m.fx.ptr_of(word);
    let f = m.func("f", &[p, t], result, body, false);
    m.case(f)
}

#[test]
fn a_twin_of_a_lent_pointee_that_is_not_the_out_twin_is_refused() {
    writer_of_a_pointee(false).refused_in(Why::Twin);
}

#[test]
fn an_out_twin_no_fact_speaks_of_leaves_the_cell_unknown() {
    // The pointer given back points to a cell the callee may have left empty.
    writer_of_a_pointee(true).refused_in(Why::Content);
}

/// `(m_out: 0 Content(u64), v: 0 u64, full: 0 Eq(Content(u64), m_out,
/// .Init(v)), r: u64)`, with `m_out` the out twin of the writer at `writer`
/// when one is given: what a writer leaves when its result states nothing
/// else (`lang.md` 4.6).
fn full_out_tuple(m: &mut Mem, writer: Option<u32>) -> TermId {
    let word = m.word();
    let content = m.content_of(word);
    let out = match writer {
        Some(ix) => {
            let key = deref_key(m, ix);
            m.fx.b.twin("m_out", content, key)
        }
        None => m.fx.erased("m_out", content),
    };
    let word = m.word();
    let v = m.fx.erased("v", word);
    // Under `[m_out, v]`.
    let word = m.word();
    let content = m.content_of(word);
    let (word, held) = (m.word(), m.fx.var(0));
    let full = init_of(m, word, held);
    let twin = m.fx.var(1);
    let eq = m.fx.eq_of(content, twin, full);
    let full = m.fx.erased("full", eq);
    let word = m.word();
    let r = m.fx.many("r", word);
    m.fx.b.tuple_ty(&[out, v, full, r])
}

/// `g = extern function (c: 0 Place, m: Mut(u64, c), m_in) -> (m_out, v,
/// full: Eq(m_out, .Init(v)), r: u64)` and `f = function (p: Ptr(u64), t: 0
/// Content(u64)) -> Ptr(u64) { res = g(p.deref, mut p.deref, t); twin
/// p.deref = res.m_out; [full: 0 Eq(p.deref, .Init(res.v)) = res.full;] p
/// }`: the cell is full after the call by the fact the callee gives, when
/// it is bound.
fn writer_that_leaves_a_fact(bound: bool) -> Case {
    let mut m = Mem::new();
    let place = m.place_ty();
    let c = m.fx.erased("c", place);
    let word = m.word();
    let named = m.fx.b.abstract_place(0);
    let writer = m.fx.b.mut_ty(word, named);
    let w = m.fx.many("m", writer);
    let word = m.word();
    let content = m.content_of(word);
    let key = deref_key(&mut m, 0);
    let t = m.fx.b.twin("m_in", content, key);
    let result = full_out_tuple(&mut m, Some(1));
    let ty = m.fx.b.pi(&[c, w, t], result);
    let g = m.fx.declare("g", ty, None, GlobalKind::Extern, false);

    let word = m.word();
    let ty = m.fx.ptr_of(word);
    let p = m.fx.many("p", ty);
    let word = m.word();
    let content = m.content_of(word);
    let key = deref_key(&mut m, 0);
    let t = m.fx.b.twin("t", content, key);
    let tail = if bound {
        // Under `[p, t, res, twin, full]`.
        let tail = m.fx.var(4);
        // Under `[p, t, res, twin]`.
        let word = m.word();
        let content = m.content_of(word);
        let res = m.fx.var(1);
        let v = m.fx.b.proj(res, 1, "v");
        let word = m.word();
        let full = init_of(&mut m, word, v);
        let twin = m.fx.var(0);
        let eq = m.fx.eq_of(content, twin, full);
        let res = m.fx.var(1);
        let given = m.fx.b.proj(res, 2, "full");
        m.fx.binding("full", Written::None, eq, given, tail)
    } else {
        // Under `[p, t, res, twin]`.
        m.fx.var(3)
    };
    // Under `[p, t, res]`.
    let res = m.fx.var(0);
    let value = m.fx.b.proj(res, 0, "m_out");
    let key = deref_key(&mut m, 2);
    let word = m.word();
    let content = m.content_of(word);
    let body = m.fx.b.twin_let(key, content, value, tail);
    // Under `[p, t]`.
    let pointer = m.fx.b.cell(1);
    let pointee = m.fx.b.val_place(pointer);
    let named = m.fx.b.place_term(pointee);
    let pointer = m.fx.b.cell(1);
    let pointee = m.fx.b.val_place(pointer);
    let lent = m.fx.b.lend(LendKind::Mut, pointee);
    let twin = m.fx.var(0);
    let call = m.fx.call(g, &[named, lent, twin]);
    let res_ty = full_out_tuple(&mut m, Some(1));
    let body = m.fx.binding("res", Written::None, res_ty, call, body);
    let word = m.word();
    let result = m.fx.ptr_of(word);
    let f = m.func("f", &[p, t], result, body, false);
    m.case(f)
}

/// `g = extern function (c: 0 Place, m: Mut(u64, c), m_in) -> (m_out, r:
/// u64)`, with `m_out` the out twin of `m.deref` or a content that is
/// none, and `f = function () -> Unit { k: function (c, m, m_in) -> (m_out,
/// r) = g; unit }` with `m_out` the out twin: a function value fits a type
/// with twins only when it has the same.
fn function_value_with_twins(marked: bool) -> Case {
    let mut m = Mem::new();
    let mut token = None;
    let (params, _) = writer_signature(&mut m, Lent::Word, &mut token, ["c", "m", "m_in"]);
    let result = out_tuple(&mut m, Lent::Word, &mut token, marked.then_some(1));
    let ty = m.fx.b.pi(&params, result);
    let g = m.fx.declare("g", ty, None, GlobalKind::Extern, false);

    // Under `[k]`.
    let body = m.unit_value();
    let body = m.fx.here(body);
    let (params, result) = writer_signature(&mut m, Lent::Word, &mut token, ["c", "m", "m_in"]);
    let expected = m.fx.b.pi(&params, result);
    let value = m.fx.b.global(g);
    let body = m.fx.binding("k", Written::None, expected, value, body);
    let unit = m.unit();
    let f = m.func("f", &[], unit, body, false);
    m.case(f)
}

#[test]
fn a_function_whose_result_has_no_out_twin_where_one_is_asked_is_refused() {
    function_value_with_twins(false).refused_in(Why::Mismatch);
}

#[test]
fn a_function_whose_result_has_the_out_twin_asked_for_passes() {
    function_value_with_twins(true).accepted();
}

#[test]
fn a_cell_lent_to_a_writer_is_full_after_it_by_the_fact_its_result_gives() {
    writer_that_leaves_a_fact(true).accepted();
}

#[test]
fn a_cell_lent_to_a_writer_whose_fact_is_not_bound_is_not_known_full() {
    writer_that_leaves_a_fact(false).refused_in(Why::Content);
}

/// `f = function (c: 0 Place, x: Mut(Ptr(u64), c), t: 0 Ptr(u64)[, q:
/// Ptr(u64)]) -> Ptr(u64) { a = read x.deref; twin x.deref = .Uninit; [mut
/// x.deref = q; twin x.deref = .Init(q);] a }` with `t` the twin of
/// `x.deref`, full of its value: a writer whose result gives no out twin
/// leaves its cell full, or is refused.
fn writer_with_no_out_twin(filled: bool) -> Case {
    let mut m = Mem::new();
    let (params, result, body) = writer_leaving_its_cell(&mut m, filled);
    let f = m.func("f", &params, result, body, false);
    m.case(f)
}

/// `f = function () -> Unit { k: function (..) -> Ptr(u64) = function (..)
/// { .. }; unit }` with the function of [`writer_with_no_out_twin`] as a
/// lambda: its exits are checked as a function's are (`lang.md` 4.5).
fn lambda_with_no_out_twin(filled: bool) -> Case {
    let mut m = Mem::new();
    let (params, result, body) = writer_leaving_its_cell(&mut m, filled);
    let ty = m.fx.b.pi(&params, result);
    let lambda = m.fx.b.lam(&params, body);
    // Under `[k]`.
    let unit = m.unit_value();
    let rest = m.fx.here(unit);
    let body = m.fx.binding("k", Written::None, ty, lambda, rest);
    let unit = m.unit();
    let f = m.func("f", &[], unit, body, false);
    m.case(f)
}

/// The parameters, the result and the body of the function of
/// [`writer_with_no_out_twin`].
fn writer_leaving_its_cell(m: &mut Mem, filled: bool) -> (Vec<Binder>, TermId, TermId) {
    let place = m.place_ty();
    let c = m.fx.erased("c", place);
    let word = m.word();
    let held = m.fx.ptr_of(word);
    let named = m.fx.b.abstract_place(0);
    let writer = m.fx.b.mut_ty(held, named);
    let x = m.fx.many("x", writer);
    let word = m.word();
    let held = m.fx.ptr_of(word);
    let key = deref_key(m, 0);
    let t = m.fx.b.twin("t", held, key);
    let mut params = vec![c, x, t];
    // The first free level after the parameters.
    let base: u32 = if filled { 4 } else { 3 };
    let body = if filled {
        let word = m.word();
        let ty = m.fx.ptr_of(word);
        params.push(m.fx.many("q", ty));
        // Under `[c, x, t, q, a, twin, _w, twin]`.
        let tail = m.fx.var(3);
        // Under `[c, x, t, q, a, twin, _w]`.
        let key = deref_key(m, 5);
        let word = m.word();
        let ptr = m.fx.ptr_of(word);
        let content = m.content_of(ptr);
        let word = m.word();
        let ptr = m.fx.ptr_of(word);
        let q = m.fx.var(3);
        let full = init_of(m, ptr, q);
        let body = m.fx.b.twin_let(key, content, full, tail);
        // Under `[c, x, t, q, a, twin]`.
        let pointer = m.fx.b.cell(4);
        let pointee = m.fx.b.val_place(pointer);
        let q = m.fx.var(2);
        let write = m.fx.b.write(pointee, q);
        let unit = m.unit();
        m.fx.binding("_w", Written::None, unit, write, body)
    } else {
        // Under `[c, x, t, a, twin]`.
        m.fx.var(1)
    };
    // Under `[c, x, t, (q,) a]`: the content moved out.
    let key = deref_key(m, base - 1);
    let word = m.word();
    let ptr = m.fx.ptr_of(word);
    let content = m.content_of(ptr);
    let word = m.word();
    let ptr = m.fx.ptr_of(word);
    let empty = m.uninit_of(ptr);
    let body = m.fx.b.twin_let(key, content, empty, body);
    // Under `[c, x, t, (q)]`.
    let pointer = m.fx.b.cell(base - 2);
    let pointee = m.fx.b.val_place(pointer);
    let read = m.fx.b.read(pointee);
    let word = m.word();
    let ptr = m.fx.ptr_of(word);
    let body = m.fx.binding("a", Written::None, ptr, read, body);
    let word = m.word();
    let result = m.fx.ptr_of(word);
    (params, result, body)
}

#[test]
fn a_lambda_that_leaves_its_writer_empty_is_refused() {
    lambda_with_no_out_twin(false).refused_in(Why::Content);
}

#[test]
fn a_lambda_that_fills_its_writer_again_passes() {
    lambda_with_no_out_twin(true).accepted();
}

#[test]
fn a_writer_parameter_left_empty_is_refused() {
    writer_with_no_out_twin(false).refused_in(Why::Content);
}

#[test]
fn a_writer_parameter_filled_again_passes() {
    writer_with_no_out_twin(true).accepted();
}

/// `f = function (c: 0 Place, m: Mut(u64, c), m_in) -> (m_out, r: u64) {
/// mut m.deref = 5; twin m.deref = .Init(5); (<twin or m_in>, 0) }`: a
/// writer that writes, and hands back its last twin or its first.
fn writer_that_writes(kept: bool) -> Case {
    let mut m = Mem::new();
    let (params, result, body) = writing_function(&mut m, kept);
    let f = m.func("f", &params, result, body, false);
    m.case(f)
}

/// `f = function () -> Unit { k: function (..) -> (m_out, r: u64) =
/// function (..) { .. }; unit }` with the function of
/// [`writer_that_writes`] as a lambda: what it hands back as its out twin is
/// checked as a function's is (`lang.md` 4.5, 4.6).
fn lambda_that_writes(kept: bool) -> Case {
    let mut m = Mem::new();
    let (params, result, body) = writing_function(&mut m, kept);
    let ty = m.fx.b.pi(&params, result);
    let lambda = m.fx.b.lam(&params, body);
    // Under `[k]`.
    let unit = m.unit_value();
    let rest = m.fx.here(unit);
    let body = m.fx.binding("k", Written::None, ty, lambda, rest);
    let unit = m.unit();
    let f = m.func("f", &[], unit, body, false);
    m.case(f)
}

/// The parameters, the result and the body of the function of
/// [`writer_that_writes`].
fn writing_function(m: &mut Mem, kept: bool) -> (Vec<Binder>, TermId, TermId) {
    let mut token = None;
    let (params, result) = writer_signature(m, Lent::Word, &mut token, ["c", "m", "m_in"]);
    // Under `[c, m, m_in, _w, twin]`.
    let handed = if kept { m.fx.var(0) } else { m.fx.var(2) };
    let zero = m.fx.u64_lit(0);
    let tuple_ty = out_tuple(m, Lent::Word, &mut token, Some(3));
    let tail = m.fx.b.tuple(tuple_ty, &[handed, zero]);
    // Under `[c, m, m_in, _w]`.
    let key = deref_key(m, 2);
    let word = m.word();
    let content = m.content_of(word);
    let (word, five) = (m.word(), m.fx.u64_lit(5));
    let full = init_of(m, word, five);
    let body = m.fx.b.twin_let(key, content, full, tail);
    // Under `[c, m, m_in]`.
    let writer = m.fx.b.cell(1);
    let pointee = m.fx.b.val_place(writer);
    let five = m.fx.u64_lit(5);
    let write = m.fx.b.write(pointee, five);
    let unit = m.unit();
    let body = m.fx.binding("_w", Written::None, unit, write, body);
    (params, result, body)
}

#[test]
fn a_lambda_that_hands_back_the_content_it_found_after_a_write_is_refused() {
    lambda_that_writes(false).refused_in(Why::Twin);
}

#[test]
fn a_lambda_hands_back_the_last_twin_of_its_cell() {
    lambda_that_writes(true).accepted();
}

#[test]
fn a_writer_that_hands_back_the_content_it_found_after_a_write_is_refused() {
    writer_that_writes(false).refused_in(Why::Twin);
}

#[test]
fn a_writer_hands_back_the_last_twin_of_its_cell() {
    writer_that_writes(true).accepted();
}

// ---- the twins a call gives -------------------------------------------------------------

/// `g = extern function (q: Ptr(u64), t: 0 Content(u64)) -> Unit` with `t`
/// the twin of `q.deref`, and `f = function (p: Ptr(u64)) -> Unit { mut
/// p.deref = 5; g(p, .Init(<5 or 6>)) }`: the twin given is the content the
/// caller's cell holds, or another.
fn twin_given(given: u64) -> Case {
    let mut m = Mem::new();
    let word = m.word();
    let ty = m.fx.ptr_of(word);
    let q = m.fx.many("q", ty);
    let word = m.word();
    let content = m.content_of(word);
    let key = deref_key(&mut m, 0);
    let t = m.fx.b.twin("t", content, key);
    let unit = m.unit();
    let g_ty = m.fx.b.pi(&[q, t], unit);
    let g = m.fx.declare("g", g_ty, None, GlobalKind::Extern, false);
    let word = m.word();
    let ty = m.fx.ptr_of(word);
    let p = m.fx.many("p", ty);
    // Under `[p, _w, twin]`.
    let p_here = m.fx.var(2);
    let (word, number) = (m.word(), m.fx.u64_lit(given));
    let claimed = init_of(&mut m, word, number);
    let call = m.fx.call(g, &[p_here, claimed]);
    let call = m.fx.here(call);
    // Under `[p, _w]`.
    let key = deref_key(&mut m, 1);
    let word = m.word();
    let content = m.content_of(word);
    let (word, five) = (m.word(), m.fx.u64_lit(5));
    let full = init_of(&mut m, word, five);
    let body = m.fx.b.twin_let(key, content, full, call);
    // Under `[p]`.
    let pointer = m.fx.b.cell(0);
    let pointee = m.fx.b.val_place(pointer);
    let five = m.fx.u64_lit(5);
    let write = m.fx.b.write(pointee, five);
    let unit = m.unit();
    let body = m.fx.binding("_w", Written::None, unit, write, body);
    let unit = m.unit();
    let f = m.func("f", &[p], unit, body, false);
    m.case(f)
}

#[test]
fn a_twin_given_to_a_call_that_is_not_the_caller_s_content_is_refused() {
    twin_given(6).refused(Why::Twin);
}

#[test]
fn a_twin_given_to_a_call_is_the_content_of_the_caller_s_cell() {
    twin_given(5).accepted();
}

// ---- a loop that carries a full cell by its value ---------------------------------------

/// How a loop state carries the cell `p.deref`: by its value, `v: 0 u64`,
/// or by its content, `t: 0 Content(u64)`.
#[derive(Clone, Copy, PartialEq)]
enum Carried {
    Value,
    Content,
}

/// `f = function (p: Ptr(u64)) -> Ptr(u64) { mut p.deref = 5; x: u64 =
/// loop (s: 0 <u64 or Content(u64)> = <start>) { read p.deref }; p }` with
/// `s` the twin of `p.deref`: a state of type `u64` stands for `.Init(s)`,
/// so the cell is full by its shape at every turn (`lang.md` 2.14).
fn carried_by(carried: Carried, start: u64) -> Case {
    let mut m = Mem::new();
    let word = m.word();
    let ty = m.fx.ptr_of(word);
    let p = m.fx.many("p", ty);
    // The state, under `[p, _w, twin]`.
    let key = deref_key(&mut m, 2);
    let word = m.word();
    let state_ty = match carried {
        Carried::Value => word,
        Carried::Content => m.content_of(word),
    };
    let state = Binder {
        twin_of: Some(key),
        ..m.fx.erased("s", state_ty)
    };
    // What the loop gives: the value read, and the content it leaves.
    let result = |m: &mut Mem| {
        let word = m.word();
        let x = m.fx.many("x", word);
        let word = m.word();
        let content = m.content_of(word);
        let c = m.fx.erased("c", content);
        m.fx.b.tuple_ty(&[x, c])
    };
    // The body, under `[p, _w, twin, s, self]`.
    let pointer = m.fx.b.cell(4);
    let pointee = m.fx.b.val_place(pointer);
    let read = m.fx.b.read(pointee);
    let read = m.fx.here(read);
    let pointer = m.fx.b.cell(4);
    let left = m.fx.b.val(pointer);
    let ty = result(&mut m);
    let leaves = m.fx.b.tuple(ty, &[read, left]);
    let ty = result(&mut m);
    let looped = m.fx.loop_fix(
        "loop",
        &[state],
        ty,
        leaves,
        lus_core::term::Unfold::Transparent,
    );
    let number = m.fx.u64_lit(start);
    let given = match carried {
        Carried::Value => number,
        Carried::Content => {
            let word = m.word();
            init_of(&mut m, word, number)
        }
    };
    let run = m.fx.b.app(looped, &[given]);
    let run = m.fx.here(run);
    // Under `[p, _w, twin, r, twin]`.
    let back = m.fx.var(4);
    // Under `[p, _w, twin, r]`: the loop hands out the content it leaves.
    let key = deref_key(&mut m, 3);
    let word = m.word();
    let content = m.content_of(word);
    let r = m.fx.var(0);
    let handed = m.fx.b.proj(r, 1, "c");
    let body = m.fx.b.twin_let(key, content, handed, back);
    let ty = result(&mut m);
    let body = m.fx.binding("r", Written::None, ty, run, body);
    // Under `[p, _w]`.
    let key = deref_key(&mut m, 1);
    let word = m.word();
    let content = m.content_of(word);
    let (word, five) = (m.word(), m.fx.u64_lit(5));
    let full = init_of(&mut m, word, five);
    let body = m.fx.b.twin_let(key, content, full, body);
    // Under `[p]`.
    let pointer = m.fx.b.cell(0);
    let pointee = m.fx.b.val_place(pointer);
    let five = m.fx.u64_lit(5);
    let write = m.fx.b.write(pointee, five);
    let unit = m.unit();
    let body = m.fx.binding("_w", Written::None, unit, write, body);
    let word = m.word();
    let result = m.fx.ptr_of(word);
    let f = m.func("f", &[p], result, body, false);
    m.case(f)
}

#[test]
fn a_loop_that_carries_a_full_cell_by_its_value_reads_it() {
    carried_by(Carried::Value, 5).accepted();
}

#[test]
fn a_loop_that_carries_a_full_cell_by_another_value_than_it_holds_is_refused() {
    carried_by(Carried::Value, 6).refused(Why::Twin);
}

#[test]
fn a_loop_that_carries_a_content_no_fact_decides_full_cannot_read_it() {
    carried_by(Carried::Content, 5).refused(Why::Content);
}
