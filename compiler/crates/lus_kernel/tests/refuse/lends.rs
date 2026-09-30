//! The rule of lends (`lang.md` 4.6): what is alive where a cell is written,
//! read, moved, freed or lent, the arguments of one call, the block a lend of
//! a local may not leave, and the loop that is one statement.
//!
//! Each case is built twice, once with the rule broken and once kept. The
//! programs are blocks of bindings, so a small builder keeps the names of the
//! variables and turns each one into its de Bruijn index.

use lus_core::ids::{Class, GlobalId, Origin, TermId, TypeConId};
use lus_core::signature::GlobalKind;
use lus_core::term::{Binder, LendKind, SortClass, Unfold, Written};
use lus_kernel::Why;

use crate::fixture::{Case, Fx, HERE};

/// The fixture with the declarations of the prelude and `memory.lus` that the
/// memory terms are read against.
pub struct Lw {
    pub fx: Fx,
    unit_ty: TypeConId,
    not: GlobalId,
    place: GlobalId,
    nat_of: GlobalId,
}

impl Lw {
    pub fn new() -> Lw {
        let mut fx = Fx::new();
        let zero = fx.b.sort_of(SortClass::Zero);
        let place = fx.declare("Place", zero, None, GlobalKind::Extern, false);
        let many = fx.b.sort_of(SortClass::Many);
        let str_ty = fx.declare("Str", many, None, GlobalKind::Extern, false);
        let sort = fx.sort();
        let p = fx.erased("P", sort);
        let zero = fx.b.sort_of(SortClass::Zero);
        let not_ty = fx.b.pi(&[p], zero);
        let not = fx.declare("Not", not_ty, None, GlobalKind::Extern, false);

        // List = 0 type (T: Type) { Nil; Cons(head: T, tail: List(T)); };
        let sort = fx.sort();
        let t = fx.erased("T", sort);
        let list = fx.b.declare_type_of("List", &[t], &[], Some(Class::Zero));
        let nil = fx.b.declare_ctor(list, "Nil", &[], &[]);
        let head_ty = fx.var(0);
        let head = fx.many("head", head_ty);
        let list_head = fx.b.type_con(list);
        let elem = fx.var(1);
        let tail_ty = fx.b.app(list_head, &[elem]);
        let tail = fx.many("tail", tail_ty);
        let cons = fx.b.declare_ctor(list, "Cons", &[head, tail], &[]);

        // nat: function (x: u64) -> Nat, which reads the `u64` index of a
        // place that runs as the `Nat` its bound is asked of (`lang.md` 2.10).
        let word = fx.u64_ty();
        let x = fx.many("x", word);
        let nat = fx.nat_ty();
        let nat_ty = fx.b.pi(&[x], nat);
        let nat_of = fx.declare("nat", nat_ty, None, GlobalKind::Extern, false);

        let builtins = fx.b.signature.builtins_mut();
        builtins.place = Some(place);
        builtins.nat_of_u64 = Some(nat_of);
        builtins.str_type = Some(str_ty);
        builtins.not = Some(not);
        builtins.list = Some(list);
        builtins.nil = Some(nil);
        builtins.cons = Some(cons);
        let (Some(init), Some(unit_ty)) = (builtins.init, builtins.unit) else {
            panic!("the fixture has Content and Unit");
        };
        let content = match fx.b.signature.ctor(init) {
            Some(decl) => decl.type_con,
            None => panic!("the fixture has .Init"),
        };
        fx.b.signature.builtins_mut().content = Some(content);
        Lw {
            fx,
            unit_ty,
            not,
            place,
            nat_of,
        }
    }

    pub fn word(&mut self) -> TermId {
        self.fx.u64_ty()
    }

    pub fn nat(&mut self) -> TermId {
        self.fx.nat_ty()
    }

    pub fn unit(&mut self) -> TermId {
        self.fx.b.type_con(self.unit_ty)
    }

    pub fn unit_value(&mut self) -> TermId {
        self.fx.ctor(self.fx.unit)
    }

    pub fn place_ty(&mut self) -> TermId {
        self.fx.b.global(self.place)
    }

    /// `Not(fact)`.
    pub fn not_of(&mut self, fact: TermId) -> TermId {
        self.fx.call(self.not, &[fact])
    }

    /// The name `name = function (params) -> result { body }`, which runs.
    pub fn func(
        &mut self,
        name: &str,
        params: &[Binder],
        result: TermId,
        body: TermId,
    ) -> GlobalId {
        let ty = self.fx.b.pi(params, result);
        let value = self.fx.b.lam(params, body);
        self.fx.define(name, ty, value, false)
    }

    /// An `extern` that runs, of this type.
    pub fn extern_fn(&mut self, name: &str, params: &[Binder], result: TermId) -> GlobalId {
        let ty = self.fx.b.pi(params, result);
        self.fx.declare(name, ty, None, GlobalKind::Extern, false)
    }

    pub fn case(self, global: GlobalId) -> Case {
        let info = self.fx.info();
        self.fx.case(info, global)
    }

    // ---- the statements of a block ------------------------------------------

    /// `name: Ref(held, place) = ref place`.
    pub fn ref_of(&mut self, blk: &mut Blk, name: &'static str, held: TermId, place: Cell) {
        self.lend_of(blk, name, held, place, LendKind::Ref);
    }

    /// `name: Mut(held, place) = mut place`.
    pub fn mut_of(&mut self, blk: &mut Blk, name: &'static str, held: TermId, place: Cell) {
        self.lend_of(blk, name, held, place, LendKind::Mut);
    }

    pub fn lend_of(
        &mut self,
        blk: &mut Blk,
        name: &'static str,
        held: TermId,
        place: Cell,
        kind: LendKind,
    ) {
        let named = place.make(self, blk);
        let ty = match kind {
            LendKind::Ref => self.fx.b.ref_ty(held, named),
            LendKind::Mut => self.fx.b.mut_ty(held, named),
        };
        let named = place.make(self, blk);
        let value = self.fx.b.lend(kind, named);
        let value = self.fx.here_if(value, blk.mark);
        blk.bind(name, Written::None, ty, value);
    }

    /// `name: ty = read place`.
    pub fn read_into(&mut self, blk: &mut Blk, name: &'static str, ty: TermId, place: Cell) {
        let named = place.make(self, blk);
        let value = self.fx.b.read(named);
        let value = self.fx.here_if(value, blk.mark);
        blk.bind(name, Written::None, ty, value);
    }

    /// `name: ty = <value>`, the value made by the caller under the names so
    /// far.
    pub fn bind_value(&mut self, blk: &mut Blk, name: &'static str, ty: TermId, value: TermId) {
        blk.bind(name, Written::None, ty, value);
    }

    /// `_: Unit = write place = value`.
    pub fn write_to(&mut self, blk: &mut Blk, place: Cell, value: TermId) {
        let named = place.make(self, blk);
        let write = self.fx.b.write(named, value);
        let write = self.fx.here_if(write, blk.mark);
        let unit = self.unit();
        blk.bind("_", Written::None, unit, write);
    }
}

/// `here` for a term that stands at the place a refusal is expected at.
pub trait HereIf {
    fn here_if(&mut self, term: TermId, mark: bool) -> TermId;
}

impl HereIf for Fx {
    fn here_if(&mut self, term: TermId, mark: bool) -> TermId {
        if mark { self.here(term) } else { term }
    }
}

/// A cell, named by the variable that heads it: the cell of the variable, the
/// cell it points to, one of its fields, or one of its elements.
#[derive(Clone, Copy)]
pub enum Cell {
    Var(&'static str),
    Deref(&'static str),
    Field(&'static str, u32),
    Index(&'static str, &'static str),
    ElementOfDeref(&'static str, u64),
}

impl Cell {
    pub fn make(self, lw: &mut Lw, blk: &Blk) -> lus_core::ids::PlaceId {
        match self {
            Cell::Var(name) => lw.fx.b.cell(blk.ix(name)),
            Cell::Deref(name) => {
                let base = lw.fx.b.cell(blk.ix(name));
                lw.fx.b.val_place(base)
            }
            Cell::Field(name, field) => {
                let base = lw.fx.b.cell(blk.ix(name));
                lw.fx.b.proj_place(base, field, "f")
            }
            Cell::Index(name, at) => {
                let base = lw.fx.b.cell(blk.ix(name));
                let base = lw.fx.b.val_place(base);
                let at = lw.fx.var(blk.ix(at));
                lw.fx.b.index_place(base, at)
            }
            Cell::ElementOfDeref(name, at) => {
                let base = lw.fx.b.cell(blk.ix(name));
                let base = lw.fx.b.val_place(base);
                let at = lw.fx.u64_lit(at);
                lw.fx.b.index_place(base, at)
            }
        }
    }
}

/// The bindings of a block, and the names in scope for each one. A term made
/// for a binding stands under the names before it.
pub struct Blk {
    names: Vec<&'static str>,
    lets: Vec<(&'static str, Written, TermId, TermId)>,
    /// Whether the terms made now stand at the place a refusal is expected.
    mark: bool,
}

impl Blk {
    pub fn new(names: &[&'static str]) -> Blk {
        Blk {
            names: names.to_vec(),
            lets: Vec::new(),
            mark: false,
        }
    }

    /// The de Bruijn index of the last variable of that name.
    pub fn ix(&self, name: &str) -> u32 {
        let Some(at) = self.names.iter().rposition(|known| *known == name) else {
            panic!("no variable {name}");
        };
        u32::try_from(self.names.len() - 1 - at).unwrap_or(0)
    }

    pub fn var(&self, lw: &mut Lw, name: &str) -> TermId {
        lw.fx.var(self.ix(name))
    }

    pub fn bind(&mut self, name: &'static str, written: Written, ty: TermId, value: TermId) {
        self.lets.push((name, written, ty, value));
        self.names.push(name);
    }

    /// Marks the terms made until `off` as standing at the expected place.
    pub fn at_fault(&mut self, on: bool) {
        self.mark = on;
    }

    /// The block with `tail` as its last term, under all the names.
    pub fn finish(self, lw: &mut Lw, tail: TermId) -> TermId {
        let mut body = tail;
        for (name, written, ty, value) in self.lets.into_iter().rev() {
            body = lw.fx.binding(name, written, ty, value, body);
        }
        body
    }
}

// ---- a write under a live reader --------------------------------------------------

/// `f = function (x: u64) -> u64 { r = ref x; ...; v = read r.deref; v }`,
/// with the write of `x` before the last mention of `r`, or after it.
fn write_under_reader(broken: bool) -> Case {
    let mut m = Lw::new();
    let word = m.word();
    let x = m.fx.many("x", word);
    let mut blk = Blk::new(&["x"]);
    let held = m.word();
    m.ref_of(&mut blk, "r", held, Cell::Var("x"));
    let word = m.word();
    let five = m.fx.u64_lit(5);
    if broken {
        blk.at_fault(true);
        m.write_to(&mut blk, Cell::Var("x"), five);
        blk.at_fault(false);
        m.read_into(&mut blk, "v", word, Cell::Deref("r"));
    } else {
        m.read_into(&mut blk, "v", word, Cell::Deref("r"));
        blk.at_fault(true);
        m.write_to(&mut blk, Cell::Var("x"), five);
    }
    let tail = blk.var(&mut m, "v");
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[x], result, body);
    m.case(f)
}

#[test]
fn a_write_while_a_reader_of_the_cell_is_used_later_is_refused() {
    write_under_reader(true).refused(Why::LendWrite);
}

#[test]
fn a_write_after_the_last_mention_of_the_reader_passes() {
    write_under_reader(false).accepted();
}

// ---- a read under a live writer ---------------------------------------------------

/// `f = function (x: u64) -> u64 { w = mut x; ...; write w.deref = 1; v }`,
/// with the read of `x` while `w` is used later, or before `w` is made.
fn read_under_writer(broken: bool) -> Case {
    let mut m = Lw::new();
    let word = m.word();
    let x = m.fx.many("x", word);
    let mut blk = Blk::new(&["x"]);
    let word = m.word();
    let one = m.fx.u64_lit(1);
    if broken {
        let held = m.word();
        m.mut_of(&mut blk, "w", held, Cell::Var("x"));
        blk.at_fault(true);
        m.read_into(&mut blk, "v", word, Cell::Var("x"));
        blk.at_fault(false);
        m.write_to(&mut blk, Cell::Deref("w"), one);
    } else {
        m.read_into(&mut blk, "v", word, Cell::Var("x"));
        let held = m.word();
        m.mut_of(&mut blk, "w", held, Cell::Var("x"));
        m.write_to(&mut blk, Cell::Deref("w"), one);
    }
    let tail = blk.var(&mut m, "v");
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[x], result, body);
    m.case(f)
}

#[test]
fn a_read_while_a_writer_of_the_cell_is_used_later_is_refused() {
    read_under_writer(true).refused(Why::LendRead);
}

#[test]
fn a_read_before_the_writer_is_made_passes() {
    read_under_writer(false).accepted();
}

// ---- a move under a live reader ---------------------------------------------------

/// `f = function (x: 1 u64) -> u64 { r = ref x; ...; b = read r.deref; a }`,
/// with `a = x`, which moves `x`, before the last mention of `r`, or after it.
fn move_under_reader(broken: bool) -> Case {
    let mut m = Lw::new();
    // take = extern function (v: 1 u64) -> u64
    let word = m.word();
    let v = m.fx.one("v", word);
    let result = m.word();
    let take = m.extern_fn("take", &[v], result);
    let word = m.word();
    let x = m.fx.one("x", word);
    let mut blk = Blk::new(&["x"]);
    let held = m.word();
    m.ref_of(&mut blk, "r", held, Cell::Var("x"));
    let (word, other) = (m.word(), m.word());
    let moved = |m: &mut Lw, blk: &Blk| {
        let moved = blk.var(m, "x");
        let moved = m.fx.here(moved);
        m.fx.call(take, &[moved])
    };
    if broken {
        let call = moved(&mut m, &blk);
        m.bind_value(&mut blk, "a", word, call);
        m.read_into(&mut blk, "b", other, Cell::Deref("r"));
    } else {
        m.read_into(&mut blk, "b", other, Cell::Deref("r"));
        let call = moved(&mut m, &blk);
        m.bind_value(&mut blk, "a", word, call);
    }
    let tail = blk.var(&mut m, "a");
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[x], result, body);
    m.case(f)
}

#[test]
fn a_move_while_a_reader_of_the_cell_is_used_later_is_refused() {
    move_under_reader(true).refused(Why::LendMove);
}

#[test]
fn a_move_after_the_last_mention_of_the_reader_passes() {
    move_under_reader(false).accepted();
}

// ---- a free under a live reader ---------------------------------------------------

/// `f = function (p: Ptr(u64)) -> Ptr(u64) { r = ref p.deref; ...; v = read
/// r.deref; q }`, with `q = p`, which hands the allocation over, before the
/// last mention of `r`, or after it.
fn free_under_reader(broken: bool) -> Case {
    let mut m = Lw::new();
    let word = m.word();
    let held = m.fx.ptr_of(word);
    let p = m.fx.many("p", held);
    let mut blk = Blk::new(&["p"]);
    let held = m.word();
    m.ref_of(&mut blk, "r", held, Cell::Deref("p"));
    let (word, ptr) = (m.word(), m.word());
    let ptr = m.fx.ptr_of(ptr);
    if broken {
        let moved = blk.var(&mut m, "p");
        let moved = m.fx.here(moved);
        m.bind_value(&mut blk, "q", ptr, moved);
        m.read_into(&mut blk, "v", word, Cell::Deref("r"));
    } else {
        m.read_into(&mut blk, "v", word, Cell::Deref("r"));
        let moved = blk.var(&mut m, "p");
        let moved = m.fx.here(moved);
        m.bind_value(&mut blk, "q", ptr, moved);
    }
    let tail = blk.var(&mut m, "q");
    let body = blk.finish(&mut m, tail);
    let word = m.word();
    let result = m.fx.ptr_of(word);
    let f = m.func("f", &[p], result, body);
    m.case(f)
}

#[test]
fn giving_away_an_allocation_while_a_reader_of_it_is_used_later_is_refused() {
    free_under_reader(true).refused(Why::LendFree);
}

#[test]
fn giving_away_an_allocation_after_the_last_mention_of_its_reader_passes() {
    free_under_reader(false).accepted();
}

// ---- the arguments of one call ------------------------------------------------------

/// `g = extern function (c: 0 Place, d: 0 Place, a: Ref(u64, c), b: Mut(u64,
/// d)) -> Unit` and `f = function (x: u64, y: u64) -> Unit { g(x, <x or y>,
/// ref x, mut <x or y>) }`: the two arguments lend one cell when the writer is
/// of `x`, and two cells when it is of `y`.
fn alias_in_a_call(broken: bool) -> Case {
    let mut m = Lw::new();
    let place = m.place_ty();
    let c = m.fx.erased("c", place);
    let place = m.place_ty();
    let d = m.fx.erased("d", place);
    let (word, at_c) = (m.word(), m.fx.b.abstract_place(1));
    let reader = m.fx.b.ref_ty(word, at_c);
    let a = m.fx.many("a", reader);
    let (word, at_d) = (m.word(), m.fx.b.abstract_place(1));
    let writer = m.fx.b.mut_ty(word, at_d);
    let b = m.fx.many("b", writer);
    let unit = m.unit();
    let g = m.extern_fn("g", &[c, d, a, b], unit);

    let word = m.word();
    let x = m.fx.many("x", word);
    let word = m.word();
    let y = m.fx.many("y", word);
    let blk = Blk::new(&["x", "y"]);
    let other = if broken { "x" } else { "y" };
    let x_cell = Cell::Var("x").make(&mut m, &blk);
    let first = m.fx.b.place_term(x_cell);
    let second_cell = Cell::Var(other).make(&mut m, &blk);
    let second = m.fx.b.place_term(second_cell);
    let x_cell = Cell::Var("x").make(&mut m, &blk);
    let read = m.fx.b.lend(LendKind::Ref, x_cell);
    let read = m.fx.here(read);
    let other_cell = Cell::Var(other).make(&mut m, &blk);
    let write = m.fx.b.lend(LendKind::Mut, other_cell);
    let body = m.fx.call(g, &[first, second, read, write]);
    let result = m.unit();
    let f = m.func("f", &[x, y], result, body);
    m.case(f)
}

#[test]
fn a_call_that_lends_one_cell_to_a_reader_and_a_writer_is_refused() {
    alias_in_a_call(true).refused(Why::LendAlias);
}

#[test]
fn a_call_that_lends_two_cells_passes() {
    alias_in_a_call(false).accepted();
}

// ---- a lend of a local that leaves ---------------------------------------------------

/// `f = function (x: u64, c: 0 Place, r: Ref(u64, c)) -> (p: 0 Place, s:
/// Ref(u64, p)) { y = read x; (<cell>, ref <cell>) }`: a lend of the local
/// `y`, or of the parameter `x` that the frame holds, dies at the return; the
/// cell `r` lends is the caller's to keep.
fn lend_of_a_local(cell: Cell) -> Case {
    let mut m = Lw::new();
    let word = m.word();
    let x = m.fx.many("x", word);
    let place = m.place_ty();
    let c = m.fx.erased("c", place);
    let (word, named) = (m.word(), m.fx.b.abstract_place(0));
    let reader = m.fx.b.ref_ty(word, named);
    let r = m.fx.many("r", reader);
    let mut blk = Blk::new(&["x", "c", "r"]);
    let word = m.word();
    m.read_into(&mut blk, "y", word, Cell::Var("x"));
    let named = cell.make(&mut m, &blk);
    let at = m.fx.b.place_term(named);
    let named = cell.make(&mut m, &blk);
    let lent = m.fx.b.lend(LendKind::Ref, named);
    let lent = m.fx.here(lent);
    let ty = tuple_of_a_lend(&mut m);
    let tuple = m.fx.b.tuple(ty, &[at, lent]);
    let tuple = m.fx.here(tuple);
    let body = blk.finish(&mut m, tuple);
    let result = tuple_of_a_lend(&mut m);
    let f = m.func("f", &[x, c, r], result, body);
    m.case(f)
}

/// `(p: 0 Place, r: Ref(u64, p))`.
fn tuple_of_a_lend(m: &mut Lw) -> TermId {
    let place = m.place_ty();
    let p = m.fx.erased("p", place);
    let (word, named) = (m.word(), m.fx.b.abstract_place(0));
    let reader = m.fx.b.ref_ty(word, named);
    let r = m.fx.many("r", reader);
    m.fx.b.tuple_ty(&[p, r])
}

#[test]
fn a_lend_of_a_local_in_the_value_that_leaves_is_refused() {
    lend_of_a_local(Cell::Var("y")).refused(Why::LendScope);
}

#[test]
fn a_lend_of_a_parameter_held_by_value_in_the_value_that_leaves_is_refused() {
    lend_of_a_local(Cell::Var("x")).refused(Why::LendScope);
}

#[test]
fn a_lend_of_the_cell_a_parameter_lends_in_the_value_that_leaves_passes() {
    lend_of_a_local(Cell::Deref("r")).accepted();
}

/// `f = function (x: u64) -> Ref(u64, x) { ref x }`, or `f = function (c: 0
/// Place, r: Ref(u64, c)) -> Ref(u64, c) { ref r.deref }`: the frame holds
/// `x` and dies at the return, and the cell of `c` is the caller's.
fn lend_of_a_parameter(by_value: bool) -> Case {
    let mut m = Lw::new();
    let word = m.word();
    let f = if by_value {
        let x = m.fx.many("x", word);
        let promised = m.fx.b.cell(0);
        let result = m.fx.b.ref_ty(word, promised);
        let lent = m.fx.b.cell(0);
        let body = m.fx.b.lend(LendKind::Ref, lent);
        let body = m.fx.here(body);
        m.func("f", &[x], result, body)
    } else {
        let place = m.place_ty();
        let c = m.fx.erased("c", place);
        let named = m.fx.b.abstract_place(0);
        let reader = m.fx.b.ref_ty(word, named);
        let r = m.fx.many("r", reader);
        let word = m.word();
        let promised = m.fx.b.abstract_place(1);
        let result = m.fx.b.ref_ty(word, promised);
        let lent = m.fx.b.cell(0);
        let behind = m.fx.b.val_place(lent);
        let body = m.fx.b.lend(LendKind::Ref, behind);
        m.func("f", &[c, r], result, body)
    };
    m.case(f)
}

#[test]
fn a_function_that_returns_a_lend_of_its_parameter_held_by_value_is_refused() {
    lend_of_a_parameter(true).refused(Why::LendScope);
}

#[test]
fn a_function_that_returns_a_lend_of_the_cell_its_parameter_lends_passes() {
    lend_of_a_parameter(false).accepted();
}

// ---- a loop is one statement --------------------------------------------------------------

/// `f = function (x: u64) -> Unit { r = ref x; _ = loop { v = read r.deref;
/// <write x> unit }; <write x> unit }`, with the write of `x` inside the loop,
/// after the last mention of `r` in the body, or after the loop.
fn loop_is_one_statement(broken: bool) -> Case {
    let mut m = Lw::new();
    let word = m.word();
    let x = m.fx.many("x", word);
    let mut blk = Blk::new(&["x"]);
    let held = m.word();
    m.ref_of(&mut blk, "r", held, Cell::Var("x"));

    // The body stands under `x`, `r` and the name of the loop.
    let mut inner = Blk::new(&["x", "r", "loop"]);
    let word = m.word();
    m.read_into(&mut inner, "v", word, Cell::Deref("r"));
    let one = m.fx.u64_lit(1);
    if broken {
        inner.at_fault(true);
        m.write_to(&mut inner, Cell::Var("x"), one);
        inner.at_fault(false);
    }
    let unit = m.unit_value();
    let body = inner.finish(&mut m, unit);
    let result = m.unit();
    let looped =
        m.fx.loop_fix("loop", &[], result, body, Unfold::Transparent);
    let unit = m.unit();
    blk.bind("done", Written::None, unit, looped);
    if !broken {
        let one = m.fx.u64_lit(1);
        blk.at_fault(true);
        m.write_to(&mut blk, Cell::Var("x"), one);
    }
    let tail = m.unit_value();
    let body = blk.finish(&mut m, tail);
    let result = m.unit();
    let f = m.func("f", &[x], result, body);
    m.case(f)
}

#[test]
fn a_write_in_a_loop_whose_body_mentions_a_reader_made_outside_it_is_refused() {
    loop_is_one_statement(true).refused(Why::LendWrite);
}

#[test]
fn a_write_after_the_loop_that_used_the_reader_passes() {
    loop_is_one_statement(false).accepted();
}

// ---- overlap by prefix ----------------------------------------------------------------------

/// `f = function (t: (a: u64, b: u64)) -> u64 { r = ref t.a; write <t or t.b>
/// = ...; v = read r.deref; v }`: the whole overlaps its field, and another
/// field is another cell.
fn prefix_of_a_field(broken: bool) -> Case {
    let mut m = Lw::new();
    let tuple = |m: &mut Lw| {
        let (word, other) = (m.word(), m.word());
        let a = m.fx.many("a", word);
        let b = m.fx.many("b", other);
        m.fx.b.tuple_ty(&[a, b])
    };
    let ty = tuple(&mut m);
    let t = m.fx.many("t", ty);
    let mut blk = Blk::new(&["t"]);
    let held = m.word();
    m.ref_of(&mut blk, "r", held, Cell::Field("t", 0));
    if broken {
        let (one, two) = (m.fx.u64_lit(1), m.fx.u64_lit(2));
        let ty = tuple(&mut m);
        let whole = m.fx.b.tuple(ty, &[one, two]);
        blk.at_fault(true);
        m.write_to(&mut blk, Cell::Var("t"), whole);
        blk.at_fault(false);
    } else {
        let one = m.fx.u64_lit(1);
        blk.at_fault(true);
        m.write_to(&mut blk, Cell::Field("t", 1), one);
        blk.at_fault(false);
    }
    let word = m.word();
    m.read_into(&mut blk, "v", word, Cell::Deref("r"));
    let tail = blk.var(&mut m, "v");
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[t], result, body);
    m.case(f)
}

#[test]
fn a_write_of_a_whole_record_while_one_of_its_fields_is_lent_is_refused() {
    prefix_of_a_field(true).refused(Why::LendWrite);
}

#[test]
fn a_write_of_another_field_than_the_lent_one_passes() {
    prefix_of_a_field(false).accepted();
}

/// `f = function (p: Ptr(Array(u64, 4))) -> Ptr(Array(u64, 4)) { r = ref
/// p.deref; write p[<0 or nothing>] = 5; v = read r.deref[0]; p }`: a write
/// to an element is a write to the array it lies in, and a lend of an element
/// is not a lend of the pointer.
fn element_of_a_lent_array(broken: bool) -> Case {
    let mut m = Lw::new();
    let array = |m: &mut Lw| {
        let (word, len) = (m.word(), m.fx.lit(4));
        m.fx.b.array(word, len)
    };
    let array_ty = array(&mut m);
    let held = m.fx.ptr_of(array_ty);
    let p = m.fx.many("p", held);
    let mut blk = Blk::new(&["p"]);
    let held = array(&mut m);
    m.ref_of(&mut blk, "r", held, Cell::Deref("p"));
    let five = m.fx.u64_lit(5);
    let read_ty = m.word();
    if broken {
        blk.at_fault(true);
        m.write_to(&mut blk, Cell::ElementOfDeref("p", 0), five);
        blk.at_fault(false);
        m.read_into(&mut blk, "v", read_ty, Cell::ElementOfDeref("r", 1));
    } else {
        m.read_into(&mut blk, "v", read_ty, Cell::ElementOfDeref("r", 1));
        m.write_to(&mut blk, Cell::ElementOfDeref("p", 0), five);
    }
    let tail = blk.var(&mut m, "p");
    let body = blk.finish(&mut m, tail);
    let array_ty = array(&mut m);
    let result = m.fx.ptr_of(array_ty);
    let f = m.func("f", &[p], result, body);
    m.case(f)
}

#[test]
fn a_write_to_an_element_while_the_array_is_lent_and_used_later_is_refused() {
    element_of_a_lent_array(true).refused(Why::LendWrite);
}

#[test]
fn a_write_to_an_element_after_the_last_mention_of_the_reader_passes() {
    element_of_a_lent_array(false).accepted();
}

/// `f = function (buf: Ptr(Array(u64, 4)), i: 0 u64, j: 0 u64[, ne: 0
/// Not(Eq(Nat, nat(i), nat(j)))]) -> Ptr(Array(u64, 4)) { r = ref buf[i];
/// write buf[j] = 1; v = read r.deref; buf }`. The index of a place that runs
/// is a `u64`, and its bound and apartness are asked of `nat(i)` (`lang.md`
/// 2.10).
fn apart_indices(with_proof: bool) -> Case {
    let mut m = Lw::new();
    let nat_of = m.nat_of;
    let (word, len) = (m.word(), m.fx.lit(4));
    let array = m.fx.b.array(word, len);
    let held = m.fx.ptr_of(array);
    let buf = m.fx.many("buf", held);
    let word = m.word();
    let i = m.fx.erased("i", word);
    let word = m.word();
    let j = m.fx.erased("j", word);
    // Both indices are in bounds (`lang.md` 2.10).
    let (at_i, four) = (m.fx.var(1), m.fx.lit(4));
    let at_i = m.fx.call(nat_of, &[at_i]);
    let i_in = m.fx.lt_of(at_i, four);
    let ib = m.fx.erased("ib", i_in);
    let (at_j, four) = (m.fx.var(1), m.fx.lit(4));
    let at_j = m.fx.call(nat_of, &[at_j]);
    let j_in = m.fx.lt_of(at_j, four);
    let jb = m.fx.erased("jb", j_in);
    let mut params = vec![buf, i, j, ib, jb];
    let mut names = vec!["buf", "i", "j", "ib", "jb"];
    if with_proof {
        let nat = m.nat();
        let (at_i, at_j) = (m.fx.var(3), m.fx.var(2));
        let at_i = m.fx.call(nat_of, &[at_i]);
        let at_j = m.fx.call(nat_of, &[at_j]);
        let same = m.fx.eq_of(nat, at_i, at_j);
        let apart = m.not_of(same);
        params.push(m.fx.erased("ne", apart));
        names.push("ne");
    }
    let mut blk = Blk::new(&names);
    let held = m.word();
    m.ref_of(&mut blk, "r", held, Cell::Index("buf", "i"));
    let one = m.fx.u64_lit(1);
    blk.at_fault(true);
    m.write_to(&mut blk, Cell::Index("buf", "j"), one);
    blk.at_fault(false);
    let word = m.word();
    m.read_into(&mut blk, "v", word, Cell::Deref("r"));
    let tail = blk.var(&mut m, "buf");
    let body = blk.finish(&mut m, tail);
    let (word, len) = (m.word(), m.fx.lit(4));
    let array = m.fx.b.array(word, len);
    let result = m.fx.ptr_of(array);
    let f = m.func("f", &params, result, body);
    m.case(f)
}

#[test]
fn a_write_to_an_element_that_may_be_the_one_lent_is_refused() {
    apart_indices(false).refused(Why::LendWrite);
}

#[test]
fn a_write_to_an_element_decided_apart_from_the_one_lent_passes() {
    apart_indices(true).accepted();
}

// ---- a type cites what the types of its variables cite ---------------------------------------

/// `f = function (x: u64) -> u64 { r = ref x; s = ref r; ...; t = s; ...; v
/// = read x }`, with the write of `x` while `s` is used later, or after `t`.
/// `s` names the cell of `r`, and cites the cell `r` cites.
fn reader_of_a_reader(broken: bool) -> Case {
    let mut m = Lw::new();
    let word = m.word();
    let x = m.fx.many("x", word);
    let mut blk = Blk::new(&["x"]);
    let held = m.word();
    m.ref_of(&mut blk, "r", held, Cell::Var("x"));
    let (word, at_x) = (m.word(), blk.ix("x"));
    let at_x = m.fx.b.cell(at_x);
    let inner = m.fx.b.ref_ty(word, at_x);
    m.ref_of(&mut blk, "s", inner, Cell::Var("r"));
    let one = m.fx.u64_lit(1);
    if broken {
        blk.at_fault(true);
        m.write_to(&mut blk, Cell::Var("x"), one);
        blk.at_fault(false);
        copy_of_s(&mut m, &mut blk);
    } else {
        copy_of_s(&mut m, &mut blk);
        blk.at_fault(true);
        m.write_to(&mut blk, Cell::Var("x"), one);
        blk.at_fault(false);
    }
    let tail = m.fx.u64_lit(0);
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[x], result, body);
    m.case(f)
}

/// `t: Ref(Ref(u64, x), r) = s`.
fn copy_of_s(m: &mut Lw, blk: &mut Blk) {
    let word = m.word();
    let at_x = m.fx.b.cell(blk.ix("x"));
    let inner = m.fx.b.ref_ty(word, at_x);
    let at_r = m.fx.b.cell(blk.ix("r"));
    let copied = m.fx.b.ref_ty(inner, at_r);
    let value = blk.var(m, "s");
    m.bind_value(blk, "t", copied, value);
}

#[test]
fn a_write_while_a_reader_of_a_reader_of_the_cell_is_used_later_is_refused() {
    reader_of_a_reader(true).refused(Why::LendWrite);
}

#[test]
fn a_write_after_the_last_mention_of_the_reader_of_a_reader_passes() {
    reader_of_a_reader(false).accepted();
}

// ---- the rule is read path by path -----------------------------------------------------------

/// `f = function (x: u64, b: Bool) -> Unit { r = ref x; match b { yes => {
/// write x = 1; ...; unit }, no => { v = read r.deref; unit } } }`, with the
/// `yes` branch reading `r` after the write, or not mentioning it again: the
/// other branch's mention does not keep it alive there.
fn branch_mentions_reader(broken: bool) -> Case {
    let mut m = Lw::new();
    let word = m.word();
    let x = m.fx.many("x", word);
    let boolean = m.fx.b.type_con(m.fx.boolean);
    let b = m.fx.many("b", boolean);
    let mut blk = Blk::new(&["x", "b"]);
    let held = m.word();
    m.ref_of(&mut blk, "r", held, Cell::Var("x"));

    let mut yes = Blk::new(&["x", "b", "r", "same"]);
    let one = m.fx.u64_lit(1);
    yes.at_fault(true);
    m.write_to(&mut yes, Cell::Var("x"), one);
    yes.at_fault(false);
    if broken {
        let word = m.word();
        m.read_into(&mut yes, "v", word, Cell::Deref("r"));
    }
    let unit = m.unit_value();
    let yes = yes.finish(&mut m, unit);

    let mut no = Blk::new(&["x", "b", "r", "same"]);
    let word = m.word();
    m.read_into(&mut no, "v", word, Cell::Deref("r"));
    let unit = m.unit_value();
    let no = no.finish(&mut m, unit);

    let scrutinee = blk.var(&mut m, "b");
    let result = m.unit();
    let (yes_ctor, no_ctor, boolean) = (m.fx.yes, m.fx.no, m.fx.boolean);
    let matched = m.fx.b.match_on(
        scrutinee,
        boolean,
        result,
        &[(yes_ctor, yes), (no_ctor, no)],
    );
    // Each branch knows what it took the scrutinee apart into.
    let mut matched = matched;
    for (number, ctor) in [yes_ctor, no_ctor].into_iter().enumerate() {
        let (boolean_ty, at_b) = (m.fx.b.type_con(boolean), m.fx.var(1));
        let taken = m.fx.ctor(ctor);
        let own = m.fx.eq_of(boolean_ty, at_b, taken);
        let own = m.fx.erased("same", own);
        matched = m.fx.b.with_hypotheses(matched, number, &[own]);
    }
    let body = blk.finish(&mut m, matched);
    let result = m.unit();
    let f = m.func("f", &[x, b], result, body);
    m.case(f)
}

#[test]
fn a_branch_that_reads_the_reader_after_writing_the_cell_is_refused() {
    branch_mentions_reader(true).refused(Why::LendWrite);
}

#[test]
fn a_branch_that_does_not_mention_the_reader_again_may_write_the_cell() {
    branch_mentions_reader(false).accepted();
}

/// `f = function (p: Ptr(Array(u64, 4))) -> Ptr(Array(u64, 4)) { r = ref
/// p[0]; write p[<0 or 1>] = 5; v = read r.deref; p }`: two closed numbers
/// that differ are two cells, and the same number is one.
fn element_by_number(broken: bool) -> Case {
    let mut m = Lw::new();
    let (word, len) = (m.word(), m.fx.lit(4));
    let array = m.fx.b.array(word, len);
    let held = m.fx.ptr_of(array);
    let p = m.fx.many("p", held);
    let mut blk = Blk::new(&["p"]);
    let held = m.word();
    m.ref_of(&mut blk, "r", held, Cell::ElementOfDeref("p", 0));
    let five = m.fx.u64_lit(5);
    blk.at_fault(true);
    m.write_to(
        &mut blk,
        Cell::ElementOfDeref("p", if broken { 0 } else { 1 }),
        five,
    );
    blk.at_fault(false);
    let word = m.word();
    m.read_into(&mut blk, "v", word, Cell::Deref("r"));
    let tail = blk.var(&mut m, "p");
    let body = blk.finish(&mut m, tail);
    let (word, len) = (m.word(), m.fx.lit(4));
    let array = m.fx.b.array(word, len);
    let result = m.fx.ptr_of(array);
    let f = m.func("f", &[p], result, body);
    m.case(f)
}

#[test]
fn a_write_to_the_element_that_is_lent_is_refused() {
    element_by_number(true).refused(Why::LendWrite);
}

#[test]
fn a_write_to_another_element_by_number_passes() {
    element_by_number(false).accepted();
}

/// `f = unbounded function (x: u64) -> Unit { loop (p: 0 Place, r: Ref(u64,
/// p)) { y = read x; loop(<y or x>, ref <y or x>) } (x, ref x) }`: the state
/// of the next turn is a lend of a local of this one, or of a cell that
/// outlives the loop.
fn lend_in_the_next_turn(broken: bool) -> Case {
    let mut m = Lw::new();
    let word = m.word();
    let x = m.fx.many("x", word);
    let state = |m: &mut Lw| {
        let place = m.place_ty();
        let p = m.fx.erased("p", place);
        let (word, named) = (m.word(), m.fx.b.abstract_place(0));
        let reader = m.fx.b.ref_ty(word, named);
        let r = m.fx.many("r", reader);
        [p, r]
    };
    // The body stands under `x`, the state and the name of the loop.
    let mut inner = Blk::new(&["x", "p", "r", "loop"]);
    let word = m.word();
    m.read_into(&mut inner, "y", word, Cell::Var("x"));
    let named = if broken { "y" } else { "x" };
    let cell = Cell::Var(named).make(&mut m, &inner);
    let at = m.fx.b.place_term(cell);
    let cell = Cell::Var(named).make(&mut m, &inner);
    let lent = m.fx.b.lend(LendKind::Ref, cell);
    let lent = m.fx.here(lent);
    let again = inner.var(&mut m, "loop");
    let call = m.fx.b.app(again, &[at, lent]);
    let body = inner.finish(&mut m, call);
    let (params, result) = (state(&mut m), m.unit());
    let looped = m.fx.loop_fix("loop", &params, result, body, Unfold::Opaque);
    let blk = Blk::new(&["x"]);
    let cell = Cell::Var("x").make(&mut m, &blk);
    let at = m.fx.b.place_term(cell);
    let cell = Cell::Var("x").make(&mut m, &blk);
    let lent = m.fx.b.lend(LendKind::Ref, cell);
    let body = m.fx.b.app(looped, &[at, lent]);
    let result = m.unit();
    let f = m.func("f", &[x], result, body);
    let mut case = m.case(f);
    if let Some(entry) = case.info.may_not_end.get_mut(f.index() as usize) {
        *entry = true;
    }
    case
}

#[test]
fn a_lend_of_a_local_passed_to_the_next_turn_of_a_loop_is_refused() {
    lend_in_the_next_turn(true).refused(Why::LendScope);
}

#[test]
fn a_lend_of_a_cell_that_outlives_the_loop_may_be_passed_on() {
    lend_in_the_next_turn(false).accepted();
}

// ---- the pointers a value holds ------------------------------------------------------

/// `Box = type { Box(p: Ptr(u64)) }` and `consume = extern function (b: <Box
/// or Ptr(u64)>) -> Unit`: the record, and a function that may free what it
/// is given.
fn boxed(m: &mut Lw, whole: bool) -> (TypeConId, lus_core::ids::CtorId, GlobalId) {
    let boxed = m.fx.b.declare_type("Box", &[], &[]);
    let word = m.word();
    let ptr = m.fx.ptr_of(word);
    let field = m.fx.many("p", ptr);
    let ctor = m.fx.b.declare_ctor(boxed, "Box", &[field], &[]);
    let taken = if whole {
        m.fx.b.type_con(boxed)
    } else {
        let word = m.word();
        m.fx.ptr_of(word)
    };
    let arg = m.fx.many("b", taken);
    let unit = m.unit();
    let consume = m.extern_fn("consume", &[arg], unit);
    (boxed, ctor, consume)
}

/// `r: Ref(u64, s.p.deref) = ref s.p.deref`.
fn reader_of_the_box(m: &mut Lw, blk: &mut Blk) {
    let word = m.word();
    let base = m.fx.b.cell(blk.ix("s"));
    let field = m.fx.b.proj_place(base, 0, "p");
    let behind = m.fx.b.val_place(field);
    let ty = m.fx.b.ref_ty(word, behind);
    let base = m.fx.b.cell(blk.ix("s"));
    let field = m.fx.b.proj_place(base, 0, "p");
    let behind = m.fx.b.val_place(field);
    let lent = m.fx.b.lend(LendKind::Ref, behind);
    blk.bind("r", Written::None, ty, lent);
}

/// `_: Unit = consume(<name>)`, the argument at the expected place.
fn consume_of(m: &mut Lw, blk: &mut Blk, consume: GlobalId, name: &str) {
    let given = blk.var(m, name);
    let given = m.fx.here(given);
    let call = m.fx.call(consume, &[given]);
    let unit = m.unit();
    blk.bind("_", Written::None, unit, call);
}

/// `f = function (s: Box) -> u64 { r = ref s.p.deref; ...; v = read r.deref;
/// v }`, with `consume(s)` before the last mention of `r`, or after it:
/// moving the record hands over the allocation its field points to.
fn record_given_away(broken: bool) -> Case {
    let mut m = Lw::new();
    let (boxed, _, consume) = boxed(&mut m, true);
    let ty = m.fx.b.type_con(boxed);
    let s = m.fx.many("s", ty);
    let mut blk = Blk::new(&["s"]);
    reader_of_the_box(&mut m, &mut blk);
    if broken {
        consume_of(&mut m, &mut blk, consume, "s");
    }
    let word = m.word();
    m.read_into(&mut blk, "v", word, Cell::Deref("r"));
    if !broken {
        consume_of(&mut m, &mut blk, consume, "s");
    }
    let tail = blk.var(&mut m, "v");
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[s], result, body);
    m.case(f)
}

#[test]
fn giving_away_a_record_whose_pointer_a_live_reader_reads_through_is_refused() {
    record_given_away(true).refused(Why::LendFree);
}

#[test]
fn giving_away_a_record_after_the_last_mention_of_the_reader_passes() {
    record_given_away(false).accepted();
}

/// `f = function (s: Box) -> u64 { r = ref s.p.deref; match s { Box(b) => {
/// ...; v = read r.deref; ...; v } } }`, with `consume(b)` before the last
/// mention of `r`, or after it: the field a branch binds is the field of the
/// scrutinee, and taking the record apart frees nothing.
fn field_given_away(free: bool) -> Case {
    let mut m = Lw::new();
    let (boxed, ctor, consume) = boxed(&mut m, false);
    let ty = m.fx.b.type_con(boxed);
    let s = m.fx.many("s", ty);
    let mut blk = Blk::new(&["s"]);
    reader_of_the_box(&mut m, &mut blk);
    // The branch stands under [s, r, b, same].
    let mut inner = Blk::new(&["s", "r", "b", "same"]);
    if free {
        consume_of(&mut m, &mut inner, consume, "b");
    }
    let word = m.word();
    m.read_into(&mut inner, "v", word, Cell::Deref("r"));
    if !free {
        consume_of(&mut m, &mut inner, consume, "b");
    }
    let tail = inner.var(&mut m, "v");
    let branch = inner.finish(&mut m, tail);
    let scrutinee = blk.var(&mut m, "s");
    let result = m.word();
    let matched = m.fx.b.match_on(scrutinee, boxed, result, &[(ctor, branch)]);
    // `same: Eq(Box, s, Box(b))`, under [s, r, b].
    let boxed_ty = m.fx.b.type_con(boxed);
    let (at_s, at_b) = (m.fx.var(2), m.fx.var(0));
    let taken = m.fx.ctor_app(ctor, &[at_b]);
    let own = m.fx.eq_of(boxed_ty, at_s, taken);
    let own = m.fx.erased("same", own);
    let matched = m.fx.b.with_hypotheses(matched, 0, &[own]);
    let body = blk.finish(&mut m, matched);
    let result = m.word();
    let f = m.func("f", &[s], result, body);
    m.case(f)
}

#[test]
fn giving_away_the_field_a_branch_took_out_while_a_reader_through_it_lives_is_refused() {
    field_given_away(true).refused(Why::LendFree);
}

#[test]
fn taking_a_record_apart_while_a_reader_through_its_pointer_lives_passes() {
    field_given_away(false).accepted();
}

/// `f = function (p: Ptr(Ptr(u64))) -> Ptr(Ptr(u64)) { r = ref
/// p.deref.deref; ...; q = read p.deref; n = make(); write p.deref = n; _ =
/// consume(q); ...; p }`, with the read of the inner pointer before the last
/// mention of `r`, or after it: an owned value read out of memory is moved
/// out with the allocation it points to.
fn pointer_read_out(broken: bool) -> Case {
    let mut m = Lw::new();
    let (_, _, consume) = boxed(&mut m, false);
    let word = m.word();
    let made = m.fx.ptr_of(word);
    let make = m.extern_fn("make", &[], made);
    let word = m.word();
    let inner = m.fx.ptr_of(word);
    let outer = m.fx.ptr_of(inner);
    let p = m.fx.many("p", outer);
    let mut blk = Blk::new(&["p"]);
    let word = m.word();
    let behind = |m: &mut Lw, blk: &Blk| {
        let base = m.fx.b.cell(blk.ix("p"));
        let at = m.fx.b.val_place(base);
        m.fx.b.val_place(at)
    };
    let named = behind(&mut m, &blk);
    let ty = m.fx.b.ref_ty(word, named);
    let named = behind(&mut m, &blk);
    let lent = m.fx.b.lend(LendKind::Ref, named);
    blk.bind("r", Written::None, ty, lent);
    let word = m.word();
    if !broken {
        m.read_into(&mut blk, "v", word, Cell::Deref("r"));
    }
    let word_ptr = m.word();
    let inner = m.fx.ptr_of(word_ptr);
    blk.at_fault(true);
    m.read_into(&mut blk, "q", inner, Cell::Deref("p"));
    blk.at_fault(false);
    let word_ptr = m.word();
    let fresh = m.fx.ptr_of(word_ptr);
    let call = m.fx.call(make, &[]);
    blk.bind("n", Written::None, fresh, call);
    let replaced = blk.var(&mut m, "n");
    m.write_to(&mut blk, Cell::Deref("p"), replaced);
    let given = blk.var(&mut m, "q");
    let call = m.fx.call(consume, &[given]);
    let unit = m.unit();
    blk.bind("_", Written::None, unit, call);
    if broken {
        m.read_into(&mut blk, "v", word, Cell::Deref("r"));
    }
    let tail = blk.var(&mut m, "p");
    let body = blk.finish(&mut m, tail);
    let word = m.word();
    let inner = m.fx.ptr_of(word);
    let result = m.fx.ptr_of(inner);
    let f = m.func("f", &[p], result, body);
    m.case(f)
}

#[test]
fn reading_out_a_pointer_while_a_reader_of_what_it_points_to_lives_is_refused() {
    pointer_read_out(true).refused(Why::LendFree);
}

#[test]
fn reading_out_a_pointer_after_the_last_mention_of_the_reader_passes() {
    pointer_read_out(false).accepted();
}

// ---- a place a `match` stands for --------------------------------------------------------

/// `Ref(u64, match b { yes => x, no => y })`, standing under [b, x, y].
fn reader_of_a_choice(m: &mut Lw) -> TermId {
    let boolean = m.fx.boolean;
    let (yes, no) = (m.fx.yes, m.fx.no);
    // Each branch stands under one more binder, its hypothesis.
    let x = m.fx.b.cell(2);
    let y = m.fx.b.cell(1);
    let (x, y) = (m.fx.b.place_term(x), m.fx.b.place_term(y));
    let scrutinee = m.fx.var(2);
    let place = m.place_ty();
    let mut matched =
        m.fx.b
            .match_on(scrutinee, boolean, place, &[(yes, x), (no, y)]);
    for (number, ctor) in [yes, no].into_iter().enumerate() {
        let boolean_ty = m.fx.b.type_con(boolean);
        let at_b = m.fx.var(2);
        let taken = m.fx.ctor(ctor);
        let own = m.fx.eq_of(boolean_ty, at_b, taken);
        let own = m.fx.erased("same", own);
        matched = m.fx.b.with_hypotheses(matched, number, &[own]);
    }
    let named = m.fx.b.place(lus_core::term::Place::Term(matched));
    let word = m.word();
    m.fx.b.ref_ty(word, named)
}

/// `g = extern function (b: Bool, x: u64, y: u64) -> Ref(u64, match b { yes
/// => x, no => y })` and `f = function (flag: Bool, a: u64, c: u64) -> u64 {
/// r = g(flag, a, c); <write>; v = read r.deref; v }`: the reader cites each
/// cell the `match` may name.
fn write_under_a_choice(written: Option<&'static str>) -> Case {
    let mut m = Lw::new();
    let boolean = m.fx.b.type_con(m.fx.boolean);
    let b = m.fx.many("b", boolean);
    let word = m.word();
    let x = m.fx.many("x", word);
    let word = m.word();
    let y = m.fx.many("y", word);
    let chosen = reader_of_a_choice(&mut m);
    let g = m.extern_fn("g", &[b, x, y], chosen);
    let boolean = m.fx.b.type_con(m.fx.boolean);
    let flag = m.fx.many("flag", boolean);
    let word = m.word();
    let a = m.fx.many("a", word);
    let word = m.word();
    let c = m.fx.many("c", word);
    let mut blk = Blk::new(&["flag", "a", "c"]);
    let ty = reader_of_a_choice(&mut m);
    let args = [
        blk.var(&mut m, "flag"),
        blk.var(&mut m, "a"),
        blk.var(&mut m, "c"),
    ];
    let call = m.fx.call(g, &args);
    blk.bind("r", Written::None, ty, call);
    if let Some(cell) = written {
        let five = m.fx.u64_lit(5);
        blk.at_fault(true);
        m.write_to(&mut blk, Cell::Var(cell), five);
        blk.at_fault(false);
    }
    let word = m.word();
    m.read_into(&mut blk, "v", word, Cell::Deref("r"));
    let tail = blk.var(&mut m, "v");
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[flag, a, c], result, body);
    m.case(f)
}

#[test]
fn a_write_to_a_cell_one_branch_of_a_live_reader_names_is_refused() {
    write_under_a_choice(Some("a")).refused(Why::LendWrite);
    write_under_a_choice(Some("c")).refused(Why::LendWrite);
}

#[test]
fn a_reader_of_a_cell_a_match_chooses_passes_when_nothing_writes() {
    write_under_a_choice(None).accepted();
}

// ---- a function applied where it stands -----------------------------------------------------

/// `f = function (x: u64) -> u64 { (function (y: u64) -> u64 { r = ref y;
/// ...; v = read r.deref; ...; v })(x) }`, with the write of `y` before the
/// last mention of `r`, or after it: the body is walked as any function is.
fn applied_in_place(broken: bool) -> Case {
    let mut m = Lw::new();
    let word = m.word();
    let x = m.fx.many("x", word);
    let mut inner = Blk::new(&["x", "y"]);
    let held = m.word();
    m.ref_of(&mut inner, "r", held, Cell::Var("y"));
    let word = m.word();
    if !broken {
        m.read_into(&mut inner, "v", word, Cell::Deref("r"));
    }
    let five = m.fx.u64_lit(5);
    inner.at_fault(true);
    m.write_to(&mut inner, Cell::Var("y"), five);
    inner.at_fault(false);
    if broken {
        m.read_into(&mut inner, "v", word, Cell::Deref("r"));
    }
    let tail = inner.var(&mut m, "v");
    let body = inner.finish(&mut m, tail);
    let word = m.word();
    let y = m.fx.many("y", word);
    let function = m.fx.b.lam(&[y], body);
    let given = m.fx.var(0);
    let applied = m.fx.b.app(function, &[given]);
    let result = m.word();
    let f = m.func("f", &[x], result, applied);
    m.case(f)
}

#[test]
fn a_write_under_a_live_reader_in_a_function_applied_where_it_stands_is_refused() {
    applied_in_place(true).refused(Why::LendWrite);
}

#[test]
fn a_function_applied_where_it_stands_that_keeps_the_rule_passes() {
    applied_in_place(false).accepted();
}

// ---- a lend stored where it outlives its cell --------------------------------------------------

/// `f = function (c: 0 Place, q: Ref(u64, c), p: Ptr(Ref(u64, c))) ->
/// Ptr(Ref(u64, c)) { x = 5; write p.deref = ref <x or q.deref>; p }`: what
/// `p` points to outlives the local `x`, and the cell `q` lends outlives the
/// call.
fn lend_stored_behind_a_pointer(local: bool) -> Case {
    let mut m = Lw::new();
    let place = m.place_ty();
    let c = m.fx.erased("c", place);
    let word = m.word();
    let named = m.fx.b.abstract_place(0);
    let reader = m.fx.b.ref_ty(word, named);
    let q = m.fx.many("q", reader);
    let pointer = |m: &mut Lw, at: u32| {
        let word = m.word();
        let named = m.fx.b.abstract_place(at);
        let reader = m.fx.b.ref_ty(word, named);
        m.fx.ptr_of(reader)
    };
    // `p` stands under [c, q]; the result under [c, q, p].
    let held = pointer(&mut m, 1);
    let p = m.fx.many("p", held);
    let mut blk = Blk::new(&["c", "q", "p"]);
    let five = m.fx.u64_lit(5);
    let word = m.word();
    blk.bind("x", Written::None, word, five);
    let cell = if local {
        Cell::Var("x")
    } else {
        Cell::Deref("q")
    };
    let named = cell.make(&mut m, &blk);
    let lent = m.fx.b.lend(LendKind::Ref, named);
    blk.at_fault(true);
    m.write_to(&mut blk, Cell::Deref("p"), lent);
    blk.at_fault(false);
    let tail = blk.var(&mut m, "p");
    let body = blk.finish(&mut m, tail);
    let result = pointer(&mut m, 2);
    let f = m.func("f", &[c, q, p], result, body);
    m.case(f)
}

#[test]
fn a_lend_of_a_local_written_behind_a_pointer_is_refused() {
    lend_stored_behind_a_pointer(true).refused(Why::LendScope);
}

#[test]
fn a_lend_of_a_cell_the_caller_keeps_written_behind_a_pointer_passes() {
    lend_stored_behind_a_pointer(false).accepted();
}

// ---- the pointers behind a pointer ---------------------------------------------------

/// `f = function (p: Ptr(Ptr(u64))) -> u64 { r = ref p.deref.deref; ...; v =
/// read r.deref; ...; v }`, with `consume(p)` before the last mention of `r`,
/// or after it: moving a pointer hands over every allocation reachable
/// through it, the one its pointee points to included.
fn pointer_to_pointer_given_away(broken: bool) -> Case {
    let mut m = Lw::new();
    let word = m.word();
    let inner = m.fx.ptr_of(word);
    let outer = m.fx.ptr_of(inner);
    let arg = m.fx.many("b", outer);
    let unit = m.unit();
    let consume = m.extern_fn("consume", &[arg], unit);
    let word = m.word();
    let inner = m.fx.ptr_of(word);
    let outer = m.fx.ptr_of(inner);
    let p = m.fx.many("p", outer);
    let mut blk = Blk::new(&["p"]);
    let behind = |m: &mut Lw, blk: &Blk| {
        let base = m.fx.b.cell(blk.ix("p"));
        let at = m.fx.b.val_place(base);
        m.fx.b.val_place(at)
    };
    let word = m.word();
    let named = behind(&mut m, &blk);
    let ty = m.fx.b.ref_ty(word, named);
    let named = behind(&mut m, &blk);
    let lent = m.fx.b.lend(LendKind::Ref, named);
    blk.bind("r", Written::None, ty, lent);
    if broken {
        consume_of(&mut m, &mut blk, consume, "p");
    }
    let word = m.word();
    m.read_into(&mut blk, "v", word, Cell::Deref("r"));
    if !broken {
        consume_of(&mut m, &mut blk, consume, "p");
    }
    let tail = blk.var(&mut m, "v");
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[p], result, body);
    m.case(f)
}

#[test]
fn giving_away_a_pointer_while_a_reader_behind_its_pointee_lives_is_refused() {
    pointer_to_pointer_given_away(true).refused(Why::LendFree);
}

#[test]
fn giving_away_a_pointer_after_the_last_mention_of_the_reader_behind_it_passes() {
    pointer_to_pointer_given_away(false).accepted();
}

// ---- a reader is not a writer --------------------------------------------------------

/// `f = function (x: u64) -> u64 { w = <ref or mut> x; write w.deref = 1; v =
/// read x; v }`: a writer writes its cell, and a reader cannot.
fn write_through(kind: LendKind) -> Case {
    let mut m = Lw::new();
    let word = m.word();
    let x = m.fx.many("x", word);
    let mut blk = Blk::new(&["x"]);
    let held = m.word();
    m.lend_of(&mut blk, "w", held, Cell::Var("x"), kind);
    let one = m.fx.u64_lit(1);
    blk.at_fault(true);
    m.write_to(&mut blk, Cell::Deref("w"), one);
    blk.at_fault(false);
    let word = m.word();
    m.read_into(&mut blk, "v", word, Cell::Var("x"));
    let tail = blk.var(&mut m, "v");
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[x], result, body);
    m.case(f)
}

#[test]
fn a_write_through_a_reader_is_refused() {
    write_through(LendKind::Ref).refused(Why::LendReader);
}

#[test]
fn a_write_through_a_writer_passes() {
    write_through(LendKind::Mut).accepted();
}

// ---- a writer is used whole once -----------------------------------------------------

/// `give = extern function (c: 0 Place, w: Mut(u64, c)) -> Unit` and `f =
/// function (x: u64) -> Unit { w = mut x; _ = give(x, w); ...; unit }`, with a
/// second `give(x, w)` or none.
fn writer_passed_on(twice: bool) -> Case {
    let mut m = Lw::new();
    let place = m.place_ty();
    let c = m.fx.erased("c", place);
    let (word, at_c) = (m.word(), m.fx.b.abstract_place(0));
    let writer = m.fx.b.mut_ty(word, at_c);
    let w = m.fx.many("w", writer);
    let unit = m.unit();
    let give = m.extern_fn("give", &[c, w], unit);
    let word = m.word();
    let x = m.fx.many("x", word);
    let mut blk = Blk::new(&["x"]);
    let held = m.word();
    m.mut_of(&mut blk, "w", held, Cell::Var("x"));
    let times = if twice { 2 } else { 1 };
    for time in 0..times {
        let cell = Cell::Var("x").make(&mut m, &blk);
        let named = m.fx.b.place_term(cell);
        let given = blk.var(&mut m, "w");
        // The walk meets the later use first, so the earlier one is the second.
        let given = if time == 0 { m.fx.here(given) } else { given };
        let call = m.fx.call(give, &[named, given]);
        let unit = m.unit();
        blk.bind("_", Written::None, unit, call);
    }
    let tail = m.unit_value();
    let body = blk.finish(&mut m, tail);
    let result = m.unit();
    let f = m.func("f", &[x], result, body);
    m.case(f)
}

/// The rule of lends alone on the case's global, apart from the count of
/// uses that runs before it.
fn lends_alone(case: &Case) -> Result<(), lus_kernel::Refusal> {
    let mut kernel = lus_kernel::Kernel::new(&case.fx.b.store, &case.fx.b.signature, &case.info);
    lus_kernel::lends::check_lends(&mut kernel, case.global, &[case.global])
}

#[test]
fn a_writer_passed_on_twice_is_refused_by_the_rule_of_lends() {
    let case = writer_passed_on(true);
    let refusal = lends_alone(&case).err();
    assert_eq!(
        refusal.map(|r| (r.why, r.origin)),
        Some((Why::LendUnique, Origin(HERE)))
    );
    assert!(case.fx.run(&case.info).is_err());
}

#[test]
fn a_writer_passed_on_once_passes() {
    let case = writer_passed_on(false);
    assert_eq!(lends_alone(&case), Ok(()));
    case.accepted();
}

// ---- a lend into the same value --------------------------------------------------------

/// `(p: Ptr(u64), r: Ref(u64, p.deref))`, or `(p: u64, r: Ref(u64, p))` when
/// `inline`.
fn self_lending(m: &mut Lw, inline: bool) -> TermId {
    let word = m.word();
    let first_ty = if inline { word } else { m.fx.ptr_of(word) };
    let first = m.fx.many("p", first_ty);
    let word = m.word();
    let base = m.fx.b.cell(0);
    let named = if inline { base } else { m.fx.b.val_place(base) };
    let lent = m.fx.b.ref_ty(word, named);
    let second = m.fx.many("r", lent);
    m.fx.b.tuple_ty(&[first, second])
}

/// `(p: Ptr(u64), q: Ptr(u64), r: Ref(u64, p.deref))`, or with `declared`
/// the type `Held = type { Held(p: Ptr(u64), q: Ptr(u64), r: Ref(u64,
/// p.deref)) }` declared once.
fn two_pointers_one_lent(m: &mut Lw, declared: Option<TypeConId>) -> TermId {
    if let Some(held) = declared {
        return m.fx.b.type_con(held);
    }
    let fields = two_pointers_fields(m);
    m.fx.b.tuple_ty(&fields)
}

/// A type former whose one constructor has the fields of
/// `two_pointers_one_lent`.
fn two_pointers_declared(m: &mut Lw) -> TypeConId {
    let held = m.fx.b.declare_type("Held", &[], &[]);
    let fields = two_pointers_fields(m);
    m.fx.b.declare_ctor(held, "Held", &fields, &[]);
    held
}

fn two_pointers_fields(m: &mut Lw) -> [Binder; 3] {
    let word = m.word();
    let ptr = m.fx.ptr_of(word);
    let first = m.fx.many("p", ptr);
    let word = m.word();
    let ptr = m.fx.ptr_of(word);
    let second = m.fx.many("q", ptr);
    let word = m.word();
    let base = m.fx.b.cell(1);
    let named = m.fx.b.val_place(base);
    let lent = m.fx.b.ref_ty(word, named);
    let third = m.fx.many("r", lent);
    [first, second, third]
}

/// `keep = extern function (t: ty) -> Unit`.
fn keep_of(m: &mut Lw, ty: TermId) -> GlobalId {
    let t = m.fx.many("t", ty);
    let unit = m.unit();
    m.extern_fn("keep", &[t], unit)
}

/// `f = function (t: (p: Ptr(u64), q: Ptr(u64), r: Ref(u64, p.deref))) -> u64
/// { write t.<p or q>.deref = 1; v = read t.r.deref; _ = keep(t); v }`, `t`
/// a tuple or a `Held`: the field that lends holds the cell an earlier field
/// points to, and no other.
fn write_beside_own_field(field: u32, declared: bool) -> Case {
    let mut m = Lw::new();
    let held = declared.then(|| two_pointers_declared(&mut m));
    let ty = two_pointers_one_lent(&mut m, held);
    let keep = keep_of(&mut m, ty);
    let ty = two_pointers_one_lent(&mut m, held);
    let t = m.fx.many("t", ty);
    let mut blk = Blk::new(&["t"]);
    let base = m.fx.b.cell(blk.ix("t"));
    let at = m.fx.b.proj_place(base, field, "f");
    let cell = m.fx.b.val_place(at);
    let one = m.fx.u64_lit(1);
    let write = m.fx.b.write(cell, one);
    let write = m.fx.here(write);
    let unit = m.unit();
    blk.bind("_", Written::None, unit, write);
    let base = m.fx.b.cell(blk.ix("t"));
    let at = m.fx.b.proj_place(base, 2, "r");
    let cell = m.fx.b.val_place(at);
    let read = m.fx.b.read(cell);
    let word = m.word();
    blk.bind("v", Written::None, word, read);
    let given = blk.var(&mut m, "t");
    let call = m.fx.call(keep, &[given]);
    let unit = m.unit();
    blk.bind("_", Written::None, unit, call);
    let tail = blk.var(&mut m, "v");
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[t], result, body);
    m.case(f)
}

#[test]
fn a_write_of_the_cell_a_field_of_a_live_tuple_lends_is_refused() {
    write_beside_own_field(0, false).refused(Why::LendWrite);
}

#[test]
fn a_write_of_a_cell_no_field_of_the_tuple_lends_passes() {
    write_beside_own_field(1, false).accepted();
}

#[test]
fn a_write_of_the_cell_a_field_of_a_live_record_lends_is_refused() {
    write_beside_own_field(0, true).refused(Why::LendWrite);
}

#[test]
fn a_write_of_a_cell_no_field_of_the_record_lends_passes() {
    write_beside_own_field(1, true).accepted();
}

/// `f = function (t: (p: u64, r: Ref(u64, p))) -> Unit { unit }`: a field
/// that lends a cell an earlier field holds inline would point at the old
/// place once the tuple moves.
#[test]
fn a_field_that_lends_an_inline_field_of_the_same_value_is_refused() {
    let mut m = Lw::new();
    let ty = self_lending(&mut m, true);
    let t = m.fx.many("t", ty);
    let unit = m.unit_value();
    let body = m.fx.here(unit);
    let result = m.unit();
    let f = m.func("f", &[t], result, body);
    m.case(f).refused(Why::LendScope);
}

/// `f = function (t: (p: Ptr(u64), r: Ref(u64, p.deref))) -> Unit { keep(t)
/// }`: a field may lend what an earlier field points to, and the tuple moves
/// whole with the allocation.
#[test]
fn a_tuple_that_lends_what_its_own_pointer_points_to_moves_whole() {
    let mut m = Lw::new();
    let ty = self_lending(&mut m, false);
    let keep = keep_of(&mut m, ty);
    let ty = self_lending(&mut m, false);
    let t = m.fx.many("t", ty);
    let given = m.fx.var(0);
    let body = m.fx.call(keep, &[given]);
    let result = m.unit();
    let f = m.func("f", &[t], result, body);
    m.case(f).accepted();
}

// ---- a scrutinee that writes --------------------------------------------------------------

/// `g = extern function (c: 0 Place, w: Mut(u64, c)) -> Bool` and `f =
/// function (x: u64) -> u64 { r = ref x; match g(x, mut x) { yes => { v =
/// read r.deref; v }, no => 0 } }`, or with no branch that reads `r`: every
/// branch is on the rest of the path while the scrutinee runs.
fn scrutinee_writes(read_in_branch: bool) -> Case {
    let mut m = Lw::new();
    let place = m.place_ty();
    let c = m.fx.erased("c", place);
    let (word, at_c) = (m.word(), m.fx.b.abstract_place(0));
    let writer = m.fx.b.mut_ty(word, at_c);
    let w = m.fx.many("w", writer);
    let boolean = m.fx.b.type_con(m.fx.boolean);
    let g = m.extern_fn("g", &[c, w], boolean);
    let word = m.word();
    let x = m.fx.many("x", word);
    let mut blk = Blk::new(&["x"]);
    let held = m.word();
    m.ref_of(&mut blk, "r", held, Cell::Var("x"));
    let cell = Cell::Var("x").make(&mut m, &blk);
    let named = m.fx.b.place_term(cell);
    let cell = Cell::Var("x").make(&mut m, &blk);
    let lent = m.fx.b.lend(LendKind::Mut, cell);
    let lent = m.fx.here(lent);
    let scrutinee = m.fx.call(g, &[named, lent]);
    let yes = if read_in_branch {
        let mut inner = Blk::new(&["x", "r", "same"]);
        let word = m.word();
        m.read_into(&mut inner, "v", word, Cell::Deref("r"));
        let tail = inner.var(&mut m, "v");
        inner.finish(&mut m, tail)
    } else {
        m.fx.u64_lit(1)
    };
    let no = m.fx.u64_lit(0);
    let result = m.word();
    let (yes_ctor, no_ctor, boolean) = (m.fx.yes, m.fx.no, m.fx.boolean);
    let matched = m.fx.b.match_on(
        scrutinee,
        boolean,
        result,
        &[(yes_ctor, yes), (no_ctor, no)],
    );
    // Each branch knows what the call gave, `Eq(Bool, g(x, mut x), <ctor>)`.
    let mut matched = matched;
    for (number, ctor) in [yes_ctor, no_ctor].into_iter().enumerate() {
        let boolean_ty = m.fx.b.type_con(boolean);
        let cell = Cell::Var("x").make(&mut m, &blk);
        let named = m.fx.b.place_term(cell);
        let cell = Cell::Var("x").make(&mut m, &blk);
        let lent = m.fx.b.lend(LendKind::Mut, cell);
        let again = m.fx.call(g, &[named, lent]);
        let taken = m.fx.ctor(ctor);
        let own = m.fx.eq_of(boolean_ty, again, taken);
        let own = m.fx.erased("same", own);
        matched = m.fx.b.with_hypotheses(matched, number, &[own]);
    }
    let body = blk.finish(&mut m, matched);
    let result = m.word();
    let f = m.func("f", &[x], result, body);
    m.case(f)
}

#[test]
fn a_scrutinee_that_writes_a_cell_a_branch_reads_through_a_reader_is_refused() {
    scrutinee_writes(true).refused(Why::LendWrite);
}

#[test]
fn a_scrutinee_that_writes_a_cell_no_branch_reads_again_passes() {
    scrutinee_writes(false).accepted();
}

// ---- a writer parameter used again --------------------------------------------------------

/// `give = extern function (c: 0 Place, w: Mut(u64, c)) -> Unit`, the writer
/// passed on bare.
fn give_of(m: &mut Lw) -> GlobalId {
    let place = m.place_ty();
    let c = m.fx.erased("c", place);
    let (word, at_c) = (m.word(), m.fx.b.abstract_place(0));
    let writer = m.fx.b.mut_ty(word, at_c);
    let w = m.fx.many("w", writer);
    let unit = m.unit();
    m.extern_fn("give", &[c, w], unit)
}

/// `_: Unit = give(c, w)`, with `w` at the expected place when `mark`.
fn give_in(m: &mut Lw, blk: &mut Blk, give: GlobalId, mark: bool) {
    let named = blk.var(m, "c");
    let given = blk.var(m, "w");
    let given = m.fx.here_if(given, mark);
    let call = m.fx.call(give, &[named, given]);
    let unit = m.unit();
    blk.bind("_", Written::None, unit, call);
}

/// `f = function (c: 0 Place, w: Mut(u64, c)) -> u64 { write w.deref = 5; v
/// = read w.deref; write w.deref = 6; _ = give(c, w); v }`: every access goes
/// through the writer, which is used again. With `lent_on`, `f { s = mut
/// w.deref; write w.deref = 5; write s.deref = 6; 0 }`: the writer `s` lent
/// on from `w` is another value that cites the cell.
fn through_the_writer(lent_on: bool) -> Case {
    let mut m = Lw::new();
    let give = give_of(&mut m);
    let place = m.place_ty();
    let c = m.fx.erased("c", place);
    let (word, at_c) = (m.word(), m.fx.b.abstract_place(0));
    let writer = m.fx.b.mut_ty(word, at_c);
    let w = m.fx.many("w", writer);
    let mut blk = Blk::new(&["c", "w"]);
    if lent_on {
        let held = m.word();
        m.mut_of(&mut blk, "s", held, Cell::Deref("w"));
    }
    let five = m.fx.u64_lit(5);
    blk.at_fault(true);
    m.write_to(&mut blk, Cell::Deref("w"), five);
    blk.at_fault(false);
    let six = m.fx.u64_lit(6);
    let tail = if lent_on {
        m.write_to(&mut blk, Cell::Deref("s"), six);
        m.fx.u64_lit(0)
    } else {
        let word = m.word();
        m.read_into(&mut blk, "v", word, Cell::Deref("w"));
        m.write_to(&mut blk, Cell::Deref("w"), six);
        give_in(&mut m, &mut blk, give, false);
        blk.var(&mut m, "v")
    };
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[c, w], result, body);
    m.case(f)
}

#[test]
fn a_write_through_a_writer_parameter_while_a_writer_lent_on_from_it_lives_is_refused() {
    through_the_writer(true).refused(Why::LendWrite);
}

#[test]
fn a_writer_parameter_written_read_and_passed_on_passes() {
    through_the_writer(false).accepted();
}

// ---- a lend passed bare -------------------------------------------------------------------

/// `f = function (c: 0 Place, w: Mut(u64, c), r: Ref(u64, c)) -> u64 { _ =
/// give(c, w); v = read r.deref; v }`, or `0` in place of the read: a writer
/// passed bare writes the cell its type lends. (Read before the call, `r`
/// reads a cell `w`, alive, writes.)
fn writer_passed_bare(broken: bool) -> Case {
    let mut m = Lw::new();
    let give = give_of(&mut m);
    let place = m.place_ty();
    let c = m.fx.erased("c", place);
    let (word, at_c) = (m.word(), m.fx.b.abstract_place(0));
    let writer = m.fx.b.mut_ty(word, at_c);
    let w = m.fx.many("w", writer);
    let (word, at_c) = (m.word(), m.fx.b.abstract_place(1));
    let reader = m.fx.b.ref_ty(word, at_c);
    let r = m.fx.many("r", reader);
    let mut blk = Blk::new(&["c", "w", "r"]);
    give_in(&mut m, &mut blk, give, true);
    let tail = if broken {
        let word = m.word();
        m.read_into(&mut blk, "v", word, Cell::Deref("r"));
        blk.var(&mut m, "v")
    } else {
        m.fx.u64_lit(0)
    };
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[c, w, r], result, body);
    m.case(f)
}

#[test]
fn a_writer_passed_bare_while_a_reader_of_its_cell_lives_is_refused() {
    writer_passed_bare(true).refused(Why::LendWrite);
}

#[test]
fn a_writer_passed_bare_with_no_reader_of_its_cell_used_later_passes() {
    writer_passed_bare(false).accepted();
}

/// `look = extern function (c: 0 Place, r: Ref(u64, c)) -> Unit` and `f =
/// function (c: 0 Place, w: Mut(u64, c), r: Ref(u64, c)) -> Unit { _ =
/// look(c, r); give(c, w) }`, or with no call of `give`: a reader passed bare
/// reads the cell its type lends, which `w`, alive, writes. (After the call
/// of `give`, `r` would be alive where `w` writes the cell.)
fn reader_passed_bare(broken: bool) -> Case {
    let mut m = Lw::new();
    let give = give_of(&mut m);
    let place = m.place_ty();
    let c = m.fx.erased("c", place);
    let (word, at_c) = (m.word(), m.fx.b.abstract_place(0));
    let reader = m.fx.b.ref_ty(word, at_c);
    let r = m.fx.many("r", reader);
    let unit = m.unit();
    let look = m.extern_fn("look", &[c, r], unit);
    let place = m.place_ty();
    let c = m.fx.erased("c", place);
    let (word, at_c) = (m.word(), m.fx.b.abstract_place(0));
    let writer = m.fx.b.mut_ty(word, at_c);
    let w = m.fx.many("w", writer);
    let (word, at_c) = (m.word(), m.fx.b.abstract_place(1));
    let reader = m.fx.b.ref_ty(word, at_c);
    let r = m.fx.many("r", reader);
    let mut blk = Blk::new(&["c", "w", "r"]);
    let look_in = |m: &mut Lw, blk: &mut Blk| {
        let named = blk.var(m, "c");
        let given = blk.var(m, "r");
        let given = m.fx.here(given);
        let call = m.fx.call(look, &[named, given]);
        let unit = m.unit();
        blk.bind("_", Written::None, unit, call);
    };
    look_in(&mut m, &mut blk);
    if broken {
        give_in(&mut m, &mut blk, give, false);
    }
    let tail = m.unit_value();
    let body = blk.finish(&mut m, tail);
    let result = m.unit();
    let f = m.func("f", &[c, w, r], result, body);
    m.case(f)
}

#[test]
fn a_reader_passed_bare_while_a_writer_of_its_cell_lives_is_refused() {
    reader_passed_bare(true).refused(Why::LendRead);
}

#[test]
fn a_reader_passed_bare_with_no_writer_of_its_cell_used_later_passes() {
    reader_passed_bare(false).accepted();
}

// ---- a body with no memory term -------------------------------------------------------

/// `consume = extern function (b: Ptr(u64)) -> Unit` and `f = function (p:
/// Ptr(u64), r: Ref(u64, p.deref)) -> Ref(u64, p.deref) { _ = consume(p); r
/// }`, or `-> Unit` with `unit` as the tail: a body that reads, writes and
/// lends nothing is walked all the same.
fn nothing_but_a_free(broken: bool) -> Case {
    let mut m = Lw::new();
    let word = m.word();
    let ptr = m.fx.ptr_of(word);
    let b = m.fx.many("b", ptr);
    let unit = m.unit();
    let consume = m.extern_fn("consume", &[b], unit);
    let word = m.word();
    let ptr = m.fx.ptr_of(word);
    let p = m.fx.many("p", ptr);
    let word = m.word();
    let base = m.fx.b.cell(0);
    let behind = m.fx.b.val_place(base);
    let reader = m.fx.b.ref_ty(word, behind);
    let r = m.fx.many("r", reader);
    let mut blk = Blk::new(&["p", "r"]);
    consume_of(&mut m, &mut blk, consume, "p");
    let (tail, result) = if broken {
        let tail = blk.var(&mut m, "r");
        let word = m.word();
        let base = m.fx.b.cell(1);
        let behind = m.fx.b.val_place(base);
        (tail, m.fx.b.ref_ty(word, behind))
    } else {
        (m.unit_value(), m.unit())
    };
    let body = blk.finish(&mut m, tail);
    let f = m.func("f", &[p, r], result, body);
    m.case(f)
}

#[test]
fn giving_away_an_allocation_a_returned_reader_reads_is_refused_with_no_memory_term() {
    nothing_but_a_free(true).refused(Why::LendFree);
}

#[test]
fn giving_away_an_allocation_no_later_reader_reads_passes() {
    nothing_but_a_free(false).accepted();
}

// ---- through a reader held in a field -------------------------------------------------------

/// `f = function (c: 0 Place, s: (r: Ref(u64, c))) -> u64 { write s.r.deref =
/// 1; 0 }`, or `v = read s.r.deref; v`: a reader is known by the type held
/// where the place follows it, not by the shape of the place.
fn write_through_a_field(write: bool) -> Case {
    let mut m = Lw::new();
    let place = m.place_ty();
    let c = m.fx.erased("c", place);
    let (word, at_c) = (m.word(), m.fx.b.abstract_place(0));
    let lend = m.fx.b.ref_ty(word, at_c);
    let field = m.fx.many("r", lend);
    let tuple = m.fx.b.tuple_ty(&[field]);
    let s = m.fx.many("s", tuple);
    let mut blk = Blk::new(&["c", "s"]);
    let base = m.fx.b.cell(blk.ix("s"));
    let at = m.fx.b.proj_place(base, 0, "r");
    let cell = m.fx.b.val_place(at);
    let tail = if write {
        let one = m.fx.u64_lit(1);
        let write = m.fx.b.write(cell, one);
        let write = m.fx.here(write);
        let unit = m.unit();
        blk.bind("_", Written::None, unit, write);
        m.fx.u64_lit(0)
    } else {
        let read = m.fx.b.read(cell);
        let word = m.word();
        blk.bind("v", Written::None, word, read);
        blk.var(&mut m, "v")
    };
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[c, s], result, body);
    m.case(f)
}

#[test]
fn a_write_through_a_reader_held_in_a_field_is_refused() {
    write_through_a_field(true).refused(Why::LendReader);
}

#[test]
fn a_read_through_a_reader_held_in_a_field_passes() {
    write_through_a_field(false).accepted();
}

// ---- a read beside a writer in one call ----------------------------------------------------

/// `h = extern function (d: 0 Place, v: u64, w: Mut(u64, d)) -> Unit` and `f
/// = function (x: u64, y: u64) -> Unit { h(x, read <x or y>, mut x) }`: the
/// arguments are made in any order, so a read beside a writer of its cell
/// in one call reads a cell lent to be written.
fn read_beside_a_writer(broken: bool) -> Case {
    let mut m = Lw::new();
    let place = m.place_ty();
    let d = m.fx.erased("d", place);
    let word = m.word();
    let v = m.fx.many("v", word);
    let (word, at_d) = (m.word(), m.fx.b.abstract_place(1));
    let writer = m.fx.b.mut_ty(word, at_d);
    let w = m.fx.many("w", writer);
    let unit = m.unit();
    let h = m.extern_fn("h", &[d, v, w], unit);
    let word = m.word();
    let x = m.fx.many("x", word);
    let word = m.word();
    let y = m.fx.many("y", word);
    let blk = Blk::new(&["x", "y"]);
    let cell = Cell::Var("x").make(&mut m, &blk);
    let named = m.fx.b.place_term(cell);
    let read = Cell::Var(if broken { "x" } else { "y" }).make(&mut m, &blk);
    let read = m.fx.b.read(read);
    let read = m.fx.here(read);
    let cell = Cell::Var("x").make(&mut m, &blk);
    let lent = m.fx.b.lend(LendKind::Mut, cell);
    let body = m.fx.call(h, &[named, read, lent]);
    let result = m.unit();
    let f = m.func("f", &[x, y], result, body);
    m.case(f)
}

#[test]
fn a_call_that_reads_a_cell_it_lends_to_a_writer_is_refused() {
    read_beside_a_writer(true).refused(Why::LendAlias);
}

#[test]
fn a_call_that_reads_another_cell_than_the_one_it_lends_to_a_writer_passes() {
    read_beside_a_writer(false).accepted();
}

// ---- a lend into the same value, out of its heap cell ----------------------------------------

/// `Held = type { Held(p: u64, r: Ref(u64, p)) }`, `consume = extern
/// function (q: Ptr(Held)) -> Unit` and `f = function (q: Ptr(Held)) -> u64 {
/// v = match read q.deref { _ => 0 }; _ = consume(q); v }`, or `v = read
/// q.deref.p`: the record is built in place in the heap, and a read of it
/// whole moves it out, where its lend would name the old place.
fn self_lending_read_out(whole: bool) -> Case {
    let mut m = Lw::new();
    let held = m.fx.b.declare_type("Held", &[], &[]);
    let word = m.word();
    let first = m.fx.many("p", word);
    let (word, base) = (m.word(), m.fx.b.cell(0));
    let lent = m.fx.b.ref_ty(word, base);
    let second = m.fx.many("r", lent);
    m.fx.b.declare_ctor(held, "Held", &[first, second], &[]);
    let ty = m.fx.b.type_con(held);
    let ptr = m.fx.ptr_of(ty);
    let taken = m.fx.many("q", ptr);
    let unit = m.unit();
    let consume = m.extern_fn("consume", &[taken], unit);
    let ty = m.fx.b.type_con(held);
    let ptr = m.fx.ptr_of(ty);
    let q = m.fx.many("q", ptr);
    let mut blk = Blk::new(&["q"]);
    let word = m.word();
    let value = if whole {
        let cell = Cell::Deref("q").make(&mut m, &blk);
        let read = m.fx.b.read(cell);
        let read = m.fx.here(read);
        // A catch-all takes nothing apart, so it binds no field.
        let result = m.word();
        let zero = m.fx.u64_lit(0);
        m.fx.b
            .match_full(read, Some(held), "s", result, &[], Some(zero))
    } else {
        let base = m.fx.b.cell(blk.ix("q"));
        let behind = m.fx.b.val_place(base);
        let field = m.fx.b.proj_place(behind, 0, "p");
        m.fx.b.read(field)
    };
    blk.bind("v", Written::None, word, value);
    consume_of(&mut m, &mut blk, consume, "q");
    let tail = blk.var(&mut m, "v");
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[q], result, body);
    m.case(f)
}

#[test]
fn a_record_that_lends_into_itself_read_out_of_its_heap_cell_is_refused() {
    self_lending_read_out(true).refused(Why::LendScope);
}

#[test]
fn a_field_read_out_of_a_record_that_lends_into_itself_passes() {
    self_lending_read_out(false).accepted();
}

// ---- a reader in a ghost position -------------------------------------------------------------

/// `(a: u64, b: u64)`.
fn pair(m: &mut Lw) -> TermId {
    let word = m.word();
    let a = m.fx.many("a", word);
    let word = m.word();
    let b = m.fx.many("b", word);
    m.fx.b.tuple_ty(&[a, b])
}

/// `c: 0 Place, src: 0 Ref((a: u64, b: u64), c)`.
fn ghost_reader(m: &mut Lw) -> [lus_core::term::Binder; 2] {
    let place = m.place_ty();
    let c = m.fx.erased("c", place);
    let held = pair(m);
    let at_c = m.fx.b.abstract_place(0);
    let lent = m.fx.b.ref_ty(held, at_c);
    let src = m.fx.erased("src", lent);
    [c, src]
}

/// `Ends = type (c: 0 Place, src: 0 Ref((a: u64, b: u64), c)) { Ends(first:
/// Ref(u64, src.deref.a)) }`, `keep = extern function (c: 0 Place, s: 0
/// Ref((a: u64, b: u64), c), e: Ends(c, s)) -> Unit` and `f = function (t:
/// (a: u64, b: u64)) -> Unit { e: Ends(t, ref t) = Ends(t, ref t, ref t.a);
/// write t.<a or b> = 1; keep(t, ref t, e) }`: the reader in the ghost
/// position locks nothing, the field that runs locks `t.a`.
fn ghost_reader_argument(field: u32) -> Case {
    let mut m = Lw::new();
    let params = ghost_reader(&mut m);
    let ends = m.fx.b.declare_type("Ends", &params, &[]);
    let word = m.word();
    let src = m.fx.b.cell(0);
    let behind = m.fx.b.val_place(src);
    let first = m.fx.b.proj_place(behind, 0, "a");
    let lent = m.fx.b.ref_ty(word, first);
    let first = m.fx.many("first", lent);
    let ctor = m.fx.b.declare_ctor(ends, "Ends", &[first], &[]);
    let [c, s] = ghost_reader(&mut m);
    let (at_c, at_s) = (m.fx.var(1), m.fx.var(0));
    let ty = m.fx.type_app(ends, &[at_c, at_s]);
    let e = m.fx.many("e", ty);
    let unit = m.unit();
    let keep = m.extern_fn("keep", &[c, s, e], unit);

    let held = pair(&mut m);
    let t = m.fx.many("t", held);
    let mut blk = Blk::new(&["t"]);
    let ghosts = |m: &mut Lw, blk: &Blk| {
        let cell = Cell::Var("t").make(m, blk);
        let named = m.fx.b.place_term(cell);
        let cell = Cell::Var("t").make(m, blk);
        let lent = m.fx.b.lend(LendKind::Ref, cell);
        [named, lent]
    };
    let [named, lent] = ghosts(&mut m, &blk);
    let ty = m.fx.type_app(ends, &[named, lent]);
    let [named, lent] = ghosts(&mut m, &blk);
    let cell = Cell::Field("t", 0).make(&mut m, &blk);
    let first = m.fx.b.lend(LendKind::Ref, cell);
    let value = m.fx.ctor_app(ctor, &[named, lent, first]);
    blk.bind("e", Written::None, ty, value);
    let one = m.fx.u64_lit(1);
    blk.at_fault(true);
    m.write_to(&mut blk, Cell::Field("t", field), one);
    blk.at_fault(false);
    let [named, lent] = ghosts(&mut m, &blk);
    let given = blk.var(&mut m, "e");
    let tail = m.fx.call(keep, &[named, lent, given]);
    let body = blk.finish(&mut m, tail);
    let result = m.unit();
    let f = m.func("f", &[t], result, body);
    m.case(f)
}

#[test]
fn a_write_of_the_cell_a_runtime_field_of_a_live_record_lends_is_refused() {
    ghost_reader_argument(0).refused(Why::LendWrite);
}

#[test]
fn a_reader_given_as_a_ghost_argument_of_a_type_locks_nothing() {
    ghost_reader_argument(1).accepted();
}

// ---- a match of places inside a match of places -----------------------------------------------

/// `match b { yes => <yes>, no => <no> }` on the variable `b` at index `at`,
/// of type `Place`, each branch given its hypothesis `Eq(Bool, b, <ctor>)`;
/// each body stands under one more binder, the hypothesis.
fn choice(m: &mut Lw, at: u32, yes: TermId, no: TermId) -> TermId {
    let boolean = m.fx.boolean;
    let (yes_ctor, no_ctor) = (m.fx.yes, m.fx.no);
    let scrutinee = m.fx.var(at);
    let place = m.place_ty();
    let mut matched =
        m.fx.b
            .match_on(scrutinee, boolean, place, &[(yes_ctor, yes), (no_ctor, no)]);
    for (number, ctor) in [yes_ctor, no_ctor].into_iter().enumerate() {
        let boolean_ty = m.fx.b.type_con(boolean);
        let at_b = m.fx.var(at);
        let taken = m.fx.ctor(ctor);
        let own = m.fx.eq_of(boolean_ty, at_b, taken);
        let own = m.fx.erased("same", own);
        matched = m.fx.b.with_hypotheses(matched, number, &[own]);
    }
    matched
}

/// `Ref(u64, match b { yes => match b { yes => x, no => y }, no => z })`,
/// under `[b, x, y, z]`.
fn reader_of_a_nested_choice(m: &mut Lw) -> TermId {
    // The inner branches stand under [b, x, y, z, same, same].
    let x = m.fx.b.cell(4);
    let y = m.fx.b.cell(3);
    let (x, y) = (m.fx.b.place_term(x), m.fx.b.place_term(y));
    let inner = choice(m, 4, x, y);
    // The outer branch `no` stands under [b, x, y, z, same].
    let z = m.fx.b.cell(1);
    let z = m.fx.b.place_term(z);
    let outer = choice(m, 3, inner, z);
    let named = m.fx.b.place(lus_core::term::Place::Term(outer));
    let word = m.word();
    m.fx.b.ref_ty(word, named)
}

/// `g = extern function (b: Bool, x: u64, y: u64, z: u64) -> Ref(u64, match b
/// { yes => match b { yes => x, no => y }, no => z })` and `f = function
/// (flag: Bool, a: u64, c: u64, d: u64) -> u64 { r = g(flag, a, c, d);
/// <write>; v = read r.deref; v }`: the reader cites every cell the inner
/// `match` may name too.
fn write_under_a_nested_choice(written: Option<&'static str>) -> Case {
    let mut m = Lw::new();
    let mut params = Vec::new();
    let boolean = m.fx.b.type_con(m.fx.boolean);
    params.push(m.fx.many("b", boolean));
    for name in ["x", "y", "z"] {
        let word = m.word();
        params.push(m.fx.many(name, word));
    }
    let chosen = reader_of_a_nested_choice(&mut m);
    let g = m.extern_fn("g", &params, chosen);
    let mut params = Vec::new();
    let boolean = m.fx.b.type_con(m.fx.boolean);
    params.push(m.fx.many("flag", boolean));
    for name in ["a", "c", "d"] {
        let word = m.word();
        params.push(m.fx.many(name, word));
    }
    let mut blk = Blk::new(&["flag", "a", "c", "d"]);
    let ty = reader_of_a_nested_choice(&mut m);
    let args = [
        blk.var(&mut m, "flag"),
        blk.var(&mut m, "a"),
        blk.var(&mut m, "c"),
        blk.var(&mut m, "d"),
    ];
    let call = m.fx.call(g, &args);
    blk.bind("r", Written::None, ty, call);
    if let Some(cell) = written {
        let five = m.fx.u64_lit(5);
        blk.at_fault(true);
        m.write_to(&mut blk, Cell::Var(cell), five);
        blk.at_fault(false);
    }
    let word = m.word();
    m.read_into(&mut blk, "v", word, Cell::Deref("r"));
    let tail = blk.var(&mut m, "v");
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &params, result, body);
    m.case(f)
}

#[test]
fn a_write_to_a_cell_a_nested_branch_of_a_live_reader_names_is_refused() {
    write_under_a_nested_choice(Some("a")).refused(Why::LendWrite);
    write_under_a_nested_choice(Some("c")).refused(Why::LendWrite);
    write_under_a_nested_choice(Some("d")).refused(Why::LendWrite);
}

#[test]
fn a_reader_of_a_cell_a_nested_match_chooses_passes_when_nothing_writes() {
    write_under_a_nested_choice(None).accepted();
}

// ---- a lend lent on -------------------------------------------------------------------------

/// `f = function (c: 0 Place, w: Mut(u64, c)) -> Mut(u64, c) { s = mut
/// w.deref; write s.deref = 1; w }`, and with `v = read w.deref` while `s`
/// is used later: a writer lent on from `w` writes through `w` too, and `w`
/// is not touched while it lives.
fn writer_lent_on(broken: bool) -> Case {
    let mut m = Lw::new();
    let place = m.place_ty();
    let c = m.fx.erased("c", place);
    let (word, at_c) = (m.word(), m.fx.b.abstract_place(0));
    let writer = m.fx.b.mut_ty(word, at_c);
    let w = m.fx.many("w", writer);
    let mut blk = Blk::new(&["c", "w"]);
    let held = m.word();
    m.mut_of(&mut blk, "s", held, Cell::Deref("w"));
    if broken {
        let word = m.word();
        blk.at_fault(true);
        m.read_into(&mut blk, "v", word, Cell::Deref("w"));
        blk.at_fault(false);
    }
    let one = m.fx.u64_lit(1);
    m.write_to(&mut blk, Cell::Deref("s"), one);
    let tail = blk.var(&mut m, "w");
    let body = blk.finish(&mut m, tail);
    let (word, at_c) = (m.word(), m.fx.b.abstract_place(1));
    let result = m.fx.b.mut_ty(word, at_c);
    let f = m.func("f", &[c, w], result, body);
    m.case(f)
}

#[test]
fn a_read_of_a_writer_while_a_writer_lent_on_from_it_lives_is_refused() {
    writer_lent_on(true).refused(Why::LendRead);
}

#[test]
fn a_write_through_a_writer_lent_on_then_the_writer_given_back_passes() {
    writer_lent_on(false).accepted();
}

/// `f = function (c: 0 Place, w: Mut(u64, c)) -> u64 { r = ref w.deref; v =
/// read r.deref; write w.deref = 2; v }`, or with the write before the read
/// through `r`: a reader lent on from a writer reads through it, and the
/// writer does not write while the reader lives.
fn reader_lent_on(broken: bool) -> Case {
    let mut m = Lw::new();
    let place = m.place_ty();
    let c = m.fx.erased("c", place);
    let (word, at_c) = (m.word(), m.fx.b.abstract_place(0));
    let writer = m.fx.b.mut_ty(word, at_c);
    let w = m.fx.many("w", writer);
    let mut blk = Blk::new(&["c", "w"]);
    let held = m.word();
    m.ref_of(&mut blk, "r", held, Cell::Deref("w"));
    let two = m.fx.u64_lit(2);
    let word = m.word();
    if broken {
        blk.at_fault(true);
        m.write_to(&mut blk, Cell::Deref("w"), two);
        blk.at_fault(false);
        m.read_into(&mut blk, "v", word, Cell::Deref("r"));
    } else {
        m.read_into(&mut blk, "v", word, Cell::Deref("r"));
        m.write_to(&mut blk, Cell::Deref("w"), two);
    }
    let tail = blk.var(&mut m, "v");
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[c, w], result, body);
    m.case(f)
}

#[test]
fn a_write_of_a_writer_while_a_reader_lent_on_from_it_lives_is_refused() {
    reader_lent_on(true).refused(Why::LendWrite);
}

#[test]
fn a_read_through_a_reader_lent_on_from_a_writer_passes() {
    reader_lent_on(false).accepted();
}

/// `f = function (c: 0 Place, w: Mut(u64, c)) -> u64 { s = mut w.deref; t =
/// mut s.deref; write t.deref = 3; u = read s.deref; v = read w.deref; v }`,
/// or with the read through `s` before the write through `t`: a chain of
/// lends lent on, each one used again once the next is dead.
fn writer_lent_on_twice(broken: bool) -> Case {
    let mut m = Lw::new();
    let place = m.place_ty();
    let c = m.fx.erased("c", place);
    let (word, at_c) = (m.word(), m.fx.b.abstract_place(0));
    let writer = m.fx.b.mut_ty(word, at_c);
    let w = m.fx.many("w", writer);
    let mut blk = Blk::new(&["c", "w"]);
    let held = m.word();
    m.mut_of(&mut blk, "s", held, Cell::Deref("w"));
    let held = m.word();
    m.mut_of(&mut blk, "t", held, Cell::Deref("s"));
    let three = m.fx.u64_lit(3);
    let word = m.word();
    if broken {
        blk.at_fault(true);
        m.read_into(&mut blk, "u", word, Cell::Deref("s"));
        blk.at_fault(false);
        m.write_to(&mut blk, Cell::Deref("t"), three);
    } else {
        m.write_to(&mut blk, Cell::Deref("t"), three);
        m.read_into(&mut blk, "u", word, Cell::Deref("s"));
    }
    let word = m.word();
    m.read_into(&mut blk, "v", word, Cell::Deref("w"));
    let tail = blk.var(&mut m, "v");
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[c, w], result, body);
    m.case(f)
}

#[test]
fn a_read_through_a_writer_while_a_writer_lent_on_from_it_lives_is_refused() {
    writer_lent_on_twice(true).refused(Why::LendRead);
}

#[test]
fn a_chain_of_writers_lent_on_used_in_turn_passes() {
    writer_lent_on_twice(false).accepted();
}

/// `Wrap = type (T: <sort>) { Wrap(v: T) }`, with the class of its sort.
fn wrap(m: &mut Lw, class: SortClass) -> TypeConId {
    let sort = m.fx.b.sort_of(class);
    let t = m.fx.erased("T", sort);
    let written = match class {
        SortClass::One => Class::One,
        _ => Class::Many,
    };
    let wrap = m.fx.b.declare_type_of("Wrap", &[t], &[], Some(written));
    let held = m.fx.var(0);
    let v = m.fx.many("v", held);
    let _ = m.fx.b.declare_ctor(wrap, "Wrap", &[v], &[]);
    wrap
}

/// `f = function (c: 0 Place, d: 0 Place, w: Mut(u64, c), s: Wrap^depth(Ref(u64,
/// <c or d>))) -> Wrap^depth(Ref(u64, <c or d>)) { _ = write w.deref = 1; s }`:
/// the reader inside the wraps is alive at the write.
fn write_under_wrapped_reader(depth: u32, same: bool) -> Case {
    let mut m = Lw::new();
    let wrap = wrap(&mut m, SortClass::Many);
    // The type of `s`, with `lent` the de Bruijn index of the place it reads.
    let wrapped = |m: &mut Lw, lent: u32| {
        let word = m.word();
        let place = m.fx.b.abstract_place(lent);
        let mut ty = m.fx.b.ref_ty(word, place);
        for _ in 0..depth {
            ty = m.fx.type_app(wrap, &[ty]);
        }
        ty
    };
    let place = m.place_ty();
    let c = m.fx.erased("c", place);
    let place = m.place_ty();
    let d = m.fx.erased("d", place);
    let (word, at_c) = (m.word(), m.fx.b.abstract_place(1));
    let writer = m.fx.b.mut_ty(word, at_c);
    let w = m.fx.many("w", writer);
    let read = if same { 2 } else { 1 };
    let held = wrapped(&mut m, read);
    let s = m.fx.many("s", held);
    let mut blk = Blk::new(&["c", "d", "w", "s"]);
    let one = m.fx.u64_lit(1);
    blk.at_fault(true);
    m.write_to(&mut blk, Cell::Deref("w"), one);
    blk.at_fault(false);
    let tail = blk.var(&mut m, "s");
    let body = blk.finish(&mut m, tail);
    let result = wrapped(&mut m, read + 1);
    let f = m.func("f", &[c, d, w, s], result, body);
    m.case(f)
}

#[test]
fn a_write_under_a_reader_held_bare_is_refused() {
    write_under_wrapped_reader(0, true).refused(Why::LendWrite);
}

#[test]
fn a_write_beside_a_reader_of_another_cell_held_bare_passes() {
    write_under_wrapped_reader(0, false).accepted();
}

#[test]
fn a_write_under_a_reader_held_in_a_type_former_is_refused() {
    write_under_wrapped_reader(1, true).refused(Why::LendWrite);
}

#[test]
fn a_write_beside_a_reader_of_another_cell_in_a_type_former_passes() {
    write_under_wrapped_reader(1, false).accepted();
}

#[test]
fn a_write_under_a_reader_in_a_type_former_nested_in_itself_is_refused() {
    write_under_wrapped_reader(2, true).refused(Why::LendWrite);
}

#[test]
fn a_write_beside_a_reader_of_another_cell_nested_in_itself_passes() {
    write_under_wrapped_reader(2, false).accepted();
}

/// `Chain = 1 type (T: * Type) { End; Link(v: T, next: Ptr(Chain(T))) }`: a
/// type that holds itself behind a pointer.
fn chain(m: &mut Lw) -> TypeConId {
    let sort = m.fx.b.sort_of(SortClass::Many);
    let t = m.fx.erased("T", sort);
    let chain = m.fx.b.declare_type_of("Chain", &[t], &[], Some(Class::One));
    let _ = m.fx.b.declare_ctor(chain, "End", &[], &[]);
    let held = m.fx.var(0);
    let v = m.fx.many("v", held);
    let elem = m.fx.var(1);
    let itself = m.fx.type_app(chain, &[elem]);
    let next_ty = m.fx.ptr_of(itself);
    let next = m.fx.many("next", next_ty);
    let _ = m.fx.b.declare_ctor(chain, "Link", &[v, next], &[]);
    chain
}

/// `f = function (c: 0 Place, d: 0 Place, w: Mut(u64, c), s: Chain(Ref(u64,
/// <c or d>))) -> Chain(Ref(u64, <c or d>)) { _ = write w.deref = 1; s }`.
fn write_under_chained_reader(same: bool) -> Case {
    let mut m = Lw::new();
    let chain = chain(&mut m);
    let chained = |m: &mut Lw, lent: u32| {
        let word = m.word();
        let place = m.fx.b.abstract_place(lent);
        let reader = m.fx.b.ref_ty(word, place);
        m.fx.type_app(chain, &[reader])
    };
    let place = m.place_ty();
    let c = m.fx.erased("c", place);
    let place = m.place_ty();
    let d = m.fx.erased("d", place);
    let (word, at_c) = (m.word(), m.fx.b.abstract_place(1));
    let writer = m.fx.b.mut_ty(word, at_c);
    let w = m.fx.many("w", writer);
    let read = if same { 2 } else { 1 };
    let held = chained(&mut m, read);
    let s = m.fx.many("s", held);
    let mut blk = Blk::new(&["c", "d", "w", "s"]);
    let one = m.fx.u64_lit(1);
    blk.at_fault(true);
    m.write_to(&mut blk, Cell::Deref("w"), one);
    blk.at_fault(false);
    let tail = blk.var(&mut m, "s");
    let body = blk.finish(&mut m, tail);
    let result = chained(&mut m, read + 1);
    let f = m.func("f", &[c, d, w, s], result, body);
    m.case(f)
}

#[test]
fn a_write_under_a_reader_in_a_type_that_holds_itself_is_refused() {
    write_under_chained_reader(true).refused(Why::LendWrite);
}

#[test]
fn a_write_beside_a_reader_in_a_type_that_holds_itself_passes() {
    write_under_chained_reader(false).accepted();
}

/// `f = function (s: Wrap^depth(Ptr(u64)), r: Ref(u64, s.v^depth.deref)) -> u64
/// { _ = consume(s); <r.deref or 0> }`: the move of `s` gives away the
/// allocation `r` reads, however deep the pointer is held.
fn free_under_wrapped_reader(depth: u32, read_after: bool) -> Case {
    let mut m = Lw::new();
    let wrap = wrap(&mut m, SortClass::One);
    let wrapped = |m: &mut Lw| {
        let word = m.word();
        let mut ty = m.fx.ptr_of(word);
        for _ in 0..depth {
            ty = m.fx.type_app(wrap, &[ty]);
        }
        ty
    };
    let taken = wrapped(&mut m);
    let arg = m.fx.many("b", taken);
    let unit = m.unit();
    let consume = m.extern_fn("consume", &[arg], unit);
    let held = wrapped(&mut m);
    let s = m.fx.many("s", held);
    let mut place = m.fx.b.cell(0);
    for _ in 0..depth {
        place = m.fx.b.proj_place(place, 0, "v");
    }
    let place = m.fx.b.val_place(place);
    let word = m.word();
    let reader = m.fx.b.ref_ty(word, place);
    let r = m.fx.many("r", reader);
    let mut blk = Blk::new(&["s", "r"]);
    blk.at_fault(true);
    let given = blk.var(&mut m, "s");
    let given = m.fx.here(given);
    let call = m.fx.call(consume, &[given]);
    blk.at_fault(false);
    let unit = m.unit();
    blk.bind("_", Written::None, unit, call);
    let tail = if read_after {
        let word = m.word();
        m.read_into(&mut blk, "x", word, Cell::Deref("r"));
        blk.var(&mut m, "x")
    } else {
        m.fx.u64_lit(0)
    };
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[s, r], result, body);
    m.case(f)
}

#[test]
fn giving_away_a_pointer_in_a_type_former_nested_in_itself_under_a_reader_is_refused() {
    free_under_wrapped_reader(2, true).refused(Why::LendFree);
}

#[test]
fn giving_away_a_pointer_in_a_type_former_under_a_dead_reader_passes() {
    free_under_wrapped_reader(2, false).accepted();
}

#[test]
fn giving_away_a_pointer_held_bare_under_a_reader_is_refused() {
    free_under_wrapped_reader(0, true).refused(Why::LendFree);
}

/// `f = function (c: 0 Place, p: Ptr(u64), w: Mut(u64, <p.deref or c>)) ->
/// <Unit or Ptr(u64)> { <consume(p) or p> }`: the move of `p` frees or stores
/// its allocation, which is the caller's when `w` lends it, even with `w`
/// never used again.
fn callers_cell_given_away(same: bool, returned: bool) -> Case {
    let mut m = Lw::new();
    let word = m.word();
    let taken = m.fx.ptr_of(word);
    let arg = m.fx.many("b", taken);
    let unit = m.unit();
    let consume = m.extern_fn("consume", &[arg], unit);
    let place = m.place_ty();
    let c = m.fx.erased("c", place);
    let word = m.word();
    let ptr = m.fx.ptr_of(word);
    let p = m.fx.many("p", ptr);
    let lent = if same {
        let base = m.fx.b.cell(0);
        m.fx.b.val_place(base)
    } else {
        m.fx.b.abstract_place(1)
    };
    let word = m.word();
    let writer = m.fx.b.mut_ty(word, lent);
    let w = m.fx.many("w", writer);
    let mut blk = Blk::new(&["c", "p", "w"]);
    blk.at_fault(true);
    let given = blk.var(&mut m, "p");
    let given = m.fx.here(given);
    let (tail, result) = if returned {
        let word = m.word();
        (given, m.fx.ptr_of(word))
    } else {
        (m.fx.call(consume, &[given]), m.unit())
    };
    blk.at_fault(false);
    let body = blk.finish(&mut m, tail);
    let f = m.func("f", &[c, p, w], result, body);
    m.case(f)
}

#[test]
fn freeing_the_cell_of_a_writer_parameter_is_refused() {
    callers_cell_given_away(true, false).refused(Why::LendCaller);
}

#[test]
fn freeing_another_cell_than_that_of_a_writer_parameter_passes() {
    callers_cell_given_away(false, false).accepted();
}

#[test]
fn storing_the_cell_of_a_writer_parameter_is_refused() {
    callers_cell_given_away(true, true).refused(Why::LendCaller);
}

#[test]
fn storing_another_cell_than_that_of_a_writer_parameter_passes() {
    callers_cell_given_away(false, true).accepted();
}

// ---- an erased argument ------------------------------------------------------------------

/// `g = extern function (c: 0 Place, r: <0 or nothing> Ref(u64, c)) -> Unit`
/// and `f = function (x: u64) -> u64 { r = ref x; write x = 5; _ = g(x, r);
/// 0 }`: a reader given where the callee erases it is no runtime mention
/// (`lang.md` 4.6, "Alive").
fn reader_given_after_a_write(erased: bool) -> Case {
    let mut m = Lw::new();
    let place = m.place_ty();
    let c = m.fx.erased("c", place);
    let (word, at_c) = (m.word(), m.fx.b.abstract_place(0));
    let reader = m.fx.b.ref_ty(word, at_c);
    let r = if erased {
        m.fx.erased("r", reader)
    } else {
        m.fx.many("r", reader)
    };
    let unit = m.unit();
    let g = m.extern_fn("g", &[c, r], unit);
    let word = m.word();
    let x = m.fx.many("x", word);
    let mut blk = Blk::new(&["x"]);
    let held = m.word();
    m.ref_of(&mut blk, "r", held, Cell::Var("x"));
    let five = m.fx.u64_lit(5);
    blk.at_fault(true);
    m.write_to(&mut blk, Cell::Var("x"), five);
    blk.at_fault(false);
    let cell = Cell::Var("x").make(&mut m, &blk);
    let named = m.fx.b.place_term(cell);
    let given = blk.var(&mut m, "r");
    let call = m.fx.call(g, &[named, given]);
    let unit = m.unit();
    blk.bind("_", Written::None, unit, call);
    let tail = m.fx.u64_lit(0);
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[x], result, body);
    m.case(f)
}

#[test]
fn a_write_while_a_reader_given_later_at_runtime_lives_is_refused() {
    reader_given_after_a_write(false).refused(Why::LendWrite);
}

#[test]
fn a_reader_given_later_only_as_an_erased_argument_does_not_keep_its_cell() {
    reader_given_after_a_write(true).accepted();
}

// ---- a type stuck on a variable ------------------------------------------------------

/// `make = extern function (T: 0 Type) -> T` and `keep = extern function (T:
/// 0 Type, t: T) -> u64`: a value of any type, and a runtime use of one.
fn make_and_keep(m: &mut Lw) -> (GlobalId, GlobalId) {
    let sort = m.fx.sort();
    let t = m.fx.erased("T", sort);
    let made = m.fx.var(0);
    let make = m.extern_fn("make", &[t], made);
    let sort = m.fx.sort();
    let t = m.fx.erased("T", sort);
    let held = m.fx.var(0);
    let held = m.fx.many("t", held);
    let word = m.word();
    let keep = m.extern_fn("keep", &[t, held], word);
    (make, keep)
}

/// The hypotheses of a `match` on the `Nat` at index `at` where it stands:
/// `Eq(Nat, n, zero)` for the first branch and `Eq(Nat, n, succ(k))` for the
/// second, `k` its field.
fn nat_hypotheses(m: &mut Lw, matched: TermId, at: u32) -> TermId {
    let (nat, n_here, zero) = (m.nat(), m.fx.var(at), m.fx.ctor(m.fx.zero));
    let own = m.fx.eq_of(nat, n_here, zero);
    let own = m.fx.erased("same", own);
    let matched = m.fx.b.with_hypotheses(matched, 0, &[own]);
    let (nat, n_here, k) = (m.nat(), m.fx.var(at + 1), m.fx.var(0));
    let succ_k = m.fx.succ_of(k);
    let own = m.fx.eq_of(nat, n_here, succ_k);
    let own = m.fx.erased("same", own);
    m.fx.b.with_hypotheses(matched, 1, &[own])
}

/// `F = function (n: Nat, c: 0 Place) -> Type { match n { zero => Ref(u64,
/// c), succ(k) => F(k, c) } }`, a type that recurses on its first argument.
fn stuck_type(m: &mut Lw) -> GlobalId {
    let params = |m: &mut Lw| {
        let nat = m.nat();
        let n = m.fx.many("n", nat);
        let place = m.place_ty();
        let c = m.fx.erased("c", place);
        [n, c]
    };
    let binders = params(m);
    let sort = m.fx.sort();
    let ty = m.fx.b.pi(&binders, sort);
    let id = m.fx.declare("F", ty, None, GlobalKind::Def, true);
    // `zero` under `[n, c, same]`, `succ` under `[n, c, k, same]`.
    let (word, at_c) = (m.word(), m.fx.b.abstract_place(1));
    let zero = m.fx.b.ref_ty(word, at_c);
    let head = m.fx.b.global(id);
    let (k, c) = (m.fx.var(1), m.fx.var(2));
    let succ = m.fx.b.app(head, &[k, c]);
    let scrutinee = m.fx.var(1);
    let sort = m.fx.sort();
    let (nat, zero_ctor, succ_ctor) = (m.fx.nat, m.fx.zero, m.fx.succ);
    let matched = m.fx.b.match_on(
        scrutinee,
        nat,
        sort,
        &[(zero_ctor, zero), (succ_ctor, succ)],
    );
    let matched = nat_hypotheses(m, matched, 1);
    let binders = params(m);
    let value = m.fx.b.lam(&binders, matched);
    if let Err(error) = m.fx.b.signature.set_global_body(id, value) {
        panic!("the core said: {error}");
    }
    id
}

/// `(fix F(k: Nat) -> Type { match k { zero => Ref(u64, b1), succ(j) => F(j)
/// })(n)` under the names of `blk`: a local type function that names a cell
/// around it, not given to it.
fn local_stuck_type(m: &mut Lw, blk: &Blk) -> TermId {
    // `zero` under `[.., k, F, same]`, `succ` under `[.., k, F, j, same]`.
    let (word, b1) = (m.word(), m.fx.b.cell(blk.ix("b1") + 3));
    let zero = m.fx.b.ref_ty(word, b1);
    let (itself, j) = (m.fx.var(2), m.fx.var(1));
    let succ = m.fx.b.app(itself, &[j]);
    let scrutinee = m.fx.var(1);
    let sort = m.fx.sort();
    let (nat, zero_ctor, succ_ctor) = (m.fx.nat, m.fx.zero, m.fx.succ);
    let matched = m.fx.b.match_on(
        scrutinee,
        nat,
        sort,
        &[(zero_ctor, zero), (succ_ctor, succ)],
    );
    let matched = nat_hypotheses(m, matched, 1);
    let nat = m.nat();
    let k = m.fx.many("k", nat);
    let sort = m.fx.sort();
    let local = m.fx.b.fix("F", &[k], sort, matched, Unfold::Transparent);
    let n = blk.var(m, "n");
    m.fx.b.app(local, &[n])
}

/// `F(n, b1)` under the names of `blk`.
fn stuck_on_n(m: &mut Lw, blk: &Blk, id: GlobalId) -> TermId {
    let head = m.fx.b.global(id);
    let n = blk.var(m, "n");
    let b1 = Cell::Var("b1").make(m, blk);
    let b1 = m.fx.b.place_term(b1);
    m.fx.b.app(head, &[n, b1])
}

/// `f = function (x: u64, n: Nat) -> u64 { b1 = x; b2 = x; r: T = make(T);
/// write <cell> = 5; z: T = r; keep(T, z) }` with `T` stuck on `n`: `F(n,
/// b1)`, or with `local` the local type function around `b1`.
fn write_under_a_stuck_type(local: bool, written: &'static str) -> Case {
    let mut m = Lw::new();
    let (make, keep) = make_and_keep(&mut m);
    let stuck = stuck_type(&mut m);
    let ty = |m: &mut Lw, blk: &Blk| {
        if local {
            local_stuck_type(m, blk)
        } else {
            stuck_on_n(m, blk, stuck)
        }
    };
    let word = m.word();
    let x = m.fx.many("x", word);
    let nat = m.nat();
    let n = m.fx.many("n", nat);
    let mut blk = Blk::new(&["x", "n"]);
    for name in ["b1", "b2"] {
        let x_here = blk.var(&mut m, "x");
        let word = m.word();
        blk.bind(name, Written::None, word, x_here);
    }
    let (held, given) = (ty(&mut m, &blk), ty(&mut m, &blk));
    let made = m.fx.call(make, &[given]);
    blk.bind("r", Written::None, held, made);
    let five = m.fx.u64_lit(5);
    blk.at_fault(true);
    m.write_to(&mut blk, Cell::Var(written), five);
    blk.at_fault(false);
    let held = ty(&mut m, &blk);
    let r = blk.var(&mut m, "r");
    blk.bind("z", Written::None, held, r);
    let (held, z) = (ty(&mut m, &blk), blk.var(&mut m, "z"));
    let tail = m.fx.call(keep, &[held, z]);
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[x, n], result, body);
    m.case(f)
}

#[test]
fn a_write_of_a_cell_a_type_stuck_on_a_variable_names_is_refused() {
    write_under_a_stuck_type(false, "b1").refused(Why::LendWrite);
}

#[test]
fn a_write_of_a_cell_a_type_stuck_on_a_variable_does_not_name_passes() {
    write_under_a_stuck_type(false, "b2").accepted();
}

#[test]
fn a_write_of_a_cell_a_local_type_function_names_around_it_is_refused() {
    write_under_a_stuck_type(true, "b1").refused(Why::LendWrite);
}

#[test]
fn a_write_of_a_cell_a_local_type_function_does_not_name_passes() {
    write_under_a_stuck_type(true, "b2").accepted();
}

// ---- what is made before the call ------------------------------------------------------

/// The names `b` and `y`, each a copy of `x`.
fn copies(m: &mut Lw, blk: &mut Blk) {
    for name in ["b", "y"] {
        let x_here = blk.var(m, "x");
        let word = m.word();
        blk.bind(name, Written::None, word, x_here);
    }
}

/// `{ write <written> = 5; <last> }` under `[x, b, y]`: an argument that
/// writes a cell.
fn writing_block(m: &mut Lw, written: &'static str, last: fn(&mut Lw, &Blk) -> TermId) -> TermId {
    let mut inner = Blk::new(&["x", "b", "y"]);
    let five = m.fx.u64_lit(5);
    inner.at_fault(true);
    m.write_to(&mut inner, Cell::Var(written), five);
    inner.at_fault(false);
    let last = last(m, &inner);
    inner.finish(m, last)
}

/// `0`.
fn zero_word(m: &mut Lw, _: &Blk) -> TermId {
    m.fx.u64_lit(0)
}

/// `ref b`.
fn reader_of_b(m: &mut Lw, blk: &Blk) -> TermId {
    let cell = Cell::Var("b").make(m, blk);
    m.fx.b.lend(LendKind::Ref, cell)
}

/// `h = extern function (c: 0 Place, w: Mut(u64, c), n: u64) -> Unit` and
/// `f = function (x: u64) -> u64 { b = x; y = x; _ = h(b, mut b, { write
/// <b or y> = 5; 0 }); 0 }`: the writer made in the second argument is
/// alive while the third runs.
fn writer_made_before_a_write(written: &'static str) -> Case {
    let mut m = Lw::new();
    let place = m.place_ty();
    let c = m.fx.erased("c", place);
    let (word, at_c) = (m.word(), m.fx.b.abstract_place(0));
    let writer = m.fx.b.mut_ty(word, at_c);
    let w = m.fx.many("w", writer);
    let word = m.word();
    let n = m.fx.many("n", word);
    let unit = m.unit();
    let h = m.extern_fn("h", &[c, w, n], unit);
    let word = m.word();
    let x = m.fx.many("x", word);
    let mut blk = Blk::new(&["x"]);
    copies(&mut m, &mut blk);
    let cell = Cell::Var("b").make(&mut m, &blk);
    let named = m.fx.b.place_term(cell);
    let cell = Cell::Var("b").make(&mut m, &blk);
    let lent = m.fx.b.lend(LendKind::Mut, cell);
    let third = writing_block(&mut m, written, zero_word);
    let call = m.fx.call(h, &[named, lent, third]);
    let unit = m.unit();
    blk.bind("_", Written::None, unit, call);
    let tail = m.fx.u64_lit(0);
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[x], result, body);
    m.case(f)
}

#[test]
fn a_write_in_an_argument_of_a_cell_an_earlier_argument_lends_is_refused() {
    writer_made_before_a_write("b").refused(Why::LendAlias);
}

#[test]
fn a_write_in_an_argument_of_a_cell_no_other_argument_lends_passes() {
    writer_made_before_a_write("y").accepted();
}

/// `f = function (x: u64) -> u64 { b = x; y = x; t: (r: Ref(u64, b), n: u64)
/// = (ref b, { write <b or y> = 5; 0 }); 0 }`: the reader in the first field
/// is alive while the second runs.
fn reader_field_before_a_write(written: &'static str) -> Case {
    let mut m = Lw::new();
    let word = m.word();
    let x = m.fx.many("x", word);
    let mut blk = Blk::new(&["x"]);
    copies(&mut m, &mut blk);
    let tuple_ty = |m: &mut Lw, blk: &Blk| {
        let word = m.word();
        let cell = Cell::Var("b").make(m, blk);
        let lent = m.fx.b.ref_ty(word, cell);
        let r = m.fx.many("r", lent);
        let word = m.word();
        let n = m.fx.many("n", word);
        m.fx.b.tuple_ty(&[r, n])
    };
    let held = tuple_ty(&mut m, &blk);
    let first = reader_of_b(&mut m, &blk);
    let second = writing_block(&mut m, written, zero_word);
    let ty = tuple_ty(&mut m, &blk);
    let tuple = m.fx.b.tuple(ty, &[first, second]);
    blk.bind("t", Written::None, held, tuple);
    let tail = m.fx.u64_lit(0);
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[x], result, body);
    m.case(f)
}

#[test]
fn a_write_in_a_field_of_a_cell_an_earlier_field_lends_is_refused() {
    reader_field_before_a_write("b").refused(Why::LendAlias);
}

#[test]
fn a_write_in_a_field_of_a_cell_no_other_field_lends_passes() {
    reader_field_before_a_write("y").accepted();
}

/// `f = function (x: u64) -> u64 { b = x; y = x; a: Array(Ref(u64, b), 2) =
/// [ref b, { write <b or y> = 5; ref b }]; 0 }`: the reader in the first
/// element is alive while the second runs.
fn reader_item_before_a_write(written: &'static str) -> Case {
    let mut m = Lw::new();
    let word = m.word();
    let x = m.fx.many("x", word);
    let mut blk = Blk::new(&["x"]);
    copies(&mut m, &mut blk);
    let element = |m: &mut Lw, blk: &Blk| {
        let word = m.word();
        let cell = Cell::Var("b").make(m, blk);
        m.fx.b.ref_ty(word, cell)
    };
    let (held, two) = (element(&mut m, &blk), m.fx.b.nat_lit(2));
    let held = m.fx.b.array(held, two);
    let first = reader_of_b(&mut m, &blk);
    let second = writing_block(&mut m, written, reader_of_b);
    let ty = element(&mut m, &blk);
    let items = m.fx.b.list(ty, &[first, second]);
    blk.bind("a", Written::None, held, items);
    let tail = m.fx.u64_lit(0);
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[x], result, body);
    m.case(f)
}

#[test]
fn a_write_in_an_element_of_a_cell_an_earlier_element_lends_is_refused() {
    reader_item_before_a_write("b").refused(Why::LendAlias);
}

#[test]
fn a_write_in_an_element_of_a_cell_no_other_element_lends_passes() {
    reader_item_before_a_write("y").accepted();
}

// ---- chains of lends -----------------------------------------------------------------------

/// `f = function (c: 0 Place, w: Mut(u64, c)) -> Mut(u64, c) { s1 = mut
/// w.deref; ...; s<depth> = mut s<depth - 1>.deref; [v = read w.deref;]
/// s<depth> }`: the last writer of a chain is the caller's cell, lent on.
fn chain_returned(depth: usize, read_root: bool) -> Case {
    let mut m = Lw::new();
    let place = m.place_ty();
    let c = m.fx.erased("c", place);
    let (word, at_c) = (m.word(), m.fx.b.abstract_place(0));
    let writer = m.fx.b.mut_ty(word, at_c);
    let w = m.fx.many("w", writer);
    let mut blk = Blk::new(&["c", "w"]);
    let mut last = "w";
    for name in ["s1", "s2", "s3"].into_iter().take(depth) {
        let held = m.word();
        m.mut_of(&mut blk, name, held, Cell::Deref(last));
        last = name;
    }
    if read_root {
        let word = m.word();
        blk.at_fault(true);
        m.read_into(&mut blk, "v", word, Cell::Deref("w"));
        blk.at_fault(false);
    }
    let tail = blk.var(&mut m, last);
    let body = blk.finish(&mut m, tail);
    let (word, at_c) = (m.word(), m.fx.b.abstract_place(1));
    let result = m.fx.b.mut_ty(word, at_c);
    let f = m.func("f", &[c, w], result, body);
    m.case(f)
}

#[test]
fn a_chain_of_two_and_three_writers_lent_on_is_returned() {
    chain_returned(2, false).accepted();
    chain_returned(3, false).accepted();
}

#[test]
fn a_read_of_the_root_while_a_chain_of_writers_lives_is_refused() {
    chain_returned(2, true).refused(Why::LendRead);
    chain_returned(3, true).refused(Why::LendRead);
}

/// `f = function (c: 0 Place, w: Mut(u64, c)) -> u64 { s1 = mut w.deref; s2
/// = mut s1.deref; s3 = mut s2.deref; [u = read <read>.deref;] write
/// s3.deref = 1; v = read s2.deref; v = read s1.deref; v = read w.deref; v
/// }`: each writer of the chain is used again once the next one is dead.
fn chain_of_three(read: Option<&'static str>) -> Case {
    let mut m = Lw::new();
    let place = m.place_ty();
    let c = m.fx.erased("c", place);
    let (word, at_c) = (m.word(), m.fx.b.abstract_place(0));
    let writer = m.fx.b.mut_ty(word, at_c);
    let w = m.fx.many("w", writer);
    let mut blk = Blk::new(&["c", "w"]);
    let mut last = "w";
    for name in ["s1", "s2", "s3"] {
        let held = m.word();
        m.mut_of(&mut blk, name, held, Cell::Deref(last));
        last = name;
    }
    if let Some(read) = read {
        let word = m.word();
        blk.at_fault(true);
        m.read_into(&mut blk, "u", word, Cell::Deref(read));
        blk.at_fault(false);
    }
    let one = m.fx.u64_lit(1);
    m.write_to(&mut blk, Cell::Deref("s3"), one);
    for name in ["s2", "s1", "w"] {
        let word = m.word();
        m.read_into(&mut blk, "v", word, Cell::Deref(name));
    }
    let tail = blk.var(&mut m, "v");
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[c, w], result, body);
    m.case(f)
}

#[test]
fn a_read_through_any_writer_of_a_chain_of_three_while_the_last_lives_is_refused() {
    for read in ["s2", "s1", "w"] {
        chain_of_three(Some(read)).refused(Why::LendRead);
    }
}

#[test]
fn a_chain_of_three_writers_used_in_turn_passes() {
    chain_of_three(None).accepted();
}

// ---- a parameter lent on from another --------------------------------------------------

/// `give = extern function (d: 0 Place, v: Mut(u64, d)) -> Unit` and `f =
/// function (c: 0 Place, w: Mut(u64, c), s: Mut(u64, w.deref)) -> Unit {
/// [write w.deref = 2;] _ = give(w.deref, s); write w.deref = 3; unit }`:
/// `s` is lent on from `w`, so passing it goes through `w`, and `w` is not
/// used while `s` lives.
fn parameter_lent_on(write_first: bool) -> Case {
    let mut m = Lw::new();
    let place = m.place_ty();
    let d = m.fx.erased("d", place);
    let (word, at_d) = (m.word(), m.fx.b.abstract_place(0));
    let writer = m.fx.b.mut_ty(word, at_d);
    let v = m.fx.many("v", writer);
    let unit = m.unit();
    let give = m.extern_fn("give", &[d, v], unit);
    let place = m.place_ty();
    let c = m.fx.erased("c", place);
    let (word, at_c) = (m.word(), m.fx.b.abstract_place(0));
    let writer = m.fx.b.mut_ty(word, at_c);
    let w = m.fx.many("w", writer);
    let (word, at_w) = (m.word(), m.fx.b.cell(0));
    let behind = m.fx.b.val_place(at_w);
    let writer = m.fx.b.mut_ty(word, behind);
    let s = m.fx.many("s", writer);
    let mut blk = Blk::new(&["c", "w", "s"]);
    if write_first {
        let two = m.fx.u64_lit(2);
        blk.at_fault(true);
        m.write_to(&mut blk, Cell::Deref("w"), two);
        blk.at_fault(false);
    }
    let cell = Cell::Deref("w").make(&mut m, &blk);
    let named = m.fx.b.place_term(cell);
    let given = blk.var(&mut m, "s");
    let call = m.fx.call(give, &[named, given]);
    let unit = m.unit();
    blk.bind("_", Written::None, unit, call);
    let three = m.fx.u64_lit(3);
    m.write_to(&mut blk, Cell::Deref("w"), three);
    let tail = m.unit_value();
    let body = blk.finish(&mut m, tail);
    let result = m.unit();
    let f = m.func("f", &[c, w, s], result, body);
    m.case(f)
}

#[test]
fn a_write_of_a_writer_parameter_while_one_lent_on_from_it_lives_is_refused() {
    parameter_lent_on(true).refused(Why::LendWrite);
}

#[test]
fn a_writer_parameter_lent_on_from_another_passed_then_the_other_written_passes() {
    parameter_lent_on(false).accepted();
}

// ---- a parameter that lends into itself --------------------------------------------------

/// `Held = type { Held(p: <u64 or Ptr(u64)>, r: Ref(u64, <p or p.deref>)) }`,
/// `keep = extern function (x: Held) -> Unit` and `f = function (x: Held) ->
/// Unit { keep(x) }`: a parameter is moved in, so it lends no field of its
/// own held inline (`lang.md` 4.6, "A lend into the same value").
fn parameter_lending_into_itself(inline: bool) -> Case {
    let mut m = Lw::new();
    let held = m.fx.b.declare_type("Held", &[], &[]);
    let word = m.word();
    let first_ty = if inline { word } else { m.fx.ptr_of(word) };
    let first = m.fx.many("p", first_ty);
    let (word, base) = (m.word(), m.fx.b.cell(0));
    let named = if inline { base } else { m.fx.b.val_place(base) };
    let lent = m.fx.b.ref_ty(word, named);
    let second = m.fx.many("r", lent);
    m.fx.b.declare_ctor(held, "Held", &[first, second], &[]);
    let ty = m.fx.b.type_con(held);
    let keep = keep_of(&mut m, ty);
    let ty = m.fx.b.type_con(held);
    let x = m.fx.many("x", ty);
    let given = m.fx.var(0);
    let body = m.fx.call(keep, &[given]);
    let body = m.fx.here(body);
    let result = m.unit();
    let f = m.func("f", &[x], result, body);
    m.case(f)
}

#[test]
fn a_parameter_that_lends_a_field_of_its_own_held_inline_is_refused() {
    parameter_lending_into_itself(true).refused(Why::LendScope);
}

#[test]
fn a_parameter_that_lends_what_its_own_pointer_points_to_passes() {
    parameter_lending_into_itself(false).accepted();
}

// ---- a pointer that names its allocation ----------------------------------------------------

/// `Ptr = extern function (T: Type, id: 0 Nat, whole: 0 Nat, a: 0 Place) ->
/// 1 Type` as the builtin pointer, one that names its allocation `a`.
fn allocation_pointer(m: &mut Lw) -> GlobalId {
    let sort = m.fx.sort();
    let t = m.fx.erased("T", sort);
    let nat = m.nat();
    let id = m.fx.erased("id", nat);
    let nat = m.nat();
    let whole = m.fx.erased("whole", nat);
    let place = m.place_ty();
    let a = m.fx.erased("a", place);
    let one = m.fx.b.sort_of(SortClass::One);
    let ty = m.fx.b.pi(&[t, id, whole, a], one);
    let ptr = m.fx.declare("Ptr", ty, None, GlobalKind::Extern, false);
    m.fx.b.signature.builtins_mut().ptr = Some(ptr);
    ptr
}

/// `Ptr(u64, 0, 0, a)` with `a` the term given.
fn pointer_into(m: &mut Lw, ptr: GlobalId, allocation: TermId) -> TermId {
    let (word, zero, other_zero) = (m.word(), m.fx.b.nat_lit(0), m.fx.b.nat_lit(0));
    m.fx.call(ptr, &[word, zero, other_zero, allocation])
}

/// `Box(a: 0 Place)` of class `1` with one field `p: Ptr(u64, 0, 0, a)`,
/// the pointer the one that names its allocation.
fn box_of_an_allocation(m: &mut Lw) -> TypeConId {
    let ptr = allocation_pointer(m);
    let place = m.place_ty();
    let a = m.fx.erased("a", place);
    let boxed = m.fx.b.declare_type_of("Box", &[a], &[], Some(Class::One));
    let a_here = m.fx.var(0);
    let pointer = pointer_into(m, ptr, a_here);
    let p = m.fx.many("p", pointer);
    m.fx.b.declare_ctor(boxed, "Box", &[p], &[]);
    boxed
}

/// `drop_box = extern function (a: 0 Place, q: Box(a)) -> Unit` and `f =
/// function (a: 0 Place, s: Box(a), r: Ref(u64, a)) -> u64 { [v = read
/// r.deref;] _ = drop_box(a, s); [v = read r.deref;] v }`: moving `s` gives
/// its allocation `a` away, which `r` reads.
fn box_moved(read_after: bool) -> Case {
    let mut m = Lw::new();
    let boxed = box_of_an_allocation(&mut m);
    let box_params = |m: &mut Lw, name: &str| {
        let place = m.place_ty();
        let a = m.fx.erased("a", place);
        let a_here = m.fx.var(0);
        let ty = m.fx.type_app(boxed, &[a_here]);
        [a, m.fx.many(name, ty)]
    };
    let params = box_params(&mut m, "q");
    let unit = m.unit();
    let drop = m.extern_fn("drop_box", &params, unit);
    let [a, s] = box_params(&mut m, "s");
    let (word, at_a) = (m.word(), m.fx.b.abstract_place(1));
    let reader = m.fx.b.ref_ty(word, at_a);
    let r = m.fx.many("r", reader);
    let mut blk = Blk::new(&["a", "s", "r"]);
    if !read_after {
        let word = m.word();
        m.read_into(&mut blk, "v", word, Cell::Deref("r"));
    }
    let a_here = blk.var(&mut m, "a");
    let given = blk.var(&mut m, "s");
    let given = m.fx.here(given);
    let call = m.fx.call(drop, &[a_here, given]);
    let unit = m.unit();
    blk.bind("_", Written::None, unit, call);
    if read_after {
        let word = m.word();
        m.read_into(&mut blk, "v", word, Cell::Deref("r"));
    }
    let tail = blk.var(&mut m, "v");
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[a, s, r], result, body);
    m.case(f)
}

#[test]
fn moving_a_record_whose_pointer_names_an_allocation_a_live_reader_reads_is_refused() {
    box_moved(true).refused(Why::LendFree);
}

#[test]
fn moving_a_record_whose_pointer_names_an_allocation_after_its_reader_passes() {
    box_moved(false).accepted();
}

/// `View(a: 0 Place)` of class `*` with one field `p: Ptr(u64, 0, 0, a)`,
/// with a pointer that names its allocation and is copied freely.
fn view_of_an_allocation(m: &mut Lw) -> TypeConId {
    let sort = m.fx.sort();
    let t = m.fx.erased("T", sort);
    let nat = m.nat();
    let id = m.fx.erased("id", nat);
    let nat = m.nat();
    let whole = m.fx.erased("whole", nat);
    let place = m.place_ty();
    let a = m.fx.erased("a", place);
    let many = m.fx.b.sort_of(SortClass::Many);
    let ty = m.fx.b.pi(&[t, id, whole, a], many);
    let ptr = m.fx.declare("Ptr", ty, None, GlobalKind::Extern, false);
    m.fx.b.signature.builtins_mut().ptr = Some(ptr);
    let place = m.place_ty();
    let a = m.fx.erased("a", place);
    let view = m.fx.b.declare_type_of("View", &[a], &[], Some(Class::Many));
    let a_here = m.fx.var(0);
    let pointer = pointer_into(m, ptr, a_here);
    let p = m.fx.many("p", pointer);
    m.fx.b.declare_ctor(view, "View", &[p], &[]);
    view
}

/// `f = function (a: 0 Place, b: 0 Place, s: View(a), w: Mut(u64, <a or
/// b>)) -> u64 { r = ref s.p.deref; _ = write w.deref = 1; v = read r.deref;
/// v }`: the cell behind `s.p` is the allocation `a` its type names,
/// whatever path reaches the pointer, so a writer of `a` writes what `r`
/// reads.
fn write_beside_a_pointee(same: bool) -> Case {
    let mut m = Lw::new();
    let boxed = view_of_an_allocation(&mut m);
    let place = m.place_ty();
    let a = m.fx.erased("a", place);
    let place = m.place_ty();
    let b = m.fx.erased("b", place);
    let a_here = m.fx.var(1);
    let ty = m.fx.type_app(boxed, &[a_here]);
    let s = m.fx.many("s", ty);
    let (word, lent) = (m.word(), m.fx.b.abstract_place(if same { 2 } else { 1 }));
    let writer = m.fx.b.mut_ty(word, lent);
    let w = m.fx.many("w", writer);
    let mut blk = Blk::new(&["a", "b", "s", "w"]);
    let pointee = |m: &mut Lw, blk: &Blk| {
        let s_cell = m.fx.b.cell(blk.ix("s"));
        let field = m.fx.b.proj_place(s_cell, 0, "p");
        m.fx.b.val_place(field)
    };
    let named = pointee(&mut m, &blk);
    let word = m.word();
    let ty = m.fx.b.ref_ty(word, named);
    let named = pointee(&mut m, &blk);
    let value = m.fx.b.lend(LendKind::Ref, named);
    blk.bind("r", Written::None, ty, value);
    let one = m.fx.u64_lit(1);
    blk.at_fault(true);
    m.write_to(&mut blk, Cell::Deref("w"), one);
    blk.at_fault(false);
    let word = m.word();
    m.read_into(&mut blk, "v", word, Cell::Deref("r"));
    let tail = blk.var(&mut m, "v");
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[a, b, s, w], result, body);
    m.case(f)
}

#[test]
fn a_write_of_the_allocation_a_live_reader_of_a_pointee_reads_is_refused() {
    write_beside_a_pointee(true).refused(Why::LendWrite);
}

#[test]
fn a_write_of_another_place_beside_a_live_reader_of_a_pointee_passes() {
    write_beside_a_pointee(false).accepted();
}

/// `G = function (n: Nat, a: 0 Place) -> 1 Type { match n { zero => Ptr(u64,
/// 0, 0, a), succ(k) => G(k, a) } }`, a type that recurses on its first
/// argument and holds a pointer into `a`.
fn stuck_pointer_type(m: &mut Lw, ptr: GlobalId) -> GlobalId {
    let params = |m: &mut Lw| {
        let nat = m.nat();
        let n = m.fx.many("n", nat);
        let place = m.place_ty();
        let a = m.fx.erased("a", place);
        [n, a]
    };
    let binders = params(m);
    let one = m.fx.b.sort_of(SortClass::One);
    let ty = m.fx.b.pi(&binders, one);
    let id = m.fx.declare("G", ty, None, GlobalKind::Def, true);
    // `zero` under `[n, a, same]`, `succ` under `[n, a, k, same]`.
    let a_here = m.fx.var(1);
    let zero = pointer_into(m, ptr, a_here);
    let head = m.fx.b.global(id);
    let (k, a_here) = (m.fx.var(1), m.fx.var(2));
    let succ = m.fx.b.app(head, &[k, a_here]);
    let scrutinee = m.fx.var(1);
    let one = m.fx.b.sort_of(SortClass::One);
    let (nat, zero_ctor, succ_ctor) = (m.fx.nat, m.fx.zero, m.fx.succ);
    let matched =
        m.fx.b
            .match_on(scrutinee, nat, one, &[(zero_ctor, zero), (succ_ctor, succ)]);
    let matched = nat_hypotheses(m, matched, 1);
    let binders = params(m);
    let value = m.fx.b.lam(&binders, matched);
    if let Err(error) = m.fx.b.signature.set_global_body(id, value) {
        panic!("the core said: {error}");
    }
    id
}

/// `drop_g = extern function (n: Nat, a: 0 Place, q: G(n, a)) -> Unit` and
/// `f = function (n: Nat, a: 0 Place, b: 0 Place, s: G(n, a), r: Ref(u64, <a
/// or b>)) -> u64 { _ = drop_g(n, a, s); v = read r.deref; v }`: a type stuck
/// on `n` may hold a pointer into `a`, so moving `s` gives `a` away.
fn stuck_pointer_moved(reads_a: bool) -> Case {
    let mut m = Lw::new();
    let ptr = allocation_pointer(&mut m);
    let stuck = stuck_pointer_type(&mut m, ptr);
    let params = |m: &mut Lw, name: &str| {
        let nat = m.nat();
        let n = m.fx.many("n", nat);
        let place = m.place_ty();
        let a = m.fx.erased("a", place);
        let head = m.fx.b.global(stuck);
        let (n_here, a_here) = (m.fx.var(1), m.fx.var(0));
        let ty = m.fx.b.app(head, &[n_here, a_here]);
        [n, a, m.fx.many(name, ty)]
    };
    let binders = params(&mut m, "q");
    let unit = m.unit();
    let drop = m.extern_fn("drop_g", &binders, unit);
    let [n, a, s] = params(&mut m, "s");
    let place = m.place_ty();
    let b = m.fx.erased("b", place);
    // `r` under `[n, a, s, b]`.
    let (word, read) = (m.word(), m.fx.b.abstract_place(if reads_a { 2 } else { 0 }));
    let reader = m.fx.b.ref_ty(word, read);
    let r = m.fx.many("r", reader);
    let mut blk = Blk::new(&["n", "a", "s", "b", "r"]);
    let args = [
        blk.var(&mut m, "n"),
        blk.var(&mut m, "a"),
        blk.var(&mut m, "s"),
    ];
    let given = m.fx.here(args[2]);
    let call = m.fx.call(drop, &[args[0], args[1], given]);
    let unit = m.unit();
    blk.bind("_", Written::None, unit, call);
    let word = m.word();
    m.read_into(&mut blk, "v", word, Cell::Deref("r"));
    let tail = blk.var(&mut m, "v");
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[n, a, s, b, r], result, body);
    m.case(f)
}

#[test]
fn moving_a_value_of_a_type_stuck_on_a_variable_that_may_point_into_a_read_cell_is_refused() {
    stuck_pointer_moved(true).refused(Why::LendFree);
}

#[test]
fn moving_a_value_of_a_type_stuck_on_a_variable_beside_a_reader_of_another_cell_passes() {
    stuck_pointer_moved(false).accepted();
}

// ---- a tail call ---------------------------------------------------------------------------

/// `f = function (c: 0 Place, r: Ref(u64, c), n: Count) -> u64 { y = read
/// r.deref; match n { stop => y, more(k) => f(<y or c>, <ref y or r>, k) }
/// }`: a tail call of the function itself reuses its frame, where `y` lives.
fn lend_to_a_tail_call(local: bool) -> Case {
    let mut m = Lw::new();
    let count = crate::fixture::count(&mut m.fx);
    let params = |m: &mut Lw| {
        let place = m.place_ty();
        let c = m.fx.erased("c", place);
        let (word, at_c) = (m.word(), m.fx.b.abstract_place(0));
        let reader = m.fx.b.ref_ty(word, at_c);
        let r = m.fx.many("r", reader);
        let ty = m.fx.b.type_con(count.ty);
        let n = m.fx.many("n", ty);
        [c, r, n]
    };
    let binders = params(&mut m);
    let word = m.word();
    let ty = m.fx.b.pi(&binders, word);
    let f = m.fx.declare("f", ty, None, GlobalKind::Def, false);
    let mut blk = Blk::new(&["c", "r", "n"]);
    let word = m.word();
    m.read_into(&mut blk, "y", word, Cell::Deref("r"));
    // `stop` under `[c, r, n, y, same]`, `more` under `[c, r, n, y, k,
    // same]`.
    let kept = m.fx.var(1);
    let (named, lent) = if local {
        let y = m.fx.b.cell(2);
        let named = m.fx.b.place_term(y);
        let y = m.fx.b.cell(2);
        let lent = m.fx.b.lend(LendKind::Ref, y);
        (named, m.fx.here(lent))
    } else {
        (m.fx.var(5), m.fx.var(4))
    };
    let k = m.fx.var(1);
    let again = m.fx.call(f, &[named, lent, k]);
    let scrutinee = m.fx.var(1);
    let word = m.word();
    let matched = m.fx.b.match_on(
        scrutinee,
        count.ty,
        word,
        &[(count.stop, kept), (count.more, again)],
    );
    let matched = crate::fixture::count_hypotheses(&mut m.fx, &count, matched, 1);
    let body = blk.finish(&mut m, matched);
    let binders = params(&mut m);
    let value = m.fx.b.lam(&binders, body);
    if let Err(error) = m.fx.b.signature.set_global_body(f, value) {
        panic!("the core said: {error}");
    }
    m.case(f)
}

#[test]
fn a_lend_of_a_local_passed_to_a_tail_call_of_the_function_itself_is_refused() {
    lend_to_a_tail_call(true).refused(Why::LendScope);
}

#[test]
fn a_lend_the_caller_holds_passed_to_a_tail_call_of_the_function_itself_passes() {
    lend_to_a_tail_call(false).accepted();
}

/// `f = function (c: 0 Place, r: Ref(u64, c), n: Count) -> u64 { y = read
/// r.deref; loop (i: u64 = 0) { match n { stop => y, more(k) => f(<y or c>,
/// <ref y or r>, k) } } }`: the loop ends the body, so a call in tail
/// position of its body is a tail call of the function too (`lang.md` 2.14).
fn lend_to_a_tail_call_in_a_loop(local: bool) -> Case {
    let mut m = Lw::new();
    let count = crate::fixture::count(&mut m.fx);
    let params = |m: &mut Lw| {
        let place = m.place_ty();
        let c = m.fx.erased("c", place);
        let (word, at_c) = (m.word(), m.fx.b.abstract_place(0));
        let reader = m.fx.b.ref_ty(word, at_c);
        let r = m.fx.many("r", reader);
        let ty = m.fx.b.type_con(count.ty);
        let n = m.fx.many("n", ty);
        [c, r, n]
    };
    let binders = params(&mut m);
    let word = m.word();
    let ty = m.fx.b.pi(&binders, word);
    let f = m.fx.declare("f", ty, None, GlobalKind::Def, false);
    let mut blk = Blk::new(&["c", "r", "n"]);
    let word = m.word();
    m.read_into(&mut blk, "y", word, Cell::Deref("r"));
    // `stop` under `[c, r, n, y, i, loop, same]`, `more` under `[c, r, n,
    // y, i, loop, k, same]`.
    let kept = m.fx.var(3);
    let (named, lent) = if local {
        let y = m.fx.b.cell(4);
        let named = m.fx.b.place_term(y);
        let y = m.fx.b.cell(4);
        let lent = m.fx.b.lend(LendKind::Ref, y);
        (named, m.fx.here(lent))
    } else {
        (m.fx.var(7), m.fx.var(6))
    };
    let k = m.fx.var(1);
    let again = m.fx.call(f, &[named, lent, k]);
    // Under `[c, r, n, y, i, loop]`.
    let scrutinee = m.fx.var(3);
    let word = m.word();
    let matched = m.fx.b.match_on(
        scrutinee,
        count.ty,
        word,
        &[(count.stop, kept), (count.more, again)],
    );
    let matched = crate::fixture::count_hypotheses(&mut m.fx, &count, matched, 3);
    let word = m.word();
    let i = m.fx.many("i", word);
    let word = m.word();
    let looped =
        m.fx.loop_fix("loop", &[i], word, matched, Unfold::Transparent);
    // Under `[c, r, n, y]`.
    let first = m.fx.u64_lit(0);
    let run = m.fx.b.app(looped, &[first]);
    let body = blk.finish(&mut m, run);
    let binders = params(&mut m);
    let value = m.fx.b.lam(&binders, body);
    if let Err(error) = m.fx.b.signature.set_global_body(f, value) {
        panic!("the core said: {error}");
    }
    m.case(f)
}

#[test]
fn a_lend_of_a_local_passed_to_a_tail_call_in_a_loop_that_ends_the_body_is_refused() {
    lend_to_a_tail_call_in_a_loop(true).refused(Why::LendScope);
}

#[test]
fn a_lend_the_caller_holds_passed_to_a_tail_call_in_a_loop_passes() {
    lend_to_a_tail_call_in_a_loop(false).accepted();
}

// ---- a type that holds itself at new arguments ----------------------------------------

/// `Nest(T: * Type) = * type { Nest(v: T, next: Nest(Wrap(T))) }`: each
/// opening holds the type again at a new argument.
fn nest(m: &mut Lw, wrap: TypeConId) -> TypeConId {
    let sort = m.fx.b.sort_of(SortClass::Many);
    let t = m.fx.erased("T", sort);
    let nest = m.fx.b.declare_type_of("Nest", &[t], &[], Some(Class::Many));
    let held = m.fx.var(0);
    let v = m.fx.many("v", held);
    let t_here = m.fx.var(1);
    let wrapped = m.fx.type_app(wrap, &[t_here]);
    let next_ty = m.fx.type_app(nest, &[wrapped]);
    let next = m.fx.many("next", next_ty);
    let _ = m.fx.b.declare_ctor(nest, "Nest", &[v, next], &[]);
    nest
}

/// `f = function (c: 0 Place, d: 0 Place, w: Mut(u64, c), s: Nest(Ref(u64,
/// <c or d>))) -> Nest(Ref(u64, <c or d>)) { _ = write w.deref = 1; s }`: the
/// walk of the fields ends, and still cites what the arguments name.
fn write_under_a_nest(same: bool) -> Case {
    let mut m = Lw::new();
    let wrap = wrap(&mut m, SortClass::Many);
    let nest = nest(&mut m, wrap);
    let nested = |m: &mut Lw, lent: u32| {
        let word = m.word();
        let place = m.fx.b.abstract_place(lent);
        let reader = m.fx.b.ref_ty(word, place);
        m.fx.type_app(nest, &[reader])
    };
    let place = m.place_ty();
    let c = m.fx.erased("c", place);
    let place = m.place_ty();
    let d = m.fx.erased("d", place);
    let (word, at_c) = (m.word(), m.fx.b.abstract_place(1));
    let writer = m.fx.b.mut_ty(word, at_c);
    let w = m.fx.many("w", writer);
    let read = if same { 2 } else { 1 };
    let held = nested(&mut m, read);
    let s = m.fx.many("s", held);
    let mut blk = Blk::new(&["c", "d", "w", "s"]);
    let one = m.fx.u64_lit(1);
    blk.at_fault(true);
    m.write_to(&mut blk, Cell::Deref("w"), one);
    blk.at_fault(false);
    let tail = blk.var(&mut m, "s");
    let body = blk.finish(&mut m, tail);
    let result = nested(&mut m, read + 1);
    let f = m.func("f", &[c, d, w, s], result, body);
    m.case(f)
}

#[test]
fn a_write_under_a_reader_in_a_type_that_holds_itself_at_new_arguments_is_refused() {
    write_under_a_nest(true).refused(Why::LendWrite);
}

#[test]
fn a_write_beside_a_type_that_holds_itself_at_new_arguments_passes() {
    write_under_a_nest(false).accepted();
}

/// `Grow(T: 1 Type) = 1 type { stop; more(p: Ptr(T), next: Grow(Wrap(T))) }`,
/// `consume = extern function (g: Grow(u64)) -> Unit` and `f = function (x:
/// u64, s: Grow(u64)) -> u64 { r = ref x; _ = consume(s); v = read r.deref; v
/// }`: what a move of `s` gives away is read to an end, and none of it is `x`.
#[test]
fn moving_a_type_that_holds_itself_at_new_arguments_gives_away_its_allocations_only() {
    let mut m = Lw::new();
    let wrap = wrap(&mut m, SortClass::One);
    let one = m.fx.b.sort_of(SortClass::One);
    let t = m.fx.erased("T", one);
    let grow = m.fx.b.declare_type_of("Grow", &[t], &[], Some(Class::One));
    let _ = m.fx.b.declare_ctor(grow, "stop", &[], &[]);
    let held = m.fx.var(0);
    let pointer = m.fx.ptr_of(held);
    let p = m.fx.many("p", pointer);
    let t_here = m.fx.var(1);
    let wrapped = m.fx.type_app(wrap, &[t_here]);
    let next_ty = m.fx.type_app(grow, &[wrapped]);
    let next = m.fx.many("next", next_ty);
    let _ = m.fx.b.declare_ctor(grow, "more", &[p, next], &[]);
    let word = m.word();
    let ty = m.fx.type_app(grow, &[word]);
    let g = m.fx.many("g", ty);
    let unit = m.unit();
    let consume = m.extern_fn("consume", &[g], unit);
    let word = m.word();
    let x = m.fx.many("x", word);
    let word = m.word();
    let ty = m.fx.type_app(grow, &[word]);
    let s = m.fx.many("s", ty);
    let mut blk = Blk::new(&["x", "s"]);
    let held = m.word();
    m.ref_of(&mut blk, "r", held, Cell::Var("x"));
    let given = blk.var(&mut m, "s");
    let call = m.fx.call(consume, &[given]);
    let unit = m.unit();
    blk.bind("_", Written::None, unit, call);
    let word = m.word();
    m.read_into(&mut blk, "v", word, Cell::Deref("r"));
    let tail = blk.var(&mut m, "v");
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[x, s], result, body);
    m.case(f).accepted();
}
