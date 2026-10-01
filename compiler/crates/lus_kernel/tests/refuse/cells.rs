//! Cells, places, lends and arrays: the typing of each memory term, the twin
//! map's rule for a twin keyed by an index, and the counts of a lend, a read
//! and a write (`lang.md` 2.10, 4.6).
//!
//! Each case is built twice, once with the rule broken and once kept.

use lus_core::ids::{Class, GlobalId, TermId, TypeConId};
use lus_core::signature::GlobalKind;
use lus_core::term::{Binder, LendKind, PiClass, Place, SortClass, Written};
use lus_kernel::Why;

use crate::fixture::{Case, Fx};
use crate::lends::{Blk, Cell, Lw};
use lus_core::testing::Arm;

/// The fixture with the declarations of the prelude and `memory.lus` that the
/// memory terms are read against.
pub(crate) struct Mem {
    pub(crate) fx: Fx,
    pub(crate) uninit: lus_core::ids::CtorId,
    pub(crate) content: TypeConId,
    pub(crate) list: TypeConId,
    pub(crate) not: GlobalId,
    pub(crate) nat_of: GlobalId,
    pub(crate) unit_ty: TypeConId,
}

impl Mem {
    pub(crate) fn new() -> Mem {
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

        // replicate: function (T: Type, count: Nat, item: T) -> List(T)
        let sort = fx.sort();
        let t = fx.b.implicit(lus_core::ids::Mark::Erased, "T", sort);
        let nat = fx.nat_ty();
        let count = fx.many("count", nat);
        let item_ty = fx.var(1);
        let item = fx.many("item", item_ty);
        let list_head = fx.b.type_con(list);
        let elem = fx.var(2);
        let result = fx.b.app(list_head, &[elem]);
        let replicate_ty = fx.b.pi(&[t, count, item], result);
        let replicate = fx.declare("replicate", replicate_ty, None, GlobalKind::Extern, false);

        // nat: function (x: u64) -> Nat, which reads a `u64` as a `Nat`.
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
        builtins.replicate = Some(replicate);
        let (Some(init), Some(uninit), Some(unit_ty)) =
            (builtins.init, builtins.uninit, builtins.unit)
        else {
            panic!("the fixture has Content and Unit");
        };
        let content = match fx.b.signature.ctor(init) {
            Some(decl) => decl.type_con,
            None => panic!("the fixture has .Init"),
        };
        fx.b.signature.builtins_mut().content = Some(content);
        Mem {
            fx,
            uninit,
            content,
            list,
            not,
            nat_of,
            unit_ty,
        }
    }

    pub(crate) fn word(&mut self) -> TermId {
        self.fx.u64_ty()
    }

    pub(crate) fn nat(&mut self) -> TermId {
        self.fx.nat_ty()
    }

    pub(crate) fn unit(&mut self) -> TermId {
        self.fx.b.type_con(self.unit_ty)
    }

    pub(crate) fn place_ty(&mut self) -> TermId {
        let place = self.fx.b.signature.builtins().place;
        match place {
            Some(place) => self.fx.b.global(place),
            None => panic!("the world has Place"),
        }
    }

    /// `Content(elem)`.
    pub(crate) fn content_of(&mut self, elem: TermId) -> TermId {
        self.fx.type_app(self.content, &[elem])
    }

    /// `.Uninit` at `Content(elem)`.
    pub(crate) fn uninit_of(&mut self, elem: TermId) -> TermId {
        self.fx.ctor_app(self.uninit, &[elem])
    }

    /// `List(elem)`.
    pub(crate) fn list_of(&mut self, elem: TermId) -> TermId {
        self.fx.type_app(self.list, &[elem])
    }

    /// `nat(word)`: the `u64` `word` read as a `Nat`.
    pub(crate) fn count(&mut self, word: TermId) -> TermId {
        self.fx.call(self.nat_of, &[word])
    }

    /// `Lt(nat(word), len)`: the bound of an index that runs.
    pub(crate) fn below(&mut self, word: TermId, len: TermId) -> TermId {
        let counted = self.count(word);
        self.fx.lt_of(counted, len)
    }

    /// `Not(fact)`.
    pub(crate) fn not_of(&mut self, fact: TermId) -> TermId {
        self.fx.call(self.not, &[fact])
    }

    /// The `unit` value of `Unit`.
    pub(crate) fn unit_value(&mut self) -> TermId {
        self.fx.ctor(self.fx.unit)
    }

    /// The name `name = function (params) -> result { body }`, run or erased
    /// as `erased` says.
    pub(crate) fn func(
        &mut self,
        name: &str,
        params: &[Binder],
        result: TermId,
        body: TermId,
        erased: bool,
    ) -> GlobalId {
        let ty = self.fx.b.pi(params, result);
        let value = self.fx.b.lam(params, body);
        self.fx.define(name, ty, value, erased)
    }

    /// The case, with the answers of a checker that is right about it.
    pub(crate) fn case(self, global: GlobalId) -> Case {
        let info = self.fx.info();
        self.fx.case(info, global)
    }
}

/// A refusal in the case's global for `why`, wherever the kernel stands: a
/// mismatch of the type of a function, or a binder that is never used, is
/// found at the function and not at a term inside it.
pub(crate) trait RefusedIn {
    fn refused_in(&self, why: Why);

    /// The terms are typed, and the rule of lends is the only one broken: a
    /// lend of a parameter held by value leaves the frame that holds the
    /// parameter (`lang.md` 4.6, "Alive").
    fn left_the_frame(&self);
}

impl RefusedIn for Case {
    fn refused_in(&self, why: Why) {
        match self.fx.run(&self.info) {
            Ok(()) => panic!("the kernel said yes, and should refuse with {why:?}"),
            Err(refusals) => assert!(
                refusals
                    .iter()
                    .any(|refusal| refusal.global == self.global && refusal.why == why),
                "the kernel should refuse with {why:?}, and said {refusals:?}"
            ),
        }
    }

    fn left_the_frame(&self) {
        match self.fx.run(&self.info) {
            Ok(()) => panic!("the kernel said yes, and should refuse with LendScope"),
            Err(refusals) => {
                assert!(
                    !refusals.is_empty()
                        && refusals.iter().all(|refusal| refusal.global == self.global
                            && refusal.why == Why::LendScope),
                    "the kernel should refuse with LendScope alone, and said {refusals:?}"
                )
            }
        }
    }
}

/// `Type`, at a level of its own: the result of a function that builds a type.
fn ty(m: &mut Mem) -> TermId {
    m.fx.sort()
}

// ---- Array -------------------------------------------------------------------------------

/// `A: 1 Type = Array(u64, 3)`, with the length a `u64` against a `Nat`.
fn array_length(broken: bool) -> Case {
    let mut m = Mem::new();
    let word = m.word();
    let len = if broken { m.fx.u64_lit(3) } else { m.fx.lit(3) };
    let len = m.fx.here(len);
    let array = m.fx.b.array(word, len);
    let sort = m.fx.b.sort_of(SortClass::One);
    let a = m.fx.define("A", sort, array, true);
    m.case(a)
}

#[test]
fn an_array_whose_length_is_no_nat_is_refused() {
    array_length(true).refused(Why::Mismatch);
}

#[test]
fn an_array_whose_length_is_a_nat_passes() {
    array_length(false).accepted();
}

/// `A: 1 Type = Array(T, 3)` with `T` of class `0` against `u64`.
fn array_element(broken: bool) -> Case {
    let mut m = Mem::new();
    let elem = if broken { m.nat() } else { m.word() };
    let len = m.fx.lit(3);
    let array = m.fx.b.array(elem, len);
    let array = m.fx.here(array);
    let sort = m.fx.b.sort_of(SortClass::One);
    let a = m.fx.define("A", sort, array, true);
    m.case(a)
}

#[test]
fn an_array_of_a_type_of_class_zero_is_refused() {
    array_element(true).refused(Why::Class);
}

#[test]
fn an_array_of_a_type_of_class_many_passes() {
    array_element(false).accepted();
}

// ---- Ref and Mut -----------------------------------------------------------------------

/// `f = function (x: u64) -> Type { Ref(T, x) }` with `T` against what `x`
/// holds.
fn reader_of_a_local(broken: bool) -> Case {
    let mut m = Mem::new();
    let word = m.word();
    let x = m.fx.many("x", word);
    let held = if broken { m.nat() } else { m.word() };
    let cell = m.fx.b.cell(0);
    let reader = m.fx.b.ref_ty(held, cell);
    let reader = m.fx.here(reader);
    let result = ty(&mut m);
    let f = m.func("f", &[x], result, reader, true);
    m.case(f)
}

#[test]
fn a_reader_of_the_wrong_type_for_its_cell_is_refused() {
    reader_of_a_local(true).refused(Why::Mismatch);
}

#[test]
fn a_reader_of_the_type_its_cell_holds_passes() {
    reader_of_a_local(false).accepted();
}

/// `f = function (b: <binder>) -> Type { Ref(u64, Abstract(0)) }`, with the
/// binder a `Place` against a `u64`: only a variable of type `Place` is an
/// identity of a cell.
fn reader_of_an_identity(broken: bool) -> Case {
    let mut m = Mem::new();
    let binder_ty = if broken { m.word() } else { m.place_ty() };
    let c = m.fx.erased("c", binder_ty);
    let word = m.word();
    let cell = m.fx.b.abstract_place(0);
    let reader = m.fx.b.ref_ty(word, cell);
    let reader = m.fx.here(reader);
    let result = ty(&mut m);
    let f = m.func("f", &[c], result, reader, true);
    m.case(f)
}

#[test]
fn an_identity_that_is_no_place_is_refused() {
    reader_of_an_identity(true).refused(Why::Mismatch);
}

#[test]
fn an_identity_of_a_cell_names_a_cell_of_any_type() {
    reader_of_an_identity(false).accepted();
}

/// `f = function (x: u64) -> Type { <Ref or Mut>(u64, static) }`: only a
/// reader is of static data.
fn static_data(broken: bool) -> Case {
    let mut m = Mem::new();
    let word = m.word();
    let x = m.fx.many("x", word);
    let word = m.word();
    let cell = m.fx.b.place(Place::Static);
    let lend = if broken {
        m.fx.b.mut_ty(word, cell)
    } else {
        m.fx.b.ref_ty(word, cell)
    };
    let lend = m.fx.here(lend);
    let result = ty(&mut m);
    let f = m.func("f", &[x], result, lend, true);
    m.case(f)
}

#[test]
fn a_writer_of_static_data_is_refused() {
    static_data(true).refused(Why::Cell);
}

#[test]
fn a_reader_of_static_data_passes() {
    static_data(false).accepted();
}

/// `f = function (p: Ptr(u64)) -> Type { Ref(T, p.deref) }` with `T` against
/// what `p` points to, or with `p` a `u64`, which points to nothing.
fn reader_of_a_pointee(points_to_nothing: bool, wrong_type: bool) -> Case {
    let mut m = Mem::new();
    let word = m.word();
    let held = if points_to_nothing {
        word
    } else {
        m.fx.ptr_of(word)
    };
    let p = m.fx.many("p", held);
    let stated = if wrong_type { m.nat() } else { m.word() };
    let pointer = m.fx.b.cell(0);
    let cell = m.fx.b.val_place(pointer);
    let reader = m.fx.b.ref_ty(stated, cell);
    let reader = m.fx.here(reader);
    let result = ty(&mut m);
    let f = m.func("f", &[p], result, reader, true);
    m.case(f)
}

#[test]
fn the_cell_behind_a_pointer_holds_what_the_pointer_says() {
    reader_of_a_pointee(false, false).accepted();
    reader_of_a_pointee(false, true).refused(Why::Mismatch);
}

#[test]
fn a_value_that_points_to_nothing_has_no_cell_behind_it() {
    reader_of_a_pointee(true, false).refused(Why::Mismatch);
}

// ---- Lend --------------------------------------------------------------------------------

/// `f = function (x: u64, y: u64) -> Ref(u64, <promised>) { ref x }`: the
/// lend has the type that names its cell, so a result that names another is
/// a mismatch. The one that names it is typed, and leaves the frame of `x`.
fn lend_of_a_local(broken: bool) -> Case {
    let mut m = Mem::new();
    let word = m.word();
    let x = m.fx.many("x", word);
    let word = m.word();
    let y = m.fx.many("y", word);
    let word = m.word();
    // The result stands under [x, y]: `x` is cell 1 there, and `y` cell 0.
    let promised = m.fx.b.cell(if broken { 0 } else { 1 });
    let result = m.fx.b.ref_ty(word, promised);
    let lent = m.fx.b.cell(1);
    let body = m.fx.b.lend(LendKind::Ref, lent);
    let body = m.fx.here(body);
    let f = m.func("f", &[x, y], result, body, false);
    m.case(f)
}

#[test]
fn a_lend_of_another_cell_than_the_type_promises_is_refused() {
    lend_of_a_local(true).refused_in(Why::Mismatch);
}

#[test]
fn a_lend_has_the_type_that_names_its_cell_and_a_parameter_held_by_value_dies_with_the_frame() {
    lend_of_a_local(false).left_the_frame();
}

/// `f = function (c: 0 Place) -> Ref(u64, c) { ref c }`: an identity names no
/// cell to lend.
fn lend_of_an_identity() -> Case {
    let mut m = Mem::new();
    let place = m.place_ty();
    let c = m.fx.erased("c", place);
    let word = m.word();
    let named = m.fx.b.abstract_place(0);
    let result = m.fx.b.ref_ty(word, named);
    let named = m.fx.b.abstract_place(0);
    let body = m.fx.b.lend(LendKind::Ref, named);
    let body = m.fx.here(body);
    let f = m.func("f", &[c], result, body, false);
    m.case(f)
}

#[test]
fn a_lend_of_an_identity_of_a_cell_is_refused() {
    lend_of_an_identity().refused(Why::Cell);
}

/// `f = function (x: u64) -> Mut(u64, x) { mut x }`: typed, and the writer
/// leaves the frame of `x`.
#[test]
fn a_writer_is_a_lend_of_the_kind_mut() {
    let mut m = Mem::new();
    let word = m.word();
    let x = m.fx.many("x", word);
    let word = m.word();
    let named = m.fx.b.cell(0);
    let result = m.fx.b.mut_ty(word, named);
    let lent = m.fx.b.cell(0);
    let body = m.fx.b.lend(LendKind::Mut, lent);
    let f = m.func("f", &[x], result, body, false);
    m.case(f).left_the_frame();
    // A reader is not the writer that the type promises.
    let mut m = Mem::new();
    let word = m.word();
    let x = m.fx.many("x", word);
    let word = m.word();
    let named = m.fx.b.cell(0);
    let result = m.fx.b.mut_ty(word, named);
    let lent = m.fx.b.cell(0);
    let body = m.fx.b.lend(LendKind::Ref, lent);
    let body = m.fx.here(body);
    let f = m.func("f", &[x], result, body, false);
    m.case(f).refused_in(Why::Mismatch);
}

/// `f = function (c: 0 Place, d: 0 Place, r: Ref(u64, c)) -> Ref(u64, <c or
/// d>) { ref r.deref }`: `.deref` of a lend is the cell its type names.
fn deref_of_a_lend(broken: bool) -> Case {
    let mut m = Mem::new();
    let place = m.place_ty();
    let c = m.fx.erased("c", place);
    let place = m.place_ty();
    let d = m.fx.erased("d", place);
    // `r` stands under [c, d]: `c` is the place at index 1.
    let word = m.word();
    let named = m.fx.b.abstract_place(1);
    let held = m.fx.b.ref_ty(word, named);
    let r = m.fx.many("r", held);
    // The result stands under [c, d, r]: `c` is at index 2 and `d` at 1.
    let word = m.word();
    let promised = m.fx.b.abstract_place(if broken { 1 } else { 2 });
    let result = m.fx.b.ref_ty(word, promised);
    let lent = m.fx.b.cell(0);
    let behind = m.fx.b.val_place(lent);
    let body = m.fx.b.lend(LendKind::Ref, behind);
    let body = m.fx.here(body);
    let f = m.func("f", &[c, d, r], result, body, false);
    m.case(f)
}

#[test]
fn the_cell_behind_a_lend_is_the_place_its_type_names() {
    deref_of_a_lend(false).accepted();
}

#[test]
fn a_lend_of_what_a_lend_points_to_is_not_a_lend_of_another_cell() {
    deref_of_a_lend(true).refused_in(Why::Mismatch);
}

/// `f = function (c: 0 Place, r: Ref(u64, c)) -> Ref(Ref(u64, c), r) { ref r }`:
/// a variable that holds a lend is a cell like any other, and `r` itself is
/// held by value in the frame, which the reader of it leaves.
#[test]
fn a_variable_that_holds_a_lend_is_a_cell_to_lend() {
    let mut m = Mem::new();
    let place = m.place_ty();
    let c = m.fx.erased("c", place);
    let word = m.word();
    let named = m.fx.b.abstract_place(0);
    let held = m.fx.b.ref_ty(word, named);
    let r = m.fx.many("r", held);
    // The result stands under [c, r].
    let word = m.word();
    let named = m.fx.b.abstract_place(1);
    let inner = m.fx.b.ref_ty(word, named);
    let itself = m.fx.b.cell(0);
    let result = m.fx.b.ref_ty(inner, itself);
    let lent = m.fx.b.cell(0);
    let body = m.fx.b.lend(LendKind::Ref, lent);
    let f = m.func("f", &[c, r], result, body, false);
    m.case(f).left_the_frame();
}

// ---- Read --------------------------------------------------------------------------------

/// `f = function (x: u64) -> <result> { read x }`.
fn read_of_a_local(broken: bool) -> Case {
    let mut m = Mem::new();
    let word = m.word();
    let x = m.fx.many("x", word);
    let result = if broken { m.nat() } else { m.word() };
    let cell = m.fx.b.cell(0);
    let body = m.fx.b.read(cell);
    let body = m.fx.here(body);
    let f = m.func("f", &[x], result, body, false);
    m.case(f)
}

#[test]
fn a_read_has_the_type_its_cell_holds() {
    read_of_a_local(false).accepted();
    read_of_a_local(true).refused_in(Why::Mismatch);
}

/// `f = function (c: 0 Place) -> u64 { read c }`.
#[test]
fn a_read_of_an_identity_of_a_cell_is_refused() {
    let mut m = Mem::new();
    let place = m.place_ty();
    let c = m.fx.erased("c", place);
    let word = m.word();
    let named = m.fx.b.abstract_place(0);
    let body = m.fx.b.read(named);
    let body = m.fx.here(body);
    let f = m.func("f", &[c], word, body, false);
    m.case(f).refused(Why::Cell);
}

// ---- Write -------------------------------------------------------------------------------

/// `f = function (x: u64) -> Unit { write x = <value> }`, with a `u64` and
/// with a `Nat`: a write may change the type of a cell only when the layout is
/// the same (`lang.md` 4.6).
fn write_to_a_word(broken: bool) -> Case {
    let mut m = Mem::new();
    let word = m.word();
    let x = m.fx.many("x", word);
    let unit = m.unit();
    let cell = m.fx.b.cell(0);
    let value = if broken { m.fx.lit(1) } else { m.fx.u64_lit(1) };
    let body = m.fx.b.write(cell, value);
    let body = m.fx.here(body);
    let f = m.func("f", &[x], unit, body, false);
    m.case(f)
}

#[test]
fn a_write_of_a_value_of_another_layout_is_refused() {
    write_to_a_word(true).refused(Why::Layout);
}

#[test]
fn a_write_of_a_value_of_the_type_of_the_cell_passes() {
    write_to_a_word(false).accepted();
}

/// `f = function (p: Ptr(Array(u64, 4)), q: <Ptr(Array(u64, 5)) or u64>) ->
/// Ptr(Array(u64, 4)) { _ = write p = q; p }`: a pointer to an array of
/// another length is one word as it was, and a word is not a pointer.
fn write_to_a_pointer(broken: bool) -> Case {
    let mut m = Mem::new();
    let word = m.word();
    let len = m.fx.lit(4);
    let array = m.fx.b.array(word, len);
    let held = m.fx.ptr_of(array);
    let p = m.fx.many("p", held);
    let (word, len) = (m.word(), m.fx.lit(5));
    let longer = m.fx.b.array(word, len);
    let word = m.word();
    let other = if broken { word } else { m.fx.ptr_of(longer) };
    let q = m.fx.many("q", other);
    let word = m.word();
    let len = m.fx.lit(4);
    let array = m.fx.b.array(word, len);
    let result = m.fx.ptr_of(array);
    // Under [p, q]: `p` is index 1, `q` is 0.
    let cell = m.fx.b.cell(1);
    let value = m.fx.var(0);
    let write = m.fx.b.write(cell, value);
    let write = m.fx.here(write);
    let unit = m.unit();
    let back = m.fx.var(2);
    let body = m.fx.binding("done", Written::None, unit, write, back);
    let f = m.func("f", &[p, q], result, body, false);
    m.case(f)
}

#[test]
fn a_pointer_may_be_written_over_with_a_pointer_to_an_array_of_another_length() {
    write_to_a_pointer(false).accepted();
}

#[test]
fn a_pointer_may_not_be_written_over_with_a_word() {
    write_to_a_pointer(true).refused(Why::Layout);
}

// ---- Val and the twin map ---------------------------------------------------------------

/// `f = function (p: 0 Ptr(u64), p_in: 0 Content(u64)) -> Eq(Content(u64),
/// p.deref, p_in) { refl }`, with `p_in` the twin of `p.deref` against a
/// binder that is no twin.
fn twin_of_a_pointee(twin: bool) -> Case {
    let mut m = Mem::new();
    let word = m.word();
    let held = m.fx.ptr_of(word);
    let p = m.fx.erased("p", held);
    let word = m.word();
    let content = m.content_of(word);
    let p_in = if twin {
        let pointer = m.fx.b.cell(0);
        let key = m.fx.b.val_place(pointer);
        let Some(key) = m.fx.b.store.place(key) else {
            panic!("the place is in the store");
        };
        m.fx.b.twin("p_in", content, key)
    } else {
        m.fx.erased("p_in", content)
    };
    // The result stands under [p, p_in].
    let word = m.word();
    let content = m.content_of(word);
    let pointer = m.fx.b.cell(1);
    let here = m.fx.b.val(pointer);
    let twin_var = m.fx.var(0);
    let result = m.fx.eq_of(content, here, twin_var);
    let word = m.word();
    let content = m.content_of(word);
    let twin_var = m.fx.var(0);
    let refl = m.fx.b.signature.builtins().eq.map(|eq| {
        match m
            .fx
            .b
            .signature
            .type_con(eq)
            .and_then(|decl| decl.ctors.first().copied())
        {
            Some(refl) => refl,
            None => panic!("Eq has refl"),
        }
    });
    let Some(refl) = refl else {
        panic!("the fixture has Eq");
    };
    let body = m.fx.ctor_app(refl, &[content, twin_var]);
    let body = m.fx.here(body);
    let f = m.func("f", &[p, p_in], result, body, true);
    m.case(f)
}

#[test]
fn the_content_of_a_pointee_is_its_twin_where_a_twin_is_in_scope() {
    twin_of_a_pointee(true).accepted();
}

#[test]
fn the_content_of_a_pointee_with_no_twin_is_no_variable() {
    twin_of_a_pointee(false).refused_in(Why::Mismatch);
}

/// `f = function (p: 0 Ptr(u64), p_in: 0 <Content(Nat) or Content(u64)>)`
/// with `p_in` the twin of `p.deref`: a twin has the layout of its cell.
fn twin_layout(broken: bool) -> Case {
    let mut m = Mem::new();
    let word = m.word();
    let held = m.fx.ptr_of(word);
    let p = m.fx.erased("p", held);
    let elem = if broken { m.nat() } else { m.word() };
    let content = m.content_of(elem);
    let pointer = m.fx.b.cell(0);
    let key = m.fx.b.val_place(pointer);
    let Some(key) = m.fx.b.store.place(key) else {
        panic!("the place is in the store");
    };
    let p_in = m.fx.b.twin("p_in", content, key);
    let body = m.unit_value();
    let body = m.fx.here(body);
    let unit = m.unit();
    let f = m.func("f", &[p, p_in], unit, body, false);
    m.case(f)
}

#[test]
fn a_twin_of_the_layout_of_its_cell_passes() {
    twin_layout(false).accepted();
}

#[test]
fn a_twin_of_another_layout_than_its_cell_is_refused() {
    twin_layout(true).refused_in(Why::Layout);
}

/// Where the index of a twin is: a number, or one of the two parameters.
#[derive(Clone, Copy)]
enum At {
    Number(u64),
    I,
    J,
}

/// `f = function (buf: 0 Ptr(Array(u64, 4)), contents: 0 List(Content(u64)),
/// i: 0 u64, j: 0 u64, ib: 0 Lt(nat(i), 4), jb: 0 Lt(nat(j), 4)[, apart: 0
/// Not(Eq(Nat, nat(i), nat(j)))]) -> Unit`, whose body
/// makes a twin of the cell of `buf` at `first` and then one of the cell at
/// `second`. `contents` is the twin of `buf.deref`. The refusal stands at the
/// second twin.
fn two_index_twins(first: At, second: At, with_proof: bool) -> Case {
    let mut m = Mem::new();
    let word = m.word();
    let len = m.fx.lit(4);
    let array = m.fx.b.array(word, len);
    let held = m.fx.ptr_of(array);
    let buf = m.fx.erased("buf", held);
    let word = m.word();
    let one_cell = m.content_of(word);
    let list_ty = m.list_of(one_cell);
    let pointer = m.fx.b.cell(0);
    let key = m.fx.b.val_place(pointer);
    let Some(key) = m.fx.b.store.place(key) else {
        panic!("the place is in the store");
    };
    let contents = m.fx.b.twin("contents", list_ty, key);
    let word = m.word();
    let i = m.fx.erased("i", word);
    let word = m.word();
    let j = m.fx.erased("j", word);
    // Both indices are in bounds: `ib: 0 Lt(nat(i), 4)`, `jb: 0 Lt(nat(j), 4)`.
    let (i_var, four) = (m.fx.var(1), m.fx.lit(4));
    let i_in = m.below(i_var, four);
    let ib = m.fx.erased("ib", i_in);
    let (j_var, four) = (m.fx.var(1), m.fx.lit(4));
    let j_in = m.below(j_var, four);
    let jb = m.fx.erased("jb", j_in);
    let mut params = vec![buf, contents, i, j, ib, jb];
    if with_proof {
        // `apart` stands under [buf, contents, i, j, ib, jb].
        let nat = m.nat();
        let (i_var, j_var) = (m.fx.var(3), m.fx.var(2));
        let (i_var, j_var) = (m.count(i_var), m.count(j_var));
        let same = m.fx.eq_of(nat, i_var, j_var);
        let apart_ty = m.not_of(same);
        params.push(m.fx.erased("apart", apart_ty));
    }
    let depth = u32::try_from(params.len()).unwrap_or(0);
    // The twin of a cell of `buf` at `at`, as a place read under `under`
    // binders, the parameters and the twins before it.
    let key_at = |m: &mut Mem, at: At, under: u32| {
        let buf_here = m.fx.b.cell(under - 1);
        let array_here = m.fx.b.val_place(buf_here);
        let at = match at {
            At::Number(number) => m.fx.u64_lit(number),
            At::I => m.fx.var(under - 3),
            At::J => m.fx.var(under - 4),
        };
        let cell = m.fx.b.index_place(array_here, at);
        match m.fx.b.store.place(cell) {
            Some(cell) => cell,
            None => panic!("the place is in the store"),
        }
    };
    let key_first = key_at(&mut m, first, depth);
    let key_second = key_at(&mut m, second, depth + 1);
    let word = m.word();
    let cell_ty = m.content_of(word);
    let word = m.word();
    let stored = m.uninit_of(word);
    let done = m.unit_value();
    let word = m.word();
    let cell_ty_again = m.content_of(word);
    let word = m.word();
    let stored_again = m.uninit_of(word);
    let inner =
        m.fx.b
            .twin_let(key_second, cell_ty_again, stored_again, done);
    let inner = m.fx.here(inner);
    let outer = m.fx.b.twin_let(key_first, cell_ty, stored, inner);
    let unit = m.unit();
    let f = m.func("f", &params, unit, outer, false);
    m.case(f)
}

#[test]
fn twins_of_two_cells_that_nothing_decides_apart_are_refused() {
    // Without `apart`, `i` and `j` are two variables: `buf[i]` and `buf[j]`
    // may be one cell, and their twins would sit side by side in the map.
    two_index_twins(At::I, At::J, false).refused(Why::Cell);
}

#[test]
fn twins_of_two_cells_with_a_proof_that_they_are_apart_pass() {
    two_index_twins(At::I, At::J, true).accepted();
}

#[test]
fn twins_of_two_cells_at_numbers_that_differ_pass_with_no_proof() {
    two_index_twins(At::Number(0), At::Number(1), false).accepted();
}

#[test]
fn a_second_twin_of_one_cell_hides_the_first_and_needs_no_proof() {
    two_index_twins(At::Number(2), At::Number(2), false).accepted();
    two_index_twins(At::I, At::I, false).accepted();
}

// ---- List, Repeat and Place -----------------------------------------------------------------

/// `xs: List(u64) = [<item>]`, with the item a `u64` against a `Nat`.
fn list_item(broken: bool) -> Case {
    let mut m = Mem::new();
    let word = m.word();
    let item = if broken { m.fx.lit(1) } else { m.fx.u64_lit(1) };
    let item = m.fx.here(item);
    let items = m.fx.b.list(word, &[item]);
    let word = m.word();
    let list = m.list_of(word);
    let xs = m.fx.define("xs", list, items, true);
    m.case(xs)
}

#[test]
fn an_item_of_another_type_than_the_list_is_refused() {
    list_item(true).refused(Why::Mismatch);
}

#[test]
fn an_item_of_the_type_of_the_list_passes() {
    list_item(false).accepted();
}

/// `xs: List(u64) = [7; <count>]`, with the count a `Nat` against a `u64`.
fn repeat_count(broken: bool) -> Case {
    let mut m = Mem::new();
    let word = m.word();
    let item = m.fx.u64_lit(7);
    let count = if broken { m.fx.u64_lit(3) } else { m.fx.lit(3) };
    let count = m.fx.here(count);
    let repeated = m.fx.b.repeat(word, item, count);
    let word = m.word();
    let list = m.list_of(word);
    let xs = m.fx.define("xs", list, repeated, true);
    m.case(xs)
}

#[test]
fn a_count_that_is_no_nat_is_refused() {
    repeat_count(true).refused(Why::Mismatch);
}

#[test]
fn a_count_that_is_a_nat_passes() {
    repeat_count(false).accepted();
}

/// `xs: Array(u64, <len>) = [1, 2, 3]`: a list literal is a value of an
/// array whose length converts with the number of its items.
fn list_as_array(len: u64) -> Case {
    let mut m = Mem::new();
    let word = m.word();
    let items: Vec<TermId> = (1..=3).map(|n| m.fx.u64_lit(n)).collect();
    let literal = m.fx.b.list(word, &items);
    let literal = m.fx.here(literal);
    let (word, len) = (m.word(), m.fx.lit(len));
    let array = m.fx.b.array(word, len);
    let xs = m.fx.define("xs", array, literal, false);
    m.case(xs)
}

#[test]
fn a_list_literal_of_another_length_than_its_array_is_refused() {
    list_as_array(2).refused(Why::Mismatch);
}

#[test]
fn a_list_literal_of_the_length_of_its_array_passes() {
    list_as_array(3).accepted();
}

/// `xs: Array(u64, <len>) = [7; 3]`: a repeat is a value of an array whose
/// length converts with its count.
fn repeat_as_array(len: u64) -> Case {
    let mut m = Mem::new();
    let word = m.word();
    let item = m.fx.u64_lit(7);
    let count = m.fx.lit(3);
    let repeated = m.fx.b.repeat(word, item, count);
    let repeated = m.fx.here(repeated);
    let (word, len) = (m.word(), m.fx.lit(len));
    let array = m.fx.b.array(word, len);
    let xs = m.fx.define("xs", array, repeated, false);
    m.case(xs)
}

#[test]
fn a_repeat_of_another_count_than_the_length_of_its_array_is_refused() {
    repeat_as_array(4).refused(Why::Mismatch);
}

#[test]
fn a_repeat_whose_count_is_the_length_of_its_array_passes() {
    repeat_as_array(3).accepted();
}

/// `xs: Array(u64, 1) = [1]`, with the literal's element type `Nat` against
/// `u64`: a literal of an array holds the array's element type.
fn array_literal_element(broken: bool) -> Case {
    let mut m = Mem::new();
    let elem = if broken { m.nat() } else { m.word() };
    let item = if broken { m.fx.lit(1) } else { m.fx.u64_lit(1) };
    let literal = m.fx.b.list(elem, &[item]);
    let literal = m.fx.here(literal);
    let (word, len) = (m.word(), m.fx.lit(1));
    let array = m.fx.b.array(word, len);
    let xs = m.fx.define("xs", array, literal, false);
    m.case(xs)
}

#[test]
fn a_list_literal_of_another_element_type_than_its_array_is_refused() {
    array_literal_element(true).refused(Why::Mismatch);
}

#[test]
fn a_list_literal_of_the_element_type_of_its_array_passes() {
    array_literal_element(false).accepted();
}

/// `f = function (x: u64) -> Place { place x }`, with the place of a `Nat` or
/// with the result asking for a `u64`.
#[test]
fn a_place_is_a_term_of_place() {
    let mut m = Mem::new();
    let word = m.word();
    let x = m.fx.many("x", word);
    let result = m.place_ty();
    let cell = m.fx.b.cell(0);
    let body = m.fx.b.place_term(cell);
    let f = m.func("f", &[x], result, body, true);
    m.case(f).accepted();
    let mut m = Mem::new();
    let word = m.word();
    let x = m.fx.many("x", word);
    let result = m.word();
    let cell = m.fx.b.cell(0);
    let body = m.fx.b.place_term(cell);
    let body = m.fx.here(body);
    let f = m.func("f", &[x], result, body, true);
    m.case(f).refused_in(Why::Mismatch);
}

// ---- functions that write --------------------------------------------------------------

/// `f: function (c: 0 Place, m: Mut(u64, c)) -> Unit [runs]`: a function type
/// with a `Mut` binder runs (`lang.md` 2.5).
#[test]
fn a_function_type_with_a_writer_binder_may_be_said_to_run() {
    let mut m = Mem::new();
    let place = m.place_ty();
    let c = m.fx.erased("c", place);
    let word = m.word();
    let named = m.fx.b.abstract_place(0);
    let held = m.fx.b.mut_ty(word, named);
    let writer = m.fx.many("m", held);
    let unit = m.unit();
    let ty = m.fx.b.pi_of(&[c, writer], unit, PiClass::Runs);
    let body = m.unit_value();
    let value = m.fx.b.lam(&[c, writer], body);
    let f = m.fx.define("f", ty, value, false);
    m.case(f).accepted();
}

// ---- counts --------------------------------------------------------------------------------

/// `f = function (c: 0 Place, r: Ref(u64, c)) -> Unit { a = r; b = r; unit }`:
/// a reader is copied (`lang.md` 4.6).
fn readers_copied(kind: LendKind) -> Case {
    let mut m = Mem::new();
    let place = m.place_ty();
    let c = m.fx.erased("c", place);
    let word = m.word();
    let named = m.fx.b.abstract_place(0);
    let held = match kind {
        LendKind::Ref => m.fx.b.ref_ty(word, named),
        LendKind::Mut => m.fx.b.mut_ty(word, named),
    };
    let r = m.fx.many("r", held);
    let unit = m.unit();
    // The bindings: the type of each is the type of `r` at its place.
    let word = m.word();
    let named = m.fx.b.abstract_place(1);
    let first_ty = match kind {
        LendKind::Ref => m.fx.b.ref_ty(word, named),
        LendKind::Mut => m.fx.b.mut_ty(word, named),
    };
    let word = m.word();
    let named = m.fx.b.abstract_place(2);
    let second_ty = match kind {
        LendKind::Ref => m.fx.b.ref_ty(word, named),
        LendKind::Mut => m.fx.b.mut_ty(word, named),
    };
    let done = m.unit_value();
    let second_value = m.fx.var(1);
    let second_value = m.fx.here(second_value);
    let inner =
        m.fx.binding("b", Written::None, second_ty, second_value, done);
    let first_value = m.fx.var(0);
    let outer =
        m.fx.binding("a", Written::None, first_ty, first_value, inner);
    let f = m.func("f", &[c, r], unit, outer, false);
    m.case(f)
}

#[test]
fn a_reader_is_used_any_number_of_times() {
    readers_copied(LendKind::Ref).accepted();
}

#[test]
fn a_writer_is_used_at_most_once() {
    readers_copied(LendKind::Mut).refused_in(Why::Marks);
}

/// `f = function (c: 0 Place, m: Mut(u64, c)) -> Unit { unit }`: a writer may
/// die unused, as a pointer may not.
#[test]
fn a_writer_may_die_unused_and_a_pointer_may_not() {
    let mut m = Mem::new();
    let place = m.place_ty();
    let c = m.fx.erased("c", place);
    let word = m.word();
    let named = m.fx.b.abstract_place(0);
    let held = m.fx.b.mut_ty(word, named);
    let writer = m.fx.many("m", held);
    let unit = m.unit();
    let body = m.unit_value();
    let f = m.func("f", &[c, writer], unit, body, false);
    m.case(f).accepted();
    let mut m = Mem::new();
    let word = m.word();
    let held = m.fx.ptr_of(word);
    let p = m.fx.many("p", held);
    let unit = m.unit();
    let body = m.unit_value();
    let body = m.fx.here(body);
    let f = m.func("f", &[p], unit, body, false);
    m.case(f).refused_in(Why::Marks);
}

/// `f = function (p: <Ptr(u64) or 0 Ptr(u64)>) -> Ptr(u64) { v = read
/// p.deref; p }`: a read through a pointer names it without using it up, so
/// the pointer is still freed once; and an erased one is not read at
/// runtime.
fn read_through_a_pointer(erased: bool) -> Case {
    let mut m = Mem::new();
    let word = m.word();
    let held = m.fx.ptr_of(word);
    let p = if erased {
        m.fx.erased("p", held)
    } else {
        m.fx.many("p", held)
    };
    let word = m.word();
    let result = m.fx.ptr_of(word);
    let pointer = m.fx.b.cell(0);
    let target = m.fx.b.val_place(pointer);
    let read = m.fx.b.read(target);
    let read = m.fx.here(read);
    let word = m.word();
    let back = m.fx.var(1);
    let body = m.fx.binding("v", Written::None, word, read, back);
    let f = m.func("f", &[p], result, body, false);
    m.case(f)
}

#[test]
fn a_read_through_a_pointer_leaves_the_pointer_to_be_freed() {
    read_through_a_pointer(false).accepted();
}

#[test]
fn a_read_through_an_erased_pointer_is_a_use_of_what_is_erased() {
    read_through_a_pointer(true).refused_in(Why::Marks);
}

/// `f = function (p: Ptr(Ptr(u64)), q: Ptr(u64)) -> Ptr(Ptr(u64)) { <writes>;
/// p }`: a write uses its value, once.
fn writes_of_a_pointer(writes: u32) -> Case {
    let mut m = Mem::new();
    let word = m.word();
    let inner = m.fx.ptr_of(word);
    let outer = m.fx.ptr_of(inner);
    let p = m.fx.many("p", outer);
    let word = m.word();
    let q_ty = m.fx.ptr_of(word);
    let q = m.fx.many("q", q_ty);
    let word = m.word();
    let inner = m.fx.ptr_of(word);
    let result = m.fx.ptr_of(inner);
    // Innermost first: the body under `[p, q]` and one binding for each write
    // before it; `p` is the last thing returned.
    let mut body = m.fx.var(writes + 1);
    for made in (0..writes).rev() {
        let pointer = m.fx.b.cell(made + 1);
        let target = m.fx.b.val_place(pointer);
        let value = m.fx.var(made);
        let write = m.fx.b.write(target, value);
        let write = m.fx.here(write);
        let unit = m.unit();
        body = m.fx.binding("done", Written::None, unit, write, body);
    }
    let f = m.func("f", &[p, q], result, body, false);
    m.case(f)
}

#[test]
fn a_write_uses_up_its_value_once() {
    writes_of_a_pointer(1).accepted();
}

#[test]
fn a_value_written_twice_is_used_twice() {
    writes_of_a_pointer(2).refused_in(Why::Marks);
}

#[test]
fn a_value_that_is_not_written_is_not_used() {
    writes_of_a_pointer(0).refused_in(Why::Marks);
}

// ---- the class of an array and of a lend of static data ----------------------------------

/// `f = function (a: Array(<elem>, <len>)) -> Unit { x = a; y = a; unit }`: an
/// array has the class of its element, and the empty one is copyable
/// (`lang.md` 2.10).
fn array_used_twice(owned_element: bool, len: u64) -> Case {
    let mut m = Mem::new();
    let mut made = Vec::new();
    for _ in 0..3 {
        let word = m.word();
        let elem = if owned_element {
            m.fx.ptr_of(word)
        } else {
            m.word()
        };
        let count = m.fx.lit(len);
        made.push(m.fx.b.array(elem, count));
    }
    let a = m.fx.many("a", made[0]);
    let unit = m.unit();
    let done = m.unit_value();
    let second = m.fx.var(1);
    let inner = m.fx.binding("y", Written::None, made[2], second, done);
    let first = m.fx.var(0);
    let outer = m.fx.binding("x", Written::None, made[1], first, inner);
    let f = m.func("f", &[a], unit, outer, false);
    m.case(f)
}

#[test]
fn an_array_of_words_is_copied() {
    array_used_twice(false, 2).accepted();
}

#[test]
fn an_array_of_owned_pointers_is_used_once() {
    array_used_twice(true, 2).refused_in(Why::Marks);
}

#[test]
fn an_array_of_no_element_is_copied_whatever_its_element_is() {
    array_used_twice(true, 0).accepted();
}

/// `f = function (r: Ref(u64, static)) -> Unit { x = r; y = r; unit }`.
#[test]
fn a_reader_of_static_data_is_copied() {
    let mut m = Mem::new();
    let cell = m.fx.b.place(Place::Static);
    let mut made = Vec::new();
    for _ in 0..3 {
        let word = m.word();
        made.push(m.fx.b.ref_ty(word, cell));
    }
    let r = m.fx.many("r", made[0]);
    let unit = m.unit();
    let done = m.unit_value();
    let second = m.fx.var(1);
    let inner = m.fx.binding("y", Written::None, made[2], second, done);
    let first = m.fx.var(0);
    let outer = m.fx.binding("x", Written::None, made[1], first, inner);
    let f = m.func("f", &[r], unit, outer, false);
    m.case(f).accepted();
}

// ---- what a cell holds now -------------------------------------------------------------

/// `T = (a: u64, h: 0 Eq(u64, a, 0))`, or with `same`, `U = (a: u64, h: 0
/// Eq(u64, a, a))`: two types of one layout.
fn record(m: &mut Mem, same: bool) -> TermId {
    let word = m.word();
    let a = m.fx.many("a", word);
    let word = m.word();
    let a_here = m.fx.var(0);
    let other = if same { m.fx.var(0) } else { m.fx.u64_lit(0) };
    let h_ty = m.fx.eq_of(word, a_here, other);
    let h = m.fx.erased("h", h_ty);
    m.fx.b.tuple_ty(&[a, h])
}

/// `(5, refl)` of `U`.
fn five_of_u(m: &mut Mem) -> TermId {
    let Some(eq) = m.fx.b.signature.builtins().eq else {
        panic!("the fixture has Eq");
    };
    let Some(refl) =
        m.fx.b
            .signature
            .type_con(eq)
            .and_then(|decl| decl.ctors.first().copied())
    else {
        panic!("Eq has refl");
    };
    let u = record(m, true);
    let five = m.fx.u64_lit(5);
    let word = m.word();
    let five_again = m.fx.u64_lit(5);
    let proof = m.fx.ctor_app(refl, &[word, five_again]);
    m.fx.b.tuple(u, &[five, proof])
}

/// `f = function (p: Ptr(T)) -> Ptr(T) { write p.deref = (5, refl); twin
/// p.deref = .Init((5, refl)); w: 0 <T or U> = read p.deref; z: 0 Eq(u64, 5,
/// <0 or 5>) = w.h; p }`: the write gave the cell the type `U`, and a read of
/// it has that type, not the declared `T`.
fn read_after_a_write_of_another_type(broken: bool) -> Case {
    let mut m = Mem::new();
    let Some(init) = m.fx.b.signature.builtins().init else {
        panic!("the fixture has .Init");
    };
    let t = record(&mut m, false);
    let held = m.fx.ptr_of(t);
    let p = m.fx.many("p", held);
    // Under [p, _w, twin, w, z]: p.
    let back = m.fx.var(4);
    // Under [p, _w, twin, w]: z = w.h.
    let w_here = m.fx.var(0);
    let wh = m.fx.b.proj(w_here, 1, "h");
    let wh = m.fx.here(wh);
    let word = m.word();
    let five = m.fx.u64_lit(5);
    let claimed = m.fx.u64_lit(if broken { 0 } else { 5 });
    let z_ty = m.fx.eq_of(word, five, claimed);
    let body = m.fx.binding("z", Written::Ghost, z_ty, wh, back);
    // Under [p, _w, twin]: w = read p.deref.
    let pointer = m.fx.b.cell(2);
    let pointee = m.fx.b.val_place(pointer);
    let read = m.fx.b.read(pointee);
    let read = m.fx.here(read);
    let w_ty = record(&mut m, !broken);
    let body = m.fx.binding("w", Written::Ghost, w_ty, read, body);
    // Under [p, _w]: the twin of p.deref holds `.Init((5, refl))` of `U`.
    let pointer = m.fx.b.cell(1);
    let key = m.fx.b.val_place(pointer);
    let Some(key) = m.fx.b.store.place(key) else {
        panic!("the place is in the store");
    };
    let u = record(&mut m, true);
    let content = m.content_of(u);
    let u = record(&mut m, true);
    let stored = five_of_u(&mut m);
    let full = m.fx.ctor_app(init, &[u, stored]);
    let body = m.fx.b.twin_let(key, content, full, body);
    let body = m.fx.here(body);
    // Under [p]: write p.deref = (5, refl).
    let pointer = m.fx.b.cell(0);
    let pointee = m.fx.b.val_place(pointer);
    let written = five_of_u(&mut m);
    let write = m.fx.b.write(pointee, written);
    let write = m.fx.here(write);
    let unit = m.unit();
    let body = m.fx.binding("_w", Written::None, unit, write, body);
    let t = record(&mut m, false);
    let result = m.fx.ptr_of(t);
    let f = m.func("f", &[p], result, body, false);
    m.case(f)
}

#[test]
fn a_read_of_a_cell_has_the_type_its_twin_holds_and_proves_no_false_fact() {
    read_after_a_write_of_another_type(true).refused_in(Why::Mismatch);
}

#[test]
fn a_read_of_a_cell_after_a_write_of_another_type_has_the_type_written() {
    read_after_a_write_of_another_type(false).accepted();
}

// ---- a read of a local with no twin ------------------------------------------------------

/// `f = function (p: Ptr(u64)) -> Ptr(u64) { q = read p; [u = free(p);] q }`:
/// the pointer is read out of its own cell, which has no twin.
fn read_of_an_owned_local(then_free: bool) -> Case {
    let mut m = Mem::new();
    let word = m.word();
    let freed_ty = m.fx.ptr_of(word);
    let freed = m.fx.many("p", freed_ty);
    let unit = m.unit();
    let free_ty = m.fx.b.pi(&[freed], unit);
    let free =
        m.fx.declare("free", free_ty, None, GlobalKind::Extern, false);
    let word = m.word();
    let held = m.fx.ptr_of(word);
    let p = m.fx.many("p", held);
    let cell = m.fx.b.cell(0);
    let read = m.fx.b.read(cell);
    let read = m.fx.here(read);
    let inner = if then_free {
        let p_here = m.fx.var(1);
        let call = m.fx.call(free, &[p_here]);
        let call = m.fx.here(call);
        let q_here = m.fx.var(1);
        let unit = m.unit();
        m.fx.binding("u", Written::None, unit, call, q_here)
    } else {
        m.fx.var(0)
    };
    let word = m.word();
    let q_ty = m.fx.ptr_of(word);
    let body = m.fx.binding("q", Written::None, q_ty, read, inner);
    let word = m.word();
    let result = m.fx.ptr_of(word);
    let f = m.func("f", &[p], result, body, false);
    m.case(f)
}

#[test]
fn a_read_of_an_owned_local_uses_it_and_a_free_after_it_is_a_second_use() {
    read_of_an_owned_local(true).refused_in(Why::Marks);
}

#[test]
fn a_read_of_an_owned_local_moves_it_out_once() {
    read_of_an_owned_local(false).accepted();
}

// ---- bounds ------------------------------------------------------------------------------

/// `f = function (p: Ptr(Array(u64, 4))) -> Ptr(Array(u64, 4)) { v = read
/// p.deref[at]; p }`, with no `Lt` in scope.
fn read_at(at: u64) -> Case {
    let mut m = Mem::new();
    let (word, len) = (m.word(), m.fx.lit(4));
    let array = m.fx.b.array(word, len);
    let held = m.fx.ptr_of(array);
    let p = m.fx.many("p", held);
    let pointer = m.fx.b.cell(0);
    let pointee = m.fx.b.val_place(pointer);
    let number = m.fx.u64_lit(at);
    let cell = m.fx.b.index_place(pointee, number);
    let read = m.fx.b.read(cell);
    let read = m.fx.here(read);
    let word = m.word();
    let back = m.fx.var(1);
    let body = m.fx.binding("v", Written::None, word, read, back);
    let (word, len) = (m.word(), m.fx.lit(4));
    let array = m.fx.b.array(word, len);
    let result = m.fx.ptr_of(array);
    let f = m.func("f", &[p], result, body, false);
    m.case(f)
}

#[test]
fn a_read_past_the_end_of_an_array_is_refused() {
    read_at(7).refused(Why::Cell);
    read_at(4).refused(Why::Cell);
}

#[test]
fn a_read_of_a_cell_of_an_array_at_a_closed_index_below_its_length_passes() {
    read_at(3).accepted();
}

/// `f = function (p: Ptr(Array(u64, 4)), i: 0 u64[, ib: 0 Lt(nat(i), 4)]) ->
/// Ptr(Array(u64, 4)) { v = read p.deref[i]; p }`.
fn read_at_a_variable(with_proof: bool) -> Case {
    let mut m = Mem::new();
    let (word, len) = (m.word(), m.fx.lit(4));
    let array = m.fx.b.array(word, len);
    let held = m.fx.ptr_of(array);
    let p = m.fx.many("p", held);
    let word = m.word();
    let i = m.fx.erased("i", word);
    let mut params = vec![p, i];
    if with_proof {
        let (i_here, four) = (m.fx.var(0), m.fx.lit(4));
        let fact = m.below(i_here, four);
        params.push(m.fx.erased("ib", fact));
    }
    let depth = u32::try_from(params.len()).unwrap_or(0);
    let pointer = m.fx.b.cell(depth - 1);
    let pointee = m.fx.b.val_place(pointer);
    let i_here = m.fx.var(depth - 2);
    let cell = m.fx.b.index_place(pointee, i_here);
    let read = m.fx.b.read(cell);
    let read = m.fx.here(read);
    let word = m.word();
    let back = m.fx.var(depth);
    let body = m.fx.binding("v", Written::None, word, read, back);
    let (word, len) = (m.word(), m.fx.lit(4));
    let array = m.fx.b.array(word, len);
    let result = m.fx.ptr_of(array);
    let f = m.func("f", &params, result, body, false);
    m.case(f)
}

#[test]
fn a_read_at_an_index_with_no_bound_in_scope_is_refused() {
    read_at_a_variable(false).refused(Why::Cell);
}

#[test]
fn a_read_at_an_index_with_a_bound_in_scope_passes() {
    read_at_a_variable(true).accepted();
}

/// `f = function (p: Ptr(Array(u64, 4)), i: 0 u64) -> Ptr(Array(u64, 4)) {
/// v = read p.deref[i]; ib: 0 Lt(nat(i), 4) = bound(i); p }`, or with `ib` bound
/// before the read. The bound of an index that runs is a proof in scope
/// where the read is (`lang.md` 2.10), so one bound after it counts for
/// nothing.
fn read_with_a_bound(bound_first: bool) -> Case {
    let mut m = Mem::new();
    let word = m.word();
    let i = m.fx.erased("i", word);
    let (i_here, four) = (m.fx.var(0), m.fx.lit(4));
    let fact = m.below(i_here, four);
    let bound_ty = m.fx.b.pi(&[i], fact);
    let bound =
        m.fx.declare("bound", bound_ty, None, GlobalKind::Extern, true);

    let (word, len) = (m.word(), m.fx.lit(4));
    let array = m.fx.b.array(word, len);
    let held = m.fx.ptr_of(array);
    let p = m.fx.many("p", held);
    let word = m.word();
    let i = m.fx.erased("i", word);
    // `above` counts the binders between a term and the parameters.
    let read_at = |m: &mut Mem, above: u32| {
        let pointer = m.fx.b.cell(1 + above);
        let pointee = m.fx.b.val_place(pointer);
        let index = m.fx.var(above);
        let cell = m.fx.b.index_place(pointee, index);
        let read = m.fx.b.read(cell);
        m.fx.here(read)
    };
    let bind_ib = |m: &mut Mem, above: u32, body: TermId| {
        let (i_here, four) = (m.fx.var(above), m.fx.lit(4));
        let fact = m.below(i_here, four);
        let i_here = m.fx.var(above);
        let proof = m.fx.call(bound, &[i_here]);
        m.fx.binding("ib", Written::Ghost, fact, proof, body)
    };
    let back = m.fx.var(3);
    let word = m.word();
    let body = if bound_first {
        let read = read_at(&mut m, 1);
        let inner = m.fx.binding("v", Written::None, word, read, back);
        bind_ib(&mut m, 0, inner)
    } else {
        let read = read_at(&mut m, 0);
        let inner = bind_ib(&mut m, 1, back);
        m.fx.binding("v", Written::None, word, read, inner)
    };
    let (word, len) = (m.word(), m.fx.lit(4));
    let array = m.fx.b.array(word, len);
    let result = m.fx.ptr_of(array);
    let f = m.func("f", &[p, i], result, body, false);
    m.case(f)
}

#[test]
fn a_read_whose_bound_is_bound_after_it_is_refused() {
    read_with_a_bound(false).refused(Why::Cell);
}

#[test]
fn a_read_whose_bound_is_bound_before_it_passes() {
    read_with_a_bound(true).accepted();
}

/// How an index is written in a place.
#[derive(Clone, Copy)]
enum Number {
    /// A `u64` literal, the number the address is computed from.
    Word(u64),
    /// A `Nat` literal, which counts but does not run.
    Count(u64),
}

impl Number {
    fn term(self, m: &mut Mem) -> TermId {
        match self {
            Number::Word(n) => m.fx.u64_lit(n),
            Number::Count(n) => m.fx.lit(n),
        }
    }
}

/// `f = function (buf: Array(u64, 4)) -> u64 { x = read buf[<at>]; x }`: an
/// array parameter read at a closed index.
fn read_of_a_parameter(at: Number) -> Case {
    let mut m = Mem::new();
    let (word, len) = (m.word(), m.fx.lit(4));
    let array = m.fx.b.array(word, len);
    let buf = m.fx.many("buf", array);
    let whole = m.fx.b.cell(0);
    let index = at.term(&mut m);
    let cell = m.fx.b.index_place(whole, index);
    let read = m.fx.b.read(cell);
    let read = m.fx.here(read);
    let word = m.word();
    let back = m.fx.var(0);
    let body = m.fx.binding("x", Written::None, word, read, back);
    let word = m.word();
    let f = m.func("f", &[buf], word, body, false);
    m.case(f)
}

#[test]
fn a_read_of_an_array_parameter_at_a_closed_word_passes() {
    read_of_a_parameter(Number::Word(2)).accepted();
    read_of_a_parameter(Number::Word(3)).accepted();
}

#[test]
fn a_read_of_an_array_parameter_past_its_end_is_refused() {
    read_of_a_parameter(Number::Word(4)).refused(Why::Cell);
}

#[test]
fn a_place_that_runs_with_a_nat_index_is_refused() {
    // The address of the cell is computed from the index, so the index of a
    // place that runs is a `u64` (`lang.md` 2.10).
    read_of_a_parameter(Number::Count(2)).refused(Why::Mismatch);
}

/// `f = function (buf: Array(u64, 4)) -> Type { Ref(u64, buf[<at>]) }`: a
/// place named in a type is erased, and its index may be a `u64` or a `Nat`.
fn reader_of_an_element(at: Number) -> Case {
    let mut m = Mem::new();
    let (word, len) = (m.word(), m.fx.lit(4));
    let array = m.fx.b.array(word, len);
    let buf = m.fx.many("buf", array);
    let whole = m.fx.b.cell(0);
    let index = at.term(&mut m);
    let cell = m.fx.b.index_place(whole, index);
    let word = m.word();
    let reader = m.fx.b.ref_ty(word, cell);
    let reader = m.fx.here(reader);
    let result = ty(&mut m);
    let f = m.func("f", &[buf], result, reader, true);
    m.case(f)
}

#[test]
fn an_erased_place_takes_a_word_or_a_nat_as_its_index() {
    reader_of_an_element(Number::Word(2)).accepted();
    reader_of_an_element(Number::Count(2)).accepted();
}

/// `f = function (buf: Array(u64, 4), i: 0 u64[, ib: 0 Lt(nat(i), 4)]) ->
/// Unit { write buf[i] = 5 }`.
fn write_at_a_variable(with_proof: bool) -> Case {
    let mut m = Mem::new();
    let (word, len) = (m.word(), m.fx.lit(4));
    let array = m.fx.b.array(word, len);
    let buf = m.fx.many("buf", array);
    let word = m.word();
    let i = m.fx.erased("i", word);
    let mut params = vec![buf, i];
    if with_proof {
        let (i_here, four) = (m.fx.var(0), m.fx.lit(4));
        let fact = m.below(i_here, four);
        params.push(m.fx.erased("ib", fact));
    }
    let depth = u32::try_from(params.len()).unwrap_or(0);
    let whole = m.fx.b.cell(depth - 1);
    let i_here = m.fx.var(depth - 2);
    let cell = m.fx.b.index_place(whole, i_here);
    let five = m.fx.u64_lit(5);
    let body = m.fx.b.write(cell, five);
    let body = m.fx.here(body);
    let unit = m.unit();
    let f = m.func("f", &params, unit, body, false);
    m.case(f)
}

#[test]
fn a_write_at_a_word_index_with_no_bound_in_scope_is_refused() {
    write_at_a_variable(false).refused(Why::Cell);
}

#[test]
fn a_write_at_a_word_index_with_a_bound_in_scope_passes() {
    write_at_a_variable(true).accepted();
}

// ---- layout with erased fields -------------------------------------------------------------

/// `f = function (x: (a: 0 u64, b: u64), v: <(a: u64, b: u64) or (b: u64)>)
/// -> Unit { write x = v }`.
fn write_over_an_erased_field(broken: bool) -> Case {
    let mut m = Mem::new();
    let word = m.word();
    let a = m.fx.erased("a", word);
    let word = m.word();
    let b = m.fx.many("b", word);
    let small = m.fx.b.tuple_ty(&[a, b]);
    let x = m.fx.many("x", small);
    let mut fields = Vec::new();
    if broken {
        let word = m.word();
        fields.push(m.fx.many("a", word));
    }
    let word = m.word();
    fields.push(m.fx.many("b", word));
    let given = m.fx.b.tuple_ty(&fields);
    let v = m.fx.many("v", given);
    let cell = m.fx.b.cell(1);
    let value = m.fx.var(0);
    let body = m.fx.b.write(cell, value);
    let body = m.fx.here(body);
    let unit = m.unit();
    let f = m.func("f", &[x, v], unit, body, false);
    m.case(f)
}

#[test]
fn a_write_of_two_words_into_a_cell_of_one_word_and_an_erased_field_is_refused() {
    write_over_an_erased_field(true).refused(Why::Layout);
}

#[test]
fn a_write_of_one_word_into_a_cell_of_one_word_and_an_erased_field_passes() {
    write_over_an_erased_field(false).accepted();
}

// ---- twins under an index ------------------------------------------------------------------

/// `f = function (buf: 0 Ptr(Array(P, 4)), contents: 0 List(Content(P)), i:
/// 0 u64, j: 0 u64, ib: 0 Lt(nat(i), 4), jb: 0 Lt(nat(j), 4)[, apart: 0
/// Not(Eq(Nat, nat(i), nat(j)))]) -> Unit` with `P = (a: u64, b: u64)`,
/// whose body makes a twin of `buf.deref[i].a` and one of `buf.deref[j]`, in
/// that order or the other. `contents` is the twin of `buf.deref`. Both
/// twins forget a copyable content, so each is `.Uninit`.
fn twin_under_an_index(deep_first: bool, with_proof: bool) -> Case {
    let mut m = Mem::new();
    let pair = |m: &mut Mem| {
        let word = m.word();
        let a = m.fx.many("a", word);
        let word = m.word();
        let b = m.fx.many("b", word);
        m.fx.b.tuple_ty(&[a, b])
    };
    let element = pair(&mut m);
    let len = m.fx.lit(4);
    let array = m.fx.b.array(element, len);
    let held = m.fx.ptr_of(array);
    let buf = m.fx.erased("buf", held);
    let element = pair(&mut m);
    let one_cell = m.content_of(element);
    let list_ty = m.list_of(one_cell);
    let pointer = m.fx.b.cell(0);
    let key = m.fx.b.val_place(pointer);
    let Some(key) = m.fx.b.store.place(key) else {
        panic!("the place is in the store");
    };
    let contents = m.fx.b.twin("contents", list_ty, key);
    let word = m.word();
    let i = m.fx.erased("i", word);
    let word = m.word();
    let j = m.fx.erased("j", word);
    let (i_here, four) = (m.fx.var(1), m.fx.lit(4));
    let i_in = m.below(i_here, four);
    let ib = m.fx.erased("ib", i_in);
    let (j_here, four) = (m.fx.var(1), m.fx.lit(4));
    let j_in = m.below(j_here, four);
    let jb = m.fx.erased("jb", j_in);
    let mut params = vec![buf, contents, i, j, ib, jb];
    if with_proof {
        let nat = m.nat();
        let (i_here, j_here) = (m.fx.var(3), m.fx.var(2));
        let (i_here, j_here) = (m.count(i_here), m.count(j_here));
        let same = m.fx.eq_of(nat, i_here, j_here);
        let apart = m.not_of(same);
        params.push(m.fx.erased("apart", apart));
    }
    let depth = u32::try_from(params.len()).unwrap_or(0);
    // `buf.deref[i].a` when `deep`, else `buf.deref[j]`, read under
    // `under` binders.
    let key_of = |m: &mut Mem, deep: bool, under: u32| {
        let buf_here = m.fx.b.cell(under - 1);
        let array_here = m.fx.b.val_place(buf_here);
        let at = if deep {
            m.fx.var(under - 3)
        } else {
            m.fx.var(under - 4)
        };
        let cell = m.fx.b.index_place(array_here, at);
        let cell = if deep {
            m.fx.b.proj_place(cell, 0, "a")
        } else {
            cell
        };
        match m.fx.b.store.place(cell) {
            Some(cell) => cell,
            None => panic!("the place is in the store"),
        }
    };
    let content_for = |m: &mut Mem, deep: bool| {
        let element = if deep { m.word() } else { pair(m) };
        let ty = m.content_of(element);
        let element = if deep { m.word() } else { pair(m) };
        (ty, m.uninit_of(element))
    };
    let key_first = key_of(&mut m, deep_first, depth);
    let key_second = key_of(&mut m, !deep_first, depth + 1);
    let (first_ty, first_value) = content_for(&mut m, deep_first);
    let (second_ty, second_value) = content_for(&mut m, !deep_first);
    let done = m.unit_value();
    let inner = m.fx.b.twin_let(key_second, second_ty, second_value, done);
    let inner = m.fx.here(inner);
    let outer = m.fx.b.twin_let(key_first, first_ty, first_value, inner);
    let unit = m.unit();
    let f = m.func("f", &params, unit, outer, false);
    m.case(f)
}

#[test]
fn a_twin_under_an_index_that_nothing_decides_apart_is_refused() {
    twin_under_an_index(true, false).refused(Why::Cell);
    twin_under_an_index(false, false).refused(Why::Cell);
}

#[test]
fn a_twin_under_an_index_decided_apart_passes() {
    twin_under_an_index(true, true).accepted();
    twin_under_an_index(false, true).accepted();
}

// ---- static data ---------------------------------------------------------------------------

/// `f = function (r: 0 <Ref(u64, static) or Ptr(u64)>, t: 0 Content(u64))`
/// with `t` the twin of `r.deref`.
fn twin_behind(is_static: bool) -> Case {
    let mut m = Mem::new();
    let word = m.word();
    let held = if is_static {
        let cell = m.fx.b.place(Place::Static);
        m.fx.b.ref_ty(word, cell)
    } else {
        m.fx.ptr_of(word)
    };
    let r = m.fx.erased("r", held);
    let word = m.word();
    let content = m.content_of(word);
    let pointer = m.fx.b.cell(0);
    let key = m.fx.b.val_place(pointer);
    let Some(key) = m.fx.b.store.place(key) else {
        panic!("the place is in the store");
    };
    let t = m.fx.b.twin("t", content, key);
    let body = m.unit_value();
    let body = m.fx.here(body);
    let unit = m.unit();
    let f = m.func("f", &[r, t], unit, body, false);
    m.case(f)
}

#[test]
fn a_twin_of_static_data_is_refused() {
    twin_behind(true).refused_in(Why::Cell);
}

#[test]
fn a_twin_of_a_pointee_passes() {
    twin_behind(false).accepted();
}

// ---- the time of a read ------------------------------------------------------------------

/// `refl(ty, v)`: the proof of `Eq(ty, v, v)`.
pub(crate) fn refl_of(m: &mut Mem, ty: TermId, v: TermId) -> TermId {
    let Some(eq) = m.fx.b.signature.builtins().eq else {
        panic!("the world has Eq");
    };
    let Some(refl) =
        m.fx.b
            .signature
            .type_con(eq)
            .and_then(|d| d.ctors.first().copied())
    else {
        panic!("Eq has refl");
    };
    m.fx.ctor_app(refl, &[ty, v])
}

/// The place `ix.deref`, as a twin keys it.
pub(crate) fn deref_key(m: &mut Mem, ix: u32) -> Place {
    let pointer = m.fx.b.cell(ix);
    let key = m.fx.b.val_place(pointer);
    match m.fx.b.store.place(key) {
        Some(key) => key,
        None => panic!("the place is in the store"),
    }
}

/// An extern `unk: Content(u64)`: a content nothing is known of.
fn unknown_content(m: &mut Mem) -> GlobalId {
    let word = m.word();
    let content = m.content_of(word);
    m.fx.declare("unk", content, None, GlobalKind::Extern, false)
}

/// `full: 0 Eq(Content(u64), t1, .Init(0))` with `t1` the variable `ix`:
/// the fact that the twin holds a word, so a read of its cell is lawful.
fn full_twin(m: &mut Mem, ix: u32) -> Binder {
    let Some(init) = m.fx.b.signature.builtins().init else {
        panic!("the world has .Init");
    };
    let word = m.word();
    let content = m.content_of(word);
    let twin = m.fx.var(ix);
    let (word, zero) = (m.word(), m.fx.u64_lit(0));
    let held = m.fx.ctor_app(init, &[word, zero]);
    let fact = m.fx.eq_of(content, twin, held);
    m.fx.erased("full", fact)
}

/// `f = function (p: Ptr(u64), t1: 0 Content(u64), full: 0 Eq(t1,
/// .Init(0))) -> Ptr(u64)` with `t1`
/// the twin of `p.deref`: `a = read p.deref`, then, when `written`, a new
/// twin of `p.deref` bound to a content nothing is known of, then
/// `b = read p.deref` and `z: 0 Eq(u64, a, b) = refl(a)`.
fn two_reads(written: bool) -> Case {
    let mut m = Mem::new();
    let unk = unknown_content(&mut m);
    let word = m.word();
    let held = m.fx.ptr_of(word);
    let p = m.fx.many("p", held);
    let word = m.word();
    let content = m.content_of(word);
    let key = deref_key(&mut m, 0);
    let t1 = m.fx.b.twin("t1", content, key);
    let full = full_twin(&mut m, 0);
    // What is bound between `a` and `b`: the new twin when written.
    let after = u32::from(written);
    // Under `[p, t1, full, a, (t2), b, z]`.
    let back = m.fx.var(after + 5);
    // Under `[p, t1, full, a, (t2), b]`.
    let word = m.word();
    let (a, b) = (m.fx.var(after + 1), m.fx.var(0));
    let z_ty = m.fx.eq_of(word, a, b);
    let word = m.word();
    let a = m.fx.var(after + 1);
    let proof = refl_of(&mut m, word, a);
    let proof = m.fx.here(proof);
    let body = m.fx.binding("z", Written::Ghost, z_ty, proof, back);
    // Under `[p, t1, full, a, (t2)]`.
    let pointer = m.fx.b.cell(after + 3);
    let place = m.fx.b.val_place(pointer);
    let read = m.fx.b.read(place);
    let read = m.fx.here(read);
    let word = m.word();
    let mut body = m.fx.binding("b", Written::None, word, read, body);
    if written {
        // Under `[p, t1, full, a]`.
        let key = deref_key(&mut m, 3);
        let word = m.word();
        let content = m.content_of(word);
        let unknown = m.fx.b.global(unk);
        body = m.fx.b.twin_let(key, content, unknown, body);
        body = m.fx.here(body);
    }
    // Under `[p, t1, full]`.
    let pointer = m.fx.b.cell(2);
    let place = m.fx.b.val_place(pointer);
    let read = m.fx.b.read(place);
    let read = m.fx.here(read);
    let word = m.word();
    let body = m.fx.binding("a", Written::None, word, read, body);
    let word = m.word();
    let result = m.fx.ptr_of(word);
    let f = m.func("f", &[p, t1, full], result, body, false);
    m.case(f)
}

#[test]
fn two_reads_of_a_cell_with_a_write_between_are_not_one_value() {
    two_reads(true).refused_in(Why::Mismatch);
}

#[test]
fn two_reads_of_a_cell_under_one_twin_are_one_value() {
    two_reads(false).accepted();
}

/// `f = function (p: Ptr(u64), t1: 0 Content(u64), h: 0 Eq(u64, read
/// p.deref, 0), full: 0 Eq(t1, .Init(0))) -> Ptr(u64)` with `t1` the twin
/// of `p.deref`: when
/// `written`, a new twin of `p.deref` bound to a content nothing is known
/// of, then `b = read p.deref` and `z: 0 Eq(u64, b, 0) = h`.
fn fact_of_a_read(written: bool) -> Case {
    let mut m = Mem::new();
    let unk = unknown_content(&mut m);
    let word = m.word();
    let held = m.fx.ptr_of(word);
    let p = m.fx.many("p", held);
    let word = m.word();
    let content = m.content_of(word);
    let key = deref_key(&mut m, 0);
    let t1 = m.fx.b.twin("t1", content, key);
    // Under `[p, t1]`.
    let pointer = m.fx.b.cell(1);
    let place = m.fx.b.val_place(pointer);
    let read = m.fx.b.read(place);
    let word = m.word();
    let zero = m.fx.u64_lit(0);
    let h_ty = m.fx.eq_of(word, read, zero);
    let h = m.fx.erased("h", h_ty);
    let full = full_twin(&mut m, 1);
    let after = u32::from(written);
    // Under `[p, t1, h, full, (t2), b, z]`.
    let back = m.fx.var(after + 5);
    // Under `[p, t1, h, full, (t2), b]`.
    let word = m.word();
    let (b, zero) = (m.fx.var(0), m.fx.u64_lit(0));
    let z_ty = m.fx.eq_of(word, b, zero);
    let proof = m.fx.var(after + 2);
    let proof = m.fx.here(proof);
    let body = m.fx.binding("z", Written::Ghost, z_ty, proof, back);
    // Under `[p, t1, h, full, (t2)]`.
    let pointer = m.fx.b.cell(after + 3);
    let place = m.fx.b.val_place(pointer);
    let read = m.fx.b.read(place);
    let read = m.fx.here(read);
    let word = m.word();
    let mut body = m.fx.binding("b", Written::None, word, read, body);
    if written {
        // Under `[p, t1, h, full]`.
        let key = deref_key(&mut m, 3);
        let word = m.word();
        let content = m.content_of(word);
        let unknown = m.fx.b.global(unk);
        body = m.fx.b.twin_let(key, content, unknown, body);
        body = m.fx.here(body);
    }
    let word = m.word();
    let result = m.fx.ptr_of(word);
    let f = m.func("f", &[p, t1, h, full], result, body, false);
    m.case(f)
}

#[test]
fn a_fact_of_a_read_does_not_hold_past_a_write() {
    fact_of_a_read(true).refused_in(Why::Mismatch);
}

#[test]
fn a_fact_of_a_read_holds_of_a_read_under_the_same_twin() {
    fact_of_a_read(false).accepted();
}

// ---- the item of a repeat ---------------------------------------------------------------

/// `f = function (p: <Ptr(u64) or u64>) -> Array(<elem>, count) { xs = [p;
/// count]; xs }`: the one value of `p` stored in `count` cells.
fn repeat_of(owned: bool, count: u64) -> Case {
    let mut m = Mem::new();
    let elem = |m: &mut Mem| {
        let word = m.word();
        if owned { m.fx.ptr_of(word) } else { word }
    };
    let held = elem(&mut m);
    let p = m.fx.many("p", held);
    let item_ty = elem(&mut m);
    let item = m.fx.var(0);
    let n = m.fx.lit(count);
    let repeat = m.fx.b.repeat(item_ty, item, n);
    let repeat = m.fx.here(repeat);
    let item_ty = elem(&mut m);
    let n = m.fx.lit(count);
    let array = m.fx.b.array(item_ty, n);
    let back = m.fx.var(0);
    let body = m.fx.binding("xs", Written::None, array, repeat, back);
    let item_ty = elem(&mut m);
    let n = m.fx.lit(count);
    let result = m.fx.b.array(item_ty, n);
    let f = m.func("f", &[p], result, body, false);
    m.case(f)
}

#[test]
fn a_repeat_of_an_owned_item_is_refused_whatever_its_count() {
    repeat_of(true, 2).refused_in(Why::Marks);
    repeat_of(true, 1).refused_in(Why::Marks);
    repeat_of(true, 0).refused_in(Why::Marks);
}

#[test]
fn a_repeat_of_a_word_passes() {
    repeat_of(false, 2).accepted();
    repeat_of(false, 0).accepted();
}

// ---- the parameters a layout depends on ----------------------------------------------------

/// How the length `n` of `Buf(n: Nat)` reaches its one field.
#[derive(Clone, Copy)]
enum Length {
    /// `mk(data: Array(u64, n))`: in the layout.
    Inline,
    /// `mk(data: Ptr(Array(u64, n)))`: behind a pointer, one word.
    Behind,
    /// `mk(data: Inner(n))`, with `Inner(k: Nat) { mk(data: Array(u64,
    /// k)) }`: through a type whose layout depends on its parameter.
    Through,
}

/// `f = function (p: Ptr(Buf(4)), v: Buf(given)) -> Ptr(Buf(4)) { write
/// p.deref = v; p }`.
fn write_of_a_buffer(length: Length, given: u64) -> Case {
    let mut m = Mem::new();
    let inner = if let Length::Through = length {
        let nat = m.nat();
        let k = m.fx.erased("k", nat);
        let inner =
            m.fx.b
                .declare_type_of("Inner", &[k], &[], Some(Class::Many));
        let word = m.word();
        let len = m.fx.var(0);
        let array = m.fx.b.array(word, len);
        let data = m.fx.many("data", array);
        m.fx.b.declare_ctor(inner, "mk", &[data], &[]);
        Some(inner)
    } else {
        None
    };
    let nat = m.nat();
    let n = m.fx.erased("n", nat);
    let buf = m.fx.b.declare_type_of("Buf", &[n], &[], Some(Class::One));
    let len = m.fx.var(0);
    let field = match (length, inner) {
        (Length::Through, Some(inner)) => m.fx.type_app(inner, &[len]),
        (Length::Behind, _) => {
            let word = m.word();
            let array = m.fx.b.array(word, len);
            m.fx.ptr_of(array)
        }
        _ => {
            let word = m.word();
            m.fx.b.array(word, len)
        }
    };
    let data = m.fx.many("data", field);
    m.fx.b.declare_ctor(buf, "mk", &[data], &[]);
    let buf_of = |m: &mut Mem, len: u64| {
        let len = m.fx.lit(len);
        m.fx.type_app(buf, &[len])
    };
    let four = buf_of(&mut m, 4);
    let held = m.fx.ptr_of(four);
    let p = m.fx.many("p", held);
    let other = buf_of(&mut m, given);
    let v = m.fx.many("v", other);
    let back = m.fx.var(2);
    let pointer = m.fx.b.cell(1);
    let place = m.fx.b.val_place(pointer);
    let value = m.fx.var(0);
    let write = m.fx.b.write(place, value);
    let write = m.fx.here(write);
    let unit = m.unit();
    let body = m.fx.binding("w", Written::None, unit, write, back);
    let four = buf_of(&mut m, 4);
    let result = m.fx.ptr_of(four);
    let f = m.func("f", &[p, v], result, body, false);
    m.case(f)
}

#[test]
fn a_write_of_a_type_whose_length_parameter_differs_is_refused() {
    write_of_a_buffer(Length::Inline, 8).refused(Why::Layout);
    write_of_a_buffer(Length::Through, 8).refused(Why::Layout);
}

#[test]
fn a_write_of_a_type_whose_length_parameter_is_behind_a_pointer_passes() {
    write_of_a_buffer(Length::Behind, 8).accepted();
    write_of_a_buffer(Length::Inline, 4).accepted();
}

// ---- a field of class 0 by its type ------------------------------------------------------

/// `f = function (x: (a: u64, h: Eq(u64, a, 0)), v: <(a: u64) or (a: u64,
/// b: u64)>) -> Unit { write x = v; unit }`: `h` has no mark, and its type is
/// of class `0`.
fn write_over_a_proof_field(broken: bool) -> Case {
    let mut m = Mem::new();
    let word = m.word();
    let a = m.fx.many("a", word);
    let word = m.word();
    let a_here = m.fx.var(0);
    let zero = m.fx.u64_lit(0);
    let fact = m.fx.eq_of(word, a_here, zero);
    let h = m.fx.many("h", fact);
    let held = m.fx.b.tuple_ty(&[a, h]);
    let x = m.fx.many("x", held);
    let word = m.word();
    let mut fields = vec![m.fx.many("a", word)];
    if broken {
        let word = m.word();
        fields.push(m.fx.many("b", word));
    }
    let given = m.fx.b.tuple_ty(&fields);
    let v = m.fx.many("v", given);
    let cell = m.fx.b.cell(1);
    let value = m.fx.var(0);
    let write = m.fx.b.write(cell, value);
    let write = m.fx.here(write);
    let unit = m.unit();
    let done = m.unit_value();
    let body = m.fx.binding("w", Written::None, unit, write, done);
    let unit = m.unit();
    let f = m.func("f", &[x, v], unit, body, false);
    m.case(f)
}

#[test]
fn a_field_of_class_zero_by_its_type_has_no_layout() {
    write_over_a_proof_field(false).accepted();
}

#[test]
fn a_write_of_a_word_over_a_field_of_class_zero_is_refused() {
    write_over_a_proof_field(true).refused(Why::Layout);
}

// ---- a pointer into static memory -------------------------------------------------------

/// `f = function (p: Ptr(u64, <static or heap>)) -> Ptr(u64, ..)`, with a
/// `Ptr` that names its region: `write p.deref = 5`, the twin of `p.deref`
/// bound to `.Init(5)` after it, `a = read p.deref` and `z: 0 Eq(u64, a, 5)
/// = refl(5)`.
fn twin_through_a_pointer(is_static: bool) -> Case {
    let mut m = Mem::new();
    let Some(init) = m.fx.b.signature.builtins().init else {
        panic!("the world has Content");
    };
    let zero = m.fx.b.sort_of(SortClass::Zero);
    let region = m.fx.b.declare("Region", zero);
    let region_ty = m.fx.b.global(region);
    let static_region = m.fx.b.declare("static", region_ty);
    let region_ty = m.fx.b.global(region);
    let heap = m.fx.b.declare("heap", region_ty);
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
    {
        let builtins = m.fx.b.signature.builtins_mut();
        builtins.ptr = Some(ptr);
        builtins.static_region = Some(static_region);
    }
    let named = if is_static { static_region } else { heap };
    let pointer_ty = |m: &mut Mem| {
        let head = m.fx.b.global(ptr);
        let word = m.word();
        let region = m.fx.b.global(named);
        m.fx.b.app(head, &[word, region])
    };
    let held = pointer_ty(&mut m);
    let p = m.fx.many("p", held);
    // Under `[p, _w, t, a, z]`.
    let back = m.fx.var(4);
    // Under `[p, _w, t, a]`.
    let word = m.word();
    let (a, five) = (m.fx.var(0), m.fx.u64_lit(5));
    let z_ty = m.fx.eq_of(word, a, five);
    let word = m.word();
    let five = m.fx.u64_lit(5);
    let proof = refl_of(&mut m, word, five);
    let proof = m.fx.here(proof);
    let body = m.fx.binding("z", Written::Ghost, z_ty, proof, back);
    // Under `[p, _w, t]`.
    let pointer = m.fx.b.cell(2);
    let place = m.fx.b.val_place(pointer);
    let read = m.fx.b.read(place);
    let read = m.fx.here(read);
    let word = m.word();
    let body = m.fx.binding("a", Written::None, word, read, body);
    // Under `[p, _w]`.
    let key = deref_key(&mut m, 1);
    let word = m.word();
    let content = m.content_of(word);
    let word = m.word();
    let five = m.fx.u64_lit(5);
    let full = m.fx.ctor_app(init, &[word, five]);
    let body = m.fx.b.twin_let(key, content, full, body);
    let body = m.fx.here(body);
    // Under `[p]`: the write the twin follows.
    let pointer = m.fx.b.cell(0);
    let pointee = m.fx.b.val_place(pointer);
    let five = m.fx.u64_lit(5);
    let write = m.fx.b.write(pointee, five);
    let write = m.fx.here(write);
    let unit = m.unit();
    let body = m.fx.binding("_w", Written::None, unit, write, body);
    let result = pointer_ty(&mut m);
    let f = m.func("f", &[p], result, body, false);
    m.case(f)
}

#[test]
fn a_twin_of_a_cell_behind_a_pointer_into_static_memory_is_refused() {
    twin_through_a_pointer(true).refused_in(Why::Cell);
}

#[test]
fn a_twin_of_a_cell_behind_a_pointer_into_the_heap_passes() {
    twin_through_a_pointer(false).accepted();
}

// ---- a dependent tuple of a pointer and a lend of its pointee ------------------------------

/// `(p: Ptr(u64), r: Ref(u64, p.deref))`, under `under` binders.
fn owner_and_reader(m: &mut Mem) -> TermId {
    let word = m.word();
    let held = m.fx.ptr_of(word);
    let p = m.fx.many("p", held);
    let word = m.word();
    let pointer = m.fx.b.cell(0);
    let pointee = m.fx.b.val_place(pointer);
    let r_ty = m.fx.b.ref_ty(word, pointee);
    let r = m.fx.many("r", r_ty);
    m.fx.b.tuple_ty(&[p, r])
}

/// `f = function (q: Ptr(u64), s: Ptr(u64)) -> ((p: Ptr(u64), r: Ref(u64,
/// p.deref)), Ptr(u64)) { ((q, ref <q or s>.deref), <s or q>) }`: the lend
/// is of the pointee of the pointer given as the first field, or of another.
fn pointer_and_lend(same: bool) -> Case {
    let mut m = Mem::new();
    let word = m.word();
    let held = m.fx.ptr_of(word);
    let q = m.fx.many("q", held);
    let word = m.word();
    let held = m.fx.ptr_of(word);
    let s = m.fx.many("s", held);
    // Under `[q, s]`: q = var(1), s = var(0).
    let lent = if same { 1 } else { 0 };
    let pointer = m.fx.b.cell(lent);
    let pointee = m.fx.b.val_place(pointer);
    let lend = m.fx.b.lend(LendKind::Ref, pointee);
    let first = m.fx.var(1);
    let pair_ty = owner_and_reader(&mut m);
    let pair = m.fx.b.tuple(pair_ty, &[first, lend]);
    let pair = m.fx.here(pair);
    let pair_ty = owner_and_reader(&mut m);
    let word = m.word();
    let rest = m.fx.ptr_of(word);
    let whole = m.fx.many("pair", pair_ty);
    let other = m.fx.many("other", rest);
    let result_ty = m.fx.b.tuple_ty(&[whole, other]);
    let left = m.fx.var(1 - lent);
    let body = m.fx.b.tuple(result_ty, &[pair, left]);
    let body = m.fx.here(body);
    let pair_ty = owner_and_reader(&mut m);
    let word = m.word();
    let rest = m.fx.ptr_of(word);
    let whole = m.fx.many("pair", pair_ty);
    let other = m.fx.many("other", rest);
    let result = m.fx.b.tuple_ty(&[whole, other]);
    let f = m.func("f", &[q, s], result, body, false);
    m.case(f)
}

#[test]
fn a_field_that_lends_the_pointee_of_an_earlier_field_is_typed_by_that_field() {
    pointer_and_lend(true).accepted();
}

#[test]
fn a_field_that_lends_another_pointee_than_the_earlier_field_is_refused() {
    pointer_and_lend(false).refused_in(Why::Mismatch);
}

// ---- the bound of an index in a lend and in a twin key ------------------------------------

/// `f = function (buf: 0 Ptr(Array(u64, 4))) -> Unit`, whose body is a twin
/// of `buf.deref[at]` bound to `.Uninit`, or `r: 0 Ref(u64, buf.deref[at]) =
/// ref buf.deref[at]`.
fn index_in(twin: bool, at: u64) -> Case {
    let mut m = Mem::new();
    let (word, len) = (m.word(), m.fx.lit(4));
    let array = m.fx.b.array(word, len);
    let held = m.fx.ptr_of(array);
    let buf = m.fx.erased("buf", held);
    let cell_at = |m: &mut Mem| {
        let pointer = m.fx.b.cell(0);
        let array = m.fx.b.val_place(pointer);
        let index = m.fx.u64_lit(at);
        m.fx.b.index_place(array, index)
    };
    let cell = cell_at(&mut m);
    let done = m.unit_value();
    let body = if twin {
        let Some(key) = m.fx.b.store.place(cell) else {
            panic!("the place is in the store");
        };
        let word = m.word();
        let content = m.content_of(word);
        let word = m.word();
        let empty = m.uninit_of(word);
        m.fx.b.twin_let(key, content, empty, done)
    } else {
        let word = m.word();
        let named = cell_at(&mut m);
        let r_ty = m.fx.b.ref_ty(word, named);
        let lend = m.fx.b.lend(LendKind::Ref, cell);
        let lend = m.fx.here(lend);
        m.fx.binding("r", Written::Ghost, r_ty, lend, done)
    };
    let body = m.fx.here(body);
    let unit = m.unit();
    let f = m.func("f", &[buf], unit, body, false);
    m.case(f)
}

#[test]
fn a_lend_of_a_cell_past_the_end_of_its_array_is_refused() {
    index_in(false, 7).refused(Why::Cell);
}

#[test]
fn a_lend_of_a_cell_inside_its_array_passes() {
    index_in(false, 3).accepted();
}

#[test]
fn a_twin_of_a_cell_past_the_end_of_its_array_is_refused() {
    index_in(true, 9).refused(Why::Cell);
}

#[test]
fn a_twin_of_a_cell_inside_its_array_passes() {
    index_in(true, 3).accepted();
}

// ---- a bound by a length decided equal ------------------------------------------------------

/// `f = function (n: 0 Nat, [e: 0 Eq(Nat, n, 4),] p: Ptr(Array(u64, n)), i:
/// 0 u64, ib: 0 Lt(nat(i), 4)) -> Ptr(Array(u64, n)) { v = read p.deref[i];
/// p }`: the bound names `4`, and the length is `n`.
fn bound_by_an_equal_length(with_equality: bool) -> Case {
    let mut m = Mem::new();
    let nat = m.nat();
    let mut params = vec![m.fx.erased("n", nat)];
    if with_equality {
        let nat = m.nat();
        let (n, four) = (m.fx.var(0), m.fx.lit(4));
        let same = m.fx.eq_of(nat, n, four);
        params.push(m.fx.erased("e", same));
    }
    let shift = u32::from(with_equality);
    // Under `[n, (e)]`.
    let word = m.word();
    let len = m.fx.var(shift);
    let array = m.fx.b.array(word, len);
    let held = m.fx.ptr_of(array);
    params.push(m.fx.many("p", held));
    let word = m.word();
    params.push(m.fx.erased("i", word));
    let (i_here, four) = (m.fx.var(0), m.fx.lit(4));
    let fact = m.below(i_here, four);
    params.push(m.fx.erased("ib", fact));
    // Under `[n, (e), p, i, ib]`.
    let pointer = m.fx.b.cell(2);
    let pointee = m.fx.b.val_place(pointer);
    let i_here = m.fx.var(1);
    let cell = m.fx.b.index_place(pointee, i_here);
    let read = m.fx.b.read(cell);
    let read = m.fx.here(read);
    let word = m.word();
    let back = m.fx.var(3);
    let body = m.fx.binding("v", Written::None, word, read, back);
    // The result, under the parameters.
    let word = m.word();
    let len = m.fx.var(shift + 3);
    let array = m.fx.b.array(word, len);
    let result = m.fx.ptr_of(array);
    let f = m.func("f", &params, result, body, false);
    m.case(f)
}

#[test]
fn a_bound_by_a_number_the_length_is_decided_equal_to_passes() {
    bound_by_an_equal_length(true).accepted();
}

#[test]
fn a_bound_by_a_number_the_length_is_not_decided_equal_to_is_refused() {
    bound_by_an_equal_length(false).refused(Why::Cell);
}

// ---- a dependent tuple taken apart ----------------------------------------------------------

/// `(p: u64, r: Ref(u64, p))`, whose second field reads the first held
/// inline, or with `behind` `(p: Ptr(u64), r: Ref(u64, p.deref))`, whose
/// second field reads the cell the first points to.
fn lending_pair(m: &mut Lw, behind: bool) -> TermId {
    let word = m.word();
    let held = if behind { m.fx.ptr_of(word) } else { word };
    let first = m.fx.many("p", held);
    let (word, at_p) = (m.word(), m.fx.b.cell(0));
    let at_p = if behind { m.fx.b.val_place(at_p) } else { at_p };
    let lent = m.fx.b.ref_ty(word, at_p);
    let second = m.fx.many("r", lent);
    m.fx.b.tuple_ty(&[first, second])
}

/// `consume = extern function (q: Ptr(T)) -> Unit`, `drop = extern function
/// (p: Ptr(u64)) -> Unit` and `f = function (q: Ptr(T)) -> u64 { v = match
/// read q.deref { (p, r) => w = read r.deref; _ = drop(p); w }; _ =
/// consume(q); v }`, the branch under `same: Eq(T, read q.deref, (p, r))`:
/// the type of `r` names the cell of the field `p` the branch binds. With
/// `T` of [`lending_pair`] (and no `drop` when `p` is a `u64`).
fn dependent_tuple_read(behind: bool) -> Case {
    let mut m = Lw::new();
    let ty = lending_pair(&mut m, behind);
    let ptr = m.fx.ptr_of(ty);
    let taken = m.fx.many("q", ptr);
    let unit = m.unit();
    let consume = m.extern_fn("consume", &[taken], unit);
    let word = m.word();
    let ptr = m.fx.ptr_of(word);
    let taken = m.fx.many("p", ptr);
    let unit = m.unit();
    let drop = m.extern_fn("drop", &[taken], unit);
    let ty = lending_pair(&mut m, behind);
    let ptr = m.fx.ptr_of(ty);
    let q = m.fx.many("q", ptr);
    let mut blk = Blk::new(&["q"]);
    let cell = Cell::Deref("q").make(&mut m, &blk);
    let read = m.fx.b.read(cell);
    let read = m.fx.here(read);
    let result = m.word();
    // The body stands under the fields and the hypothesis.
    let mut inner = Blk::new(&["q", "p", "r", "same"]);
    let word = m.word();
    m.read_into(&mut inner, "w", word, Cell::Deref("r"));
    if behind {
        let given = inner.var(&mut m, "p");
        let call = m.fx.call(drop, &[given]);
        let unit = m.unit();
        inner.bind("_", Written::None, unit, call);
    }
    let tail = inner.var(&mut m, "w");
    let body = inner.finish(&mut m, tail);
    let arm = Arm {
        ctor: None,
        names: &["p", "r"],
        body,
    };
    let matched = m.fx.b.match_full(read, None, "s", result, &[arm], None);
    // `same: Eq(T, read q.deref, (p, r))`, under [q, p, r].
    let fields = Blk::new(&["q", "p", "r"]);
    let ty = lending_pair(&mut m, behind);
    let cell = Cell::Deref("q").make(&mut m, &fields);
    let left = m.fx.b.read(cell);
    let (p, r) = (m.fx.var(1), m.fx.var(0));
    let pair = lending_pair(&mut m, behind);
    let right = m.fx.b.tuple(pair, &[p, r]);
    let same = m.fx.eq_of(ty, left, right);
    let same = m.fx.erased("same", same);
    let matched = m.fx.b.with_hypotheses(matched, 0, &[same]);
    let word = m.word();
    blk.bind("v", Written::None, word, matched);
    let given = blk.var(&mut m, "q");
    let call = m.fx.call(consume, &[given]);
    let unit = m.unit();
    blk.bind("_", Written::None, unit, call);
    let tail = blk.var(&mut m, "v");
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[q], result, body);
    m.case(f)
}

/// The types of the case's global alone, before the rule of lends.
fn typed(case: &Case) -> Result<(), lus_kernel::Refusal> {
    let mut kernel = lus_kernel::Kernel::new(&case.fx.b.store, &case.fx.b.signature, &case.info);
    lus_kernel::typing::check_global(&mut kernel, case.global)
}

#[test]
fn a_tuple_that_lends_into_itself_read_whole_out_of_its_heap_cell_is_refused() {
    let case = dependent_tuple_read(false);
    assert_eq!(typed(&case), Ok(()));
    case.refused(Why::LendScope);
}

#[test]
fn a_dependent_tuple_read_and_taken_apart_under_its_hypothesis_types() {
    assert_eq!(typed(&dependent_tuple_read(true)), Ok(()));
}

/// `consume = extern function (q: Ptr(T)) -> Unit` and `f = function (q:
/// Ptr(T)) -> u64 { v = match read q.deref { _ => 0 }; _ = consume(q); v }`,
/// with `T = (a: u64, b: u64)`, or `T` a tuple that lends into itself: a
/// catch-all takes the tuple whole.
fn catch_all_on_a_tuple(lending: bool) -> Case {
    let mut m = Lw::new();
    let make = |m: &mut Lw| {
        if lending {
            return lending_pair(m, false);
        }
        let word = m.word();
        let a = m.fx.many("a", word);
        let word = m.word();
        let b = m.fx.many("b", word);
        m.fx.b.tuple_ty(&[a, b])
    };
    let ty = make(&mut m);
    let ptr = m.fx.ptr_of(ty);
    let taken = m.fx.many("q", ptr);
    let unit = m.unit();
    let consume = m.extern_fn("consume", &[taken], unit);
    let ty = make(&mut m);
    let ptr = m.fx.ptr_of(ty);
    let q = m.fx.many("q", ptr);
    let mut blk = Blk::new(&["q"]);
    let cell = Cell::Deref("q").make(&mut m, &blk);
    let read = m.fx.b.read(cell);
    let read = m.fx.here(read);
    let result = m.word();
    let zero = m.fx.u64_lit(0);
    let matched = m.fx.b.match_full(read, None, "s", result, &[], Some(zero));
    let word = m.word();
    blk.bind("v", Written::None, word, matched);
    let given = blk.var(&mut m, "q");
    let call = m.fx.call(consume, &[given]);
    let unit = m.unit();
    blk.bind("_", Written::None, unit, call);
    let tail = blk.var(&mut m, "v");
    let body = blk.finish(&mut m, tail);
    let result = m.word();
    let f = m.func("f", &[q], result, body);
    m.case(f)
}

#[test]
fn a_catch_all_on_a_tuple_that_lends_into_itself_read_out_of_the_heap_is_refused() {
    catch_all_on_a_tuple(true).refused(Why::LendScope);
}

#[test]
fn a_catch_all_on_a_tuple_passes() {
    catch_all_on_a_tuple(false).accepted();
}

// ---- a list of contents where an array is expected ---------------------------------

/// What is given where `Array(u64, 2)` is expected.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Given {
    /// `[.Uninit, .Uninit]`, a list of two contents.
    Two,
    /// `[.Uninit, .Uninit, .Uninit]`, a list of three.
    Three,
    /// `[.Uninit; 2]`.
    RepeatTwo,
    /// `[.Uninit; 3]`.
    RepeatThree,
    /// `cells`, a list of contents nothing is known of.
    Unknown,
    /// `cells`, with `same: Eq(Nat, length(cells), 2)` in scope.
    Proved,
    /// `others`, a list of contents of `Unit`.
    OtherElement,
}

/// `extern take: function (a: <0> Array(u64, 2)) -> Unit;` and `f = function
/// (cells: 0 List(Content(u64)), others: 0 List(Content(Unit)), same: 0
/// Eq(Nat, length(cells), <known>)) -> Unit { take(<given>) }`. With `erased`
/// the binder of `take` only mentions the array, and what it is given stands
/// in an erased position; without it the array is in the program.
fn list_for_an_array(given: Given, erased: bool) -> Case {
    let mut m = Mem::new();
    // length: function (T: Type, list: List(T)) -> Nat
    let sort = m.fx.sort();
    let t = m.fx.erased("T", sort);
    let elem = m.fx.var(0);
    let list_ty = m.list_of(elem);
    let list = m.fx.many("list", list_ty);
    let nat = m.nat();
    let length_ty = m.fx.b.pi(&[t, list], nat);
    let length =
        m.fx.declare("length", length_ty, None, GlobalKind::Extern, true);
    m.fx.b.signature.builtins_mut().length = Some(length);

    let word = m.word();
    let two = m.fx.lit(2);
    let array = m.fx.b.array(word, two);
    let a = if erased {
        m.fx.erased("a", array)
    } else {
        m.fx.many("a", array)
    };
    let unit = m.unit();
    let take_ty = m.fx.b.pi(&[a], unit);
    let take =
        m.fx.declare("take", take_ty, None, GlobalKind::Extern, false);

    let word = m.word();
    let content = m.content_of(word);
    let cells_ty = m.list_of(content);
    let cells = m.fx.erased("cells", cells_ty);
    let unit = m.unit();
    let other = m.content_of(unit);
    let others_ty = m.list_of(other);
    let others = m.fx.erased("others", others_ty);
    // Under `cells` and `others`.
    let cells_here = m.fx.var(1);
    let measured = m.fx.call(length, &[content, cells_here]);
    let known = m.fx.lit(if given == Given::Proved { 2 } else { 3 });
    let nat = m.nat();
    let same_ty = m.fx.eq_of(nat, measured, known);
    let same = m.fx.erased("same", same_ty);

    let empty = m.uninit_of(word);
    let given = match given {
        Given::Two => m.fx.b.list(content, &[empty, empty]),
        Given::Three => m.fx.b.list(content, &[empty, empty, empty]),
        Given::RepeatTwo => {
            let count = m.fx.lit(2);
            m.fx.b.repeat(content, empty, count)
        }
        Given::RepeatThree => {
            let count = m.fx.lit(3);
            m.fx.b.repeat(content, empty, count)
        }
        Given::Unknown | Given::Proved => m.fx.var(2),
        Given::OtherElement => m.fx.var(1),
    };
    let given = m.fx.here(given);
    let body = m.fx.call(take, &[given]);
    let unit = m.unit();
    let f = m.func("f", &[cells, others, same], unit, body, false);
    m.case(f)
}

#[test]
fn a_list_of_contents_of_the_length_of_an_erased_array_passes() {
    for given in [Given::Two, Given::RepeatTwo, Given::Proved] {
        list_for_an_array(given, true).accepted();
    }
}

#[test]
fn a_list_of_contents_of_another_length_than_an_erased_array_is_refused() {
    for given in [Given::Three, Given::RepeatThree, Given::Unknown] {
        list_for_an_array(given, true).refused(Why::Mismatch);
    }
}

#[test]
fn a_list_of_contents_of_another_type_than_the_cells_of_an_array_is_refused() {
    list_for_an_array(Given::OtherElement, true).refused(Why::Mismatch);
}

#[test]
fn a_list_of_contents_for_an_array_in_the_program_is_refused() {
    for given in [Given::Two, Given::RepeatTwo, Given::Proved] {
        list_for_an_array(given, false).refused_in(Why::Mismatch);
    }
}
