//! Arrays and lists: the typing of an array type, of a list literal and of a
//! repeat, a list of contents where an array is expected, and the class of
//! an array (`lang.md` 2.10, 2.11).
//!
//! Each case is built twice, once with the rule broken and once kept.

use lus_core::ids::{Class, GlobalId, TermId, TypeConId};
use lus_core::library::Found;
use lus_core::library::Known;
use lus_core::signature::GlobalKind;
use lus_core::term::{Binder, SortClass, Written};
use lus_kernel::Why;

use crate::fixture::{Case, Fx};

/// The fixture with the declarations of the prelude and `memory.lus` that the
/// memory terms are read against.
pub(crate) struct Mem {
    pub(crate) fx: Fx,
    pub(crate) uninit: lus_core::ids::CtorId,
    pub(crate) content: TypeConId,
    pub(crate) list: TypeConId,
    pub(crate) unit_ty: TypeConId,
}

impl Mem {
    pub(crate) fn new() -> Mem {
        let mut fx = Fx::new();
        let many = fx.b.sort_of(SortClass::Many);
        let str_ty = fx.declare("Text", many, None, GlobalKind::Extern, false);
        // List = ghost type (T: Type) { Nil; Prepend(head: T, tail: List(T)); };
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
        let cons = fx.b.declare_ctor(list, "Prepend", &[head, tail], &[]);

        // replicate: function (T: Type, count: Natural, item: T) -> List(T)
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

        let builtins = fx.b.signature.builtins_mut();
        builtins.set(Known::EffectsStr, Found::Global(str_ty));
        builtins.set(Known::PreludeList, Found::Type(list));
        builtins.set(Known::PreludeListCtorNil, Found::Ctor(nil));
        builtins.set(Known::PreludeListCtorCons, Found::Ctor(cons));
        builtins.set(Known::PreludeReplicate, Found::Global(replicate));
        let (Some(init), Some(uninit)) = (
            builtins.ctor(Known::PreludeContentCtorInit),
            builtins.ctor(Known::PreludeContentCtorUninit),
        ) else {
            panic!("the fixture has Content");
        };
        // The `Unit` of the fixture that runs, a `free type`: the prelude's is
        // a claim, and a function that gives it is erased.
        let Some(unit_ty) = fx.b.signature.ctor(fx.unit).map(|decl| decl.type_con) else {
            panic!("the fixture has unit");
        };
        let content = match fx.b.signature.ctor(init) {
            Some(decl) => decl.type_con,
            None => panic!("the fixture has .Initialized"),
        };
        fx.b.signature
            .builtins_mut()
            .set(Known::PreludeContent, Found::Type(content));
        Mem {
            fx,
            uninit,
            content,
            list,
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

    /// `Content(elem)`.
    pub(crate) fn content_of(&mut self, elem: TermId) -> TermId {
        self.fx.type_app(self.content, &[elem])
    }

    /// `.Uninitialized` at `Content(elem)`.
    pub(crate) fn uninit_of(&mut self, elem: TermId) -> TermId {
        self.fx.ctor_app(self.uninit, &[elem])
    }

    /// `List(elem)`.
    pub(crate) fn list_of(&mut self, elem: TermId) -> TermId {
        self.fx.type_app(self.list, &[elem])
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
}

// ---- Array -------------------------------------------------------------------------------

/// `A: linear Type = Array(u64, 3)`, with the length a `u64` against a `Natural`.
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

/// `A: linear Type = Array(T, 3)` with `T` of class `ghost` against `u64`.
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

// ---- List and Repeat -----------------------------------------------------------------------

/// `xs: List(u64) = [<item>]`, with the item a `u64` against a `Natural`.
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

/// `xs: List(u64) = [7; <count>]`, with the count a `Natural` against a `u64`.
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

/// `xs: Array(u64, <count>) = [1, 2, 3]`: a list literal is a value of an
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

/// `xs: Array(u64, <count>) = [7; 3]`: a repeat is a value of an array whose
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

/// `xs: Array(u64, 1) = [1]`, with the literal's element type `Natural` against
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

// ---- the class of an array ---------------------------------------------------------------

/// `f = function (a: Array(<elem>, <count>)) -> Unit { x = a; y = a; unit }`: an
/// array has the class of its element, and the empty one is copyable
/// (`lang.md` 2.10).
fn array_used_twice(owned_element: bool, len: u64) -> Case {
    let mut m = Mem::new();
    let mut made = Vec::new();
    for _ in 0..3 {
        let elem = if owned_element {
            m.fx.b.global(m.fx.token)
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
    if owned_element && len > 0 {
        m.fx.action(f);
    }
    m.case(f)
}

#[test]
fn an_array_of_words_is_copied() {
    array_used_twice(false, 2).accepted();
}

#[test]
fn an_array_of_owned_tokens_is_used_once() {
    array_used_twice(true, 2).refused_in(Why::Marks);
}

#[test]
fn an_array_of_no_element_is_copied_whatever_its_element_is() {
    array_used_twice(true, 0).accepted();
}

// ---- the item of a repeat ---------------------------------------------------------------

/// `f = function (p: <Token or u64>) -> Array(<elem>, count) { xs = [p;
/// count]; xs }`: the one value of `p` stored in `count` cells.
fn repeat_of(owned: bool, count: u64) -> Case {
    let mut m = Mem::new();
    let elem = |m: &mut Mem| {
        if owned {
            m.fx.b.global(m.fx.token)
        } else {
            m.word()
        }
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
    if owned {
        m.fx.action(f);
    }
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

// ---- a list of contents where an array is expected ---------------------------------

/// What is given where `Array(u64, 2)` is expected.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Given {
    /// `[.Uninitialized, .Uninitialized]`, a list of two contents.
    Two,
    /// `[.Uninitialized, .Uninitialized, .Uninitialized]`, a list of three.
    Three,
    /// `[.Uninitialized; 2]`.
    RepeatTwo,
    /// `[.Uninitialized; 3]`.
    RepeatThree,
    /// `cells`, a list of contents nothing is known of.
    Unknown,
    /// `cells`, with `same: Equal(Natural, length(cells), 2)` in scope.
    Proved,
    /// `others`, a list of contents of `Unit`.
    OtherElement,
}

/// `external take: function (a: <0> Array(u64, 2)) -> Unit;` and `f = function
/// (cells: ghost List(Content(u64)), others: ghost List(Content(Unit)), same: 0
/// Eq(Natural, length(cells), <known>)) -> Unit { take(<given>) }`. With `erased`
/// the binder of `take` only mentions the array, and what it is given stands
/// in an erased position; without it the array is in the program.
fn list_for_an_array(given: Given, erased: bool) -> Case {
    let mut m = Mem::new();
    // length: function (T: Type, list: List(T)) -> Natural, with no body: it
    // computes on a closed repeat only.
    let sort = m.fx.sort();
    let t = m.fx.erased("T", sort);
    let elem = m.fx.var(0);
    let list_ty = m.list_of(elem);
    let list = m.fx.many("list", list_ty);
    let nat = m.nat();
    let length_ty = m.fx.b.pi(&[t, list], nat);
    let length =
        m.fx.declare("length", length_ty, None, GlobalKind::Extern, true);
    m.fx.b
        .signature
        .builtins_mut()
        .set(Known::PreludeLength, Found::Global(length));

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
    list_for_an_array(Given::Proved, true).accepted();
}

#[test]
fn a_list_written_out_is_as_long_as_an_erased_array_by_conversion_only() {
    // `length` has no body here, and the kernel counts no items itself
    // (`lang.md` 2.10): two items are not known to be two.
    list_for_an_array(Given::Two, true).refused(Why::Mismatch);
}

#[test]
fn a_closed_repeat_is_as_long_as_an_erased_array_by_its_count() {
    // `length` of a closed repeat is its count, read off the call and not
    // off a body (`lang.md` 2.11).
    list_for_an_array(Given::RepeatTwo, true).accepted();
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
