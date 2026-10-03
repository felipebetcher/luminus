//! Whether every cell of every array in a value is full, by the rules of
//! `lang.md` 3.1, "`Filled`": the type says whether the value holds an
//! array, and the value is read as far as it is written.

use lus_core::check::CheckInfo;
use lus_core::ids::{GlobalId, Mark, TermId, TypeConId};
use lus_core::signature::GlobalKind;
use lus_core::term::{SortClass, Unfold};
use lus_core::testing::Memory;
use lus_kernel::Kernel;
use lus_kernel::Why;
use lus_kernel::eval::eval;
use lus_kernel::typing::Context;
use lus_kernel::value::Env;

/// The declarations the rules name, and `Filled`.
struct Fx {
    m: Memory,
    filled: GlobalId,
}

impl Fx {
    fn new() -> Fx {
        let mut m = Memory::new();
        let sort = m.b.sort();
        let t = m.b.erased("T", sort);
        let of = m.b.var(0);
        let value = m.b.erased("value", of);
        let zero = m.b.sort_of(SortClass::Zero);
        let ty = m.b.pi(&[t, value], zero);
        let filled =
            m.b.declare_global("Filled", ty, None, Unfold::Transparent, GlobalKind::Extern);
        m.b.signature.builtins_mut().filled = Some(filled);
        Fx { m, filled }
    }

    /// `Array(elem, count)`.
    fn array(&mut self, elem: TermId, count: u64) -> TermId {
        let count = self.m.b.nat_lit(count);
        self.m.b.array(elem, count)
    }

    /// A value of `ty` nothing is known of.
    fn some(&mut self, name: &str, ty: TermId) -> TermId {
        let id = self.m.b.declare(name, ty);
        self.m.b.global(id)
    }

    /// `append: function (T: Type, left: List(T), right: List(T)) -> List(T)`.
    fn append(&mut self) -> GlobalId {
        let b = &mut self.m.b;
        let sort = b.sort();
        let t = b.erased("T", sort);
        let list = b.type_con(self.m.list);
        let elem = b.var(0);
        let left_ty = b.app(list, &[elem]);
        let left = b.erased("left", left_ty);
        let elem = b.var(1);
        let right_ty = b.app(list, &[elem]);
        let right = b.erased("right", right_ty);
        let elem = b.var(2);
        let result = b.app(list, &[elem]);
        let ty = b.pi(&[t, left, right], result);
        let append = b.declare("append", ty);
        b.signature.builtins_mut().append = Some(append);
        append
    }

    /// `function (value: ty) -> Filled(ty, value)`: every value of `ty`.
    fn every(&mut self, ty: TermId) -> TermId {
        let binder = self.m.b.binder(Mark::Many, "value", ty);
        let head = self.m.b.global(self.filled);
        let value = self.m.b.var(0);
        let body = self.m.b.app(head, &[ty, value]);
        self.m.b.pi(&[binder], body)
    }

    fn info(&self) -> CheckInfo {
        let store = &self.m.b.store;
        let signature = &self.m.b.signature;
        let positive_params = (0..signature.type_con_count())
            .map(|index| {
                let params = signature
                    .type_con(TypeConId::new(index))
                    .map_or(0, |decl| store.telescope_len(decl.params));
                vec![false; params as usize]
            })
            .collect();
        CheckInfo {
            positive_params,
            ..CheckInfo::default()
        }
    }

    /// What `Filled` says of the closed `value` of the closed type `ty`,
    /// with the closed hypotheses `facts`.
    fn filled(&self, ty: TermId, value: TermId, facts: &[TermId]) -> Result<bool, Why> {
        let info = self.info();
        let mut kernel = Kernel::new(&self.m.b.store, &self.m.b.signature, &info);
        let answer = eval(&mut kernel, &Env::new(), ty).and_then(|ty| {
            let value = eval(&mut kernel, &Env::new(), value)?;
            let mut known = Vec::new();
            for &fact in facts {
                known.push(eval(&mut kernel, &Env::new(), fact)?);
            }
            lus_kernel::filled::filled(&mut kernel, &Context::new(), &ty, &value, &known)
        });
        answer.map_err(|refusal| refusal.why)
    }
}

/// A type that stays a name, a definition that is not unfolded, has no
/// layout that is known: it may be an array, and here it is one. Nothing is
/// decided of a value of it without a fact (`lang.md` 3.1).
#[test]
fn a_type_that_is_not_unfolded_may_hold_an_array() {
    let mut fx = Fx::new();
    let body = fx.array(fx.m.u64_ty, 2);
    let many = fx.m.b.sort_of(SortClass::Many);
    let hidden =
        fx.m.b
            .declare_global("Hidden", many, Some(body), Unfold::Opaque, GlobalKind::Def);
    let ty = fx.m.b.global(hidden);
    let value = fx.some("cells", ty);
    assert_eq!(fx.filled(ty, value, &[]), Ok(false));
    // A declared type holds none.
    let value = fx.some("word", fx.m.u64_ty);
    assert_eq!(fx.filled(fx.m.u64_ty, value, &[]), Ok(true));
}

/// `Nest(X) = type { Stop(x: X), More(next: Nest(Array(X, 1))) }`: the field
/// `next` of `Nest(u64)` is a `Nest(Array(u64, 1))`, whose field `x` is an
/// array. The former met again at other arguments is no cycle.
#[test]
fn a_former_met_again_at_other_arguments_may_hold_an_array() {
    let mut fx = Fx::new();
    let sort = fx.m.b.sort();
    let x = fx.m.b.erased("X", sort);
    let nest = fx.m.b.declare_type("Nest", &[x], &[]);
    let held = fx.m.b.var(0);
    let field = fx.m.b.binder(Mark::Many, "x", held);
    fx.m.b.declare_ctor(nest, "Stop", &[field], &[]);
    let param = fx.m.b.var(0);
    let one = fx.m.b.nat_lit(1);
    let inner = fx.m.b.array(param, one);
    let head = fx.m.b.type_con(nest);
    let next = fx.m.b.app(head, &[inner]);
    let field = fx.m.b.binder(Mark::Many, "next", next);
    fx.m.b.declare_ctor(nest, "More", &[field], &[]);
    let head = fx.m.b.type_con(nest);
    let ty = fx.m.b.app(head, &[fx.m.u64_ty]);
    let value = fx.some("nest", ty);
    assert_eq!(fx.filled(ty, value, &[]), Ok(false));
    // The same former at the same arguments is a cycle, and holds no array.
    let sort = fx.m.b.sort();
    let x = fx.m.b.erased("X", sort);
    let chain = fx.m.b.declare_type("Chain", &[x], &[]);
    fx.m.b.declare_ctor(chain, "End", &[], &[]);
    let held = fx.m.b.var(0);
    let field = fx.m.b.binder(Mark::Many, "x", held);
    let head = fx.m.b.type_con(chain);
    let param = fx.m.b.var(1);
    let rest = fx.m.b.app(head, &[param]);
    let next = fx.m.b.binder(Mark::Many, "next", rest);
    fx.m.b.declare_ctor(chain, "Link", &[field, next], &[]);
    let head = fx.m.b.type_con(chain);
    let ty = fx.m.b.app(head, &[fx.m.u64_ty]);
    let value = fx.some("chain", ty);
    assert_eq!(fx.filled(ty, value, &[]), Ok(true));
}

/// `contents(items)` is full at every cell, and each value of `items` is
/// filled where a fact says it of every value of the element type, even
/// when `items` is not written out (`lang.md` 3.1). A fact of another type
/// says nothing.
#[test]
fn every_value_of_contents_is_filled_by_a_fact_of_its_type() {
    let mut fx = Fx::new();
    let row = fx.array(fx.m.u64_ty, 1);
    let ty = fx.array(row, 2);
    let rows = fx.m.list_of(row);
    let items = fx.some("items", rows);
    let value = fx.m.cells_of(row, items);
    assert_eq!(fx.filled(ty, value, &[]), Ok(false));
    let solid = fx.every(row);
    assert_eq!(fx.filled(ty, value, &[solid]), Ok(true));
    let other = fx.array(fx.m.u64_ty, 2);
    let other = fx.every(other);
    assert_eq!(fx.filled(ty, value, &[other]), Ok(false));
}

/// A fact answers for an array only where it is stated at an array of the
/// same element type. In the library `Filled` at `List(Content(U))` holds
/// of every list, since a `0 type` holds no array: it says nothing of the
/// cells of the same list read as an `Array(U, n)`.
#[test]
fn a_fact_answers_for_cells_only_at_their_type() {
    let mut fx = Fx::new();
    let row = fx.array(fx.m.u64_ty, 1);
    let ty = fx.array(row, 1);
    let cell = fx.m.cell_of(row);
    let list = fx.m.list_of(cell);
    let xs = fx.some("xs", list);
    let ys = fx.some("ys", list);
    let head = fx.m.b.global(fx.filled);
    let at_list = fx.m.b.app(head, &[list, xs]);
    assert_eq!(fx.filled(ty, xs, &[at_list]), Ok(false));
    // Stated at the array, the fact answers for a part of a longer list.
    let head = fx.m.b.global(fx.filled);
    let at_xs = fx.m.b.app(head, &[ty, xs]);
    let head = fx.m.b.global(fx.filled);
    let at_ys = fx.m.b.app(head, &[ty, ys]);
    let two = fx.array(row, 2);
    let append = fx.append();
    let head = fx.m.b.global(append);
    let both = fx.m.b.app(head, &[cell, xs, ys]);
    assert_eq!(fx.filled(two, both, &[at_xs, at_ys]), Ok(true));
    let head = fx.m.b.global(fx.filled);
    let ys_at_list = fx.m.b.app(head, &[list, ys]);
    assert_eq!(fx.filled(two, both, &[at_xs, ys_at_list]), Ok(false));
}
