//! The leaves and the layout of an array (`lang.md` 2.10 and 5), on core
//! terms made by hand with `lus_core::testing`: an array is its element once
//! per element, a record holds one in place, and one whose length runs has
//! no layout as a value.
//!
//! The scope of every test holds one variable, `n: Natural`.

use lus_backend::lower::NoLayout;
use lus_backend::lower::judge::{Context, Env, Judge, Local, Value};
use lus_backend::lower::leaves::{LeafError, Leaves};
use lus_backend::rir::verify::verify;
use lus_backend::rir::{Lay, Ty};
use lus_core::testing::Prelude;
use lus_kernel::Kernel;
use lus_kernel::eval::eval;
use lus_term::check::CheckInfo;
use lus_term::ids::{Class, Lvl, Mark, Name, TermId};
use lus_term::library::{Found, Known};
use lus_term::term::{SortClass, Written};

/// How many variables the scope has.
const SCOPE: u32 = 1;

/// The prelude with `u64` as `fixed_integers.lus` defines it, `FixedInteger(.Unsigned,
/// .Bits64)`. The backend's table and the kernel know `FixedInteger`, its
/// sign and its width by the builtins.
struct Hand {
    p: Prelude,
    u64_ty: TermId,
}

impl Hand {
    fn new() -> Hand {
        let mut p = Prelude::new(true);
        let b = &mut p.b;
        let sign = b.declare_type_of("Sign", &[], &[], Some(Class::Zero));
        let unsigned = b.declare_ctor(sign, "Unsigned", &[], &[]);
        let width = b.declare_type_of("Width", &[], &[], Some(Class::Zero));
        let w64 = b.declare_ctor(width, "Bits64", &[], &[]);
        // extern Integer: function (sign: Sign, width: Width) -> free Type;
        let (sign_ty, width_ty) = (b.type_con(sign), b.type_con(width));
        let params = [
            b.written(Written::None, "sign", sign_ty),
            b.written(Written::None, "width", width_ty),
        ];
        let many = b.sort_of(SortClass::Many);
        let former_ty = b.pi(&params, many);
        let integer = b.declare("FixedInteger", former_ty);
        let head = b.global(integer);
        let keys = [b.ctor(unsigned), b.ctor(w64)];
        let u64_ty = b.app(head, &keys);
        // The checker gives a declared type a size when it knows it by name
        // (`lang.md` 3.3), and the backend's table its layout.
        let builtins = b.signature.builtins_mut();
        builtins.set(Known::FixedIntegersFixedInteger, Found::Global(integer));
        builtins.set(Known::FixedIntegersSign, Found::Type(sign));
        builtins.set(Known::FixedIntegersWidth, Found::Type(width));
        builtins.set(Known::FixedIntegersSignUnsigned, Found::Ctor(unsigned));
        builtins.set(Known::FixedIntegersWidthBits64, Found::Ctor(w64));
        Hand { p, u64_ty }
    }

    /// `Array(elem, count)` of a closed count.
    fn array(&mut self, elem: TermId, count: u64) -> TermId {
        let length = self.p.b.nat_lit(count);
        self.p.b.array(elem, length)
    }

    /// `(len: u64, buf: field)`.
    fn record(&mut self, field: TermId) -> TermId {
        let len = self.p.b.binder(Mark::Many, "len", self.u64_ty);
        let buf = self.p.b.binder(Mark::Many, "buf", field);
        self.p.b.tuple_ty(&[len, buf])
    }
}

/// The kernel of a test over the terms of a hand, its scope of one `n:
/// Natural`, and the table it asks.
struct Asked<'k> {
    judge: Judge<'k>,
    names: &'k dyn Fn(Name) -> String,
    cx: Context,
    table: Leaves,
}

impl<'k> Asked<'k> {
    fn new(hand: &'k Hand, info: &'k CheckInfo, names: &'k dyn Fn(Name) -> String) -> Self {
        let mut judge = Kernel::new(&hand.p.b.store, &hand.p.b.signature, info);
        let natural = eval(&mut judge, &Env::new(), hand.p.nat_ty).expect("`Natural` evaluates");
        let cx = Context::new().erased().push(Local {
            ty: natural,
            definition: None,
        });
        let mut table = Leaves::new();
        table.declare_types(&hand.p.b.signature);
        Asked {
            judge,
            names,
            cx,
            table,
        }
    }

    /// The values of these terms in the scope.
    fn values(&mut self, terms: &[TermId]) -> Vec<Value> {
        let scope = Env::new().extend(
            &(0..SCOPE)
                .map(|level| Value::var(Lvl(level)))
                .collect::<Vec<_>>(),
        );
        terms
            .iter()
            .map(|term| eval(&mut self.judge, &scope, *term).expect("the term evaluates"))
            .collect()
    }

    fn leaves(&mut self, ty: &Value) -> Result<Vec<Ty>, LeafError> {
        self.table
            .leaves_of(&mut self.judge, self.names, &self.cx, ty)
    }

    fn lay(&mut self, ty: &Value) -> Result<Lay, LeafError> {
        self.table.lay_of(&mut self.judge, self.names, &self.cx, ty)
    }

    fn held(&mut self, ty: &Value) -> Result<Vec<bool>, LeafError> {
        self.table
            .held_leaves(&mut self.judge, self.names, &self.cx, ty)
    }

    fn index(&mut self, ty: &Value, field: u32) -> Option<u32> {
        self.table
            .field_index(&mut self.judge, self.names, &self.cx, ty, field)
            .expect("the record has a layout")
    }
}

/// Runs `test` on a kernel over the hand, with the values of `terms`.
fn asking(hand: Hand, terms: &[TermId], test: impl FnOnce(&mut Asked<'_>, Vec<Value>)) {
    let info = CheckInfo::default();
    let names = |name: Name| hand.p.b.text(name);
    let mut asked = Asked::new(&hand, &info, &names);
    let values = asked.values(terms);
    test(&mut asked, values);
}

#[test]
fn an_array_is_its_element_once_per_element() {
    let mut h = Hand::new();
    let u64_ty = h.u64_ty;
    let words = h.array(u64_ty, 3);
    let pair = h.array(u64_ty, 2);
    let square = h.array(pair, 2);
    let empty = h.array(u64_ty, 0);
    asking(h, &[words, square, empty], |run, v| {
        assert_eq!(run.leaves(&v[0]).ok(), Some(vec![Ty::I64; 3]));
        assert_eq!(run.lay(&v[0]).ok(), Some(Lay::array(Lay::Leaf(Ty::I64), 3)));
        assert_eq!(run.leaves(&v[1]).ok(), Some(vec![Ty::I64; 4]));
        assert_eq!(
            run.lay(&v[1]).ok(),
            Some(Lay::array(Lay::array(Lay::Leaf(Ty::I64), 2), 2))
        );
        // `Array(u64, 0)` has no size (`lang.md` 3.3): it holds no leaf, and
        // alone it has no layout. As a field it keeps its alignment, which the
        // build case `empty_array_field` holds against C.
        assert_eq!(run.leaves(&v[2]).ok(), Some(Vec::new()));
        assert!(matches!(
            run.lay(&v[2]),
            Err(LeafError::NoLayout(NoLayout::NoSize))
        ));
        assert!(run.table.builder().program().layouts.is_empty());
    });
}

#[test]
fn an_array_whose_length_runs_has_no_layout_at_a_local_or_in_a_record() {
    let mut h = Hand::new();
    let u64_ty = h.u64_ty;
    let n = h.p.b.var(0);
    let open = h.p.b.array(u64_ty, n);
    // (len: u64, buf: Array(u64, n)), an entry of a tuple: `n` stands under
    // the field before it.
    let n = h.p.b.var(1);
    let field = h.p.b.array(u64_ty, n);
    let record = h.record(field);
    asking(h, &[open, record], |run, v| {
        for value in &v {
            let leaves = run.leaves(value);
            assert!(
                matches!(leaves, Err(LeafError::NoLayout(NoLayout::LengthRuns(_)))),
                "{leaves:?}"
            );
            let lay = run.lay(value);
            assert!(
                matches!(lay, Err(LeafError::NoLayout(NoLayout::LengthRuns(_)))),
                "{lay:?}"
            );
        }
    });
}

#[test]
fn a_record_holds_an_array_in_place() {
    let mut h = Hand::new();
    let u64_ty = h.u64_ty;
    let field = h.array(u64_ty, 4);
    let record = h.record(field);
    // An array far longer than a list of values still has a layout.
    let big = h.array(u64_ty, 1_000_000);
    let field = h.array(u64_ty, 1_000_000);
    let big_record = h.record(field);
    asking(h, &[record, big, big_record], |run, v| {
        assert_eq!(run.leaves(&v[0]).ok(), Some(vec![Ty::I64; 5]));
        let Ok(Lay::Struct(id)) = run.lay(&v[0]) else {
            panic!("a word and an array are a struct in memory");
        };
        let layout = run
            .table
            .builder()
            .program()
            .layout(id)
            .cloned()
            .expect("the struct");
        assert_eq!(
            layout.fields,
            vec![Lay::Leaf(Ty::I64), Lay::array(Lay::Leaf(Ty::I64), 4)]
        );
        assert_eq!(run.index(&v[0], 1), Some(1));
        // A list of a million values is past what a value lists: the array is
        // held in memory, and its value is the address of the block.
        assert_eq!(run.leaves(&v[1]).ok(), Some(vec![Ty::Ptr]));
        assert_eq!(run.held(&v[1]).ok(), Some(vec![true]));
        assert_eq!(
            run.lay(&v[1]).ok(),
            Some(Lay::array(Lay::Leaf(Ty::I64), 1_000_000))
        );
        assert_eq!(run.leaves(&v[2]).ok(), Some(vec![Ty::I64, Ty::Ptr]));
        assert_eq!(run.held(&v[2]).ok(), Some(vec![false, true]));
        assert_eq!(run.held(&v[0]).ok(), Some(vec![false; 5]));
        assert!(matches!(run.lay(&v[2]), Ok(Lay::Struct(_))));
        assert_eq!(run.index(&v[2], 1), Some(1));
        assert_eq!(verify(run.table.builder().program()), Ok(()));
    });
}
