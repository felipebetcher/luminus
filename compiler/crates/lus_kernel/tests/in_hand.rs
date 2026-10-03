//! An array the program has in hand (`lang.md` 2.10): a local held in the
//! program names the list of the contents of its cells, every one full, so
//! `Filled` holds of it and its bytes are full (`lang.md` 3.1, 3.5). A local
//! that is closed, as the parameter of an erased function is, holds a list of
//! contents nothing is known of. Each judgment is asked under one local.

use lus_core::check::CheckInfo;
use lus_core::ids::{GlobalId, Lvl, TermId, TypeConId};
use lus_core::signature::GlobalKind;
use lus_core::term::{SortClass, Unfold};
use lus_core::testing::Memory;
use lus_kernel::Kernel;
use lus_kernel::eval::eval;
use lus_kernel::typing::{Closedness, Context, Local};
use lus_kernel::value::{Env, Value};

/// `Byte`, `to_bytes` and `Filled`, with `Array(Byte, 8)`.
struct Fx {
    m: Memory,
    to_bytes: GlobalId,
    filled: GlobalId,
    /// `Array(Byte, 8)`.
    word: TermId,
}

impl Fx {
    fn new() -> Fx {
        let mut m = Memory::new();
        let b = &mut m.b;
        let many = b.sort_of(SortClass::Many);
        let byte = b.declare_global("Byte", many, None, Unfold::Transparent, GlobalKind::Extern);
        let byte_ty = b.global(byte);

        // to_bytes: function (T: Type, item: T) -> List(Content(Byte))
        let sort = b.sort();
        let t = b.erased("T", sort);
        let item_ty = b.var(0);
        let item = b.erased("item", item_ty);
        let list = b.type_con(m.list);
        let content = b.type_con(m.cell);
        let cell = b.app(content, &[byte_ty]);
        let result = b.app(list, &[cell]);
        let ty = b.pi(&[t, item], result);
        let to_bytes = b.declare("to_bytes", ty);

        // Filled: function (T: Type, value: T) -> 0 Type
        let sort = b.sort();
        let t = b.erased("T", sort);
        let of = b.var(0);
        let value = b.erased("value", of);
        let zero = b.sort_of(SortClass::Zero);
        let ty = b.pi(&[t, value], zero);
        let filled = b.declare_global("Filled", ty, None, Unfold::Transparent, GlobalKind::Extern);

        let eight = b.nat_lit(8);
        let word = b.array(byte_ty, eight);

        let builtins = b.signature.builtins_mut();
        builtins.byte = Some(byte);
        builtins.to_bytes = Some(to_bytes);
        builtins.filled = Some(filled);
        Fx {
            m,
            to_bytes,
            filled,
            word,
        }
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

    /// One local of type `ty`, standing to the rule of closed terms as
    /// `closedness` says.
    fn under(kernel: &mut Kernel, ty: TermId, closedness: Closedness) -> Context {
        let ty = eval(kernel, &Env::new(), ty).expect("a type");
        Context::new().push_as(
            Local {
                ty,
                definition: None,
            },
            closedness,
        )
    }

    /// What `Filled(Array(Byte, 8), x)` says of the one local `x`.
    fn filled(&self, closedness: Closedness) -> bool {
        let info = self.info();
        let mut kernel = Kernel::new(&self.m.b.store, &self.m.b.signature, &info);
        let cx = Self::under(&mut kernel, self.word, closedness);
        let ty = eval(&mut kernel, &Env::new(), self.word).expect("a type");
        let local = Value::var(Lvl(0));
        lus_kernel::filled::filled(&mut kernel, &cx, &ty, &local, &[]).expect("an answer")
    }

    /// What `Valid(u64, to_bytes(x))` says of the one local `x`, eight
    /// bytes read as an integer.
    fn valid(&mut self, closedness: Closedness) -> bool {
        let head = self.m.b.global(self.to_bytes);
        let local = self.m.b.var(0);
        let bytes = self.m.b.app(head, &[self.word, local]);
        let info = self.info();
        let mut kernel = Kernel::new(&self.m.b.store, &self.m.b.signature, &info);
        let cx = Self::under(&mut kernel, self.word, closedness);
        let ty = eval(&mut kernel, cx.env(), self.m.u64_ty).expect("a type");
        let bytes = eval(&mut kernel, cx.env(), bytes).expect("bytes");
        lus_kernel::valid::valid(&mut kernel, &cx, &ty, &bytes, &[]).expect("an answer")
    }
}

#[test]
fn a_local_in_hand_is_filled() {
    let fx = Fx::new();
    assert!(fx.filled(Closedness::ByType));
}

/// A closed local is held at `0`: a parameter of an erased function, which a
/// caller gives any list of contents, `[.Uninit; 8]` among them.
#[test]
fn a_closed_local_is_not_filled() {
    let fx = Fx::new();
    assert!(!fx.filled(Closedness::Closed));
}

#[test]
fn the_bytes_of_a_local_in_hand_are_an_integer() {
    let mut fx = Fx::new();
    assert!(fx.valid(Closedness::ByType));
}

#[test]
fn the_bytes_of_a_closed_local_are_not_an_integer() {
    let mut fx = Fx::new();
    assert!(!fx.valid(Closedness::Closed));
}

/// `Filled` of a local in hand needs no fact; a fact says it of a closed one.
#[test]
fn a_fact_says_filled_of_a_closed_local() {
    let fx = Fx::new();
    let info = fx.info();
    let mut kernel = Kernel::new(&fx.m.b.store, &fx.m.b.signature, &info);
    let cx = Fx::under(&mut kernel, fx.word, Closedness::Closed);
    let ty = eval(&mut kernel, &Env::new(), fx.word).expect("a type");
    let local = Value::var(Lvl(0));
    let filled = Value::new(lus_kernel::value::ValueKind::Global(
        fx.filled,
        vec![lus_kernel::value::Elim::App(vec![
            ty.clone(),
            local.clone(),
        ])],
    ));
    let said =
        lus_kernel::filled::filled(&mut kernel, &cx, &ty, &local, &[filled]).expect("an answer");
    assert!(said);
}
