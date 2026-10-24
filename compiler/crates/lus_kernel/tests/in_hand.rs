//! An array the program has in hand (`lang.md` 2.10): a local held in the
//! program names the list of the contents of its cells, every one full, so
//! `held` of the prelude proves `Filled` of it (`lang.md` 3.1). A local that
//! is closed, as the parameter of an erased function is, holds a list of
//! contents nothing is known of. A top-level constant is in hand by its
//! name, and a top-level definition of class `0` is not. Each judgment on a
//! local is asked under that one local.

use lus_core::check::CheckInfo;
use lus_core::ids::{GlobalId, TermId, TypeConId};
use lus_core::library::{Found, Known};
use lus_core::signature::GlobalKind;
use lus_core::term::{SortClass, Unfold};
use lus_core::testing::Memory;
use lus_kernel::eval::eval;
use lus_kernel::typing::{Closedness, Context, Local};
use lus_kernel::value::Env;
use lus_kernel::{Kernel, Why};

/// `Byte`, `Filled` and `held`, with `Array(Byte, 8)`.
struct Fx {
    m: Memory,
    held: GlobalId,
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

        // Filled: function (T: Type, value: T) -> 0 Type
        let sort = b.sort();
        let t = b.erased("T", sort);
        let of = b.var(0);
        let value = b.erased("value", of);
        let zero = b.sort_of(SortClass::Zero);
        let ty = b.pi(&[t, value], zero);
        let filled = b.declare_global("Filled", ty, None, Unfold::Transparent, GlobalKind::Extern);

        // held: function (T: Type, value: T) -> Filled(T, value)
        let sort = b.sort();
        let t = b.erased("T", sort);
        let of = b.var(0);
        let value = b.erased("value", of);
        let head = b.global(filled);
        let (of, value_ty) = (b.var(1), b.var(0));
        let said = b.app(head, &[of, value_ty]);
        let ty = b.pi(&[t, value], said);
        let held = b.declare("held", ty);

        let eight = b.nat_lit(8);
        let word = b.array(byte_ty, eight);

        let builtins = b.signature.builtins_mut();
        builtins.set(Known::PreludeByte, Found::Global(byte));
        builtins.set(Known::PreludeFilled, Found::Global(filled));
        builtins.set(Known::PreludeHeld, Found::Global(held));
        Fx { m, held, word }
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

    /// Whether `held(Array(Byte, 8), x)` is a proof of `Filled` of the one
    /// local `x`.
    fn filled(&mut self, closedness: Closedness) -> bool {
        let head = self.m.b.global(self.held);
        let local = self.m.b.var(0);
        let proof = self.m.b.app(head, &[self.word, local]);
        let info = self.info();
        let mut kernel = Kernel::new(&self.m.b.store, &self.m.b.signature, &info);
        let cx = Self::under(&mut kernel, self.word, closedness);
        lus_kernel::typing::type_of(&mut kernel, &cx, proof).is_ok()
    }
}

#[test]
fn a_local_in_hand_is_filled() {
    let mut fx = Fx::new();
    assert!(fx.filled(Closedness::ByType));
}

/// A closed local is held at `0`: a parameter of an erased function, which a
/// caller gives any list of contents, `[.Uninit; 8]` among them.
#[test]
fn a_closed_local_is_not_filled() {
    let mut fx = Fx::new();
    assert!(!fx.filled(Closedness::Closed));
}

impl Fx {
    /// What the kernel says of `held(T, table)` as a proof of `Filled` of
    /// the top-level definition `table`, with `E` a type of `class`: `table:
    /// Array(E, 8) = [e; 8]` where `array` holds, and `table: E = e`
    /// otherwise. `Filled` and `held` take a type of that class.
    fn constant_filled(class: SortClass, array: bool) -> Result<(), Why> {
        let mut fx = Fx::new();
        let b = &mut fx.m.b;
        let sort = b.sort_of(class);
        let t = b.erased("T", sort);
        let of = b.var(0);
        let value = b.erased("value", of);
        let zero = b.sort_of(SortClass::Zero);
        let ty = b.pi(&[t, value], zero);
        let filled = b.declare("Filled", ty);
        let sort = b.sort_of(class);
        let t = b.erased("T", sort);
        let of = b.var(0);
        let value = b.erased("value", of);
        let head = b.global(filled);
        let (of, value_ty) = (b.var(1), b.var(0));
        let said = b.app(head, &[of, value_ty]);
        let ty = b.pi(&[t, value], said);
        let held = b.declare("held", ty);
        let builtins = b.signature.builtins_mut();
        builtins.set(Known::PreludeFilled, Found::Global(filled));
        builtins.set(Known::PreludeHeld, Found::Global(held));

        let sort = b.sort_of(class);
        let elem = b.declare("E", sort);
        let elem = b.global(elem);
        let item = b.declare("e", elem);
        let item = b.global(item);
        let (ty, body) = if array {
            let eight = b.nat_lit(8);
            let ty = b.array(elem, eight);
            let eight = b.nat_lit(8);
            (ty, b.repeat(elem, item, eight))
        } else {
            (elem, item)
        };
        let table = b.define("table", ty, body);
        let head = b.global(held);
        let name = b.global(table);
        let proof = b.app(head, &[ty, name]);
        let info = fx.info();
        let mut kernel = Kernel::new(&fx.m.b.store, &fx.m.b.signature, &info);
        lus_kernel::typing::type_of(&mut kernel, &Context::new(), proof)
            .map(|_| ())
            .map_err(|refusal| refusal.why)
    }
}

/// A top-level constant is a value in hand that is closed, and a type names
/// it by its name (`lang.md` 2.10): `held` proves `Filled` of the name.
#[test]
fn a_top_level_constant_is_filled() {
    assert_eq!(Fx::constant_filled(SortClass::Many, true), Ok(()));
    assert_eq!(Fx::constant_filled(SortClass::One, true), Ok(()));
    assert_eq!(Fx::constant_filled(SortClass::Many, false), Ok(()));
}

/// A top-level definition of class `0` is no value in the program, so it is
/// no constant and is not in hand (`lang.md` 2.15).
#[test]
fn a_top_level_definition_of_class_zero_is_not_filled() {
    assert_eq!(
        Fx::constant_filled(SortClass::Zero, false),
        Err(Why::Evidence)
    );
}
