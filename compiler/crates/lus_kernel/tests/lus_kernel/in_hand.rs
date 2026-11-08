//! An array the program has in hand (`lang.md` 2.10): a local held in the
//! program names the list of the contents of its cells, every one full, so
//! `held` of the prelude proves `Filled` of it (`lang.md` 3.1). A local that
//! is closed, as the parameter of an erased function is, holds a list of
//! contents nothing is known of. A top-level constant is in hand by its
//! name, and a top-level definition of class `ghost` is not. A call that is a
//! term is in hand where a global that runs is given values. Each judgment
//! on a local is asked under that one local.

use lus_core::testing::Memory;
use lus_kernel::eval::eval;
use lus_kernel::typing::{Closedness, Context, Local};
use lus_kernel::value::Env;
use lus_kernel::{Kernel, Why};
use lus_term::check::CheckInfo;
use lus_term::ids::{GlobalId, Mark, TermId, TypeConId};
use lus_term::library::{Found, Known};
use lus_term::signature::GlobalKind;
use lus_term::term::{PiClass, SortClass, Unfold};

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

        // Filled: function (T: Type, value: T) -> ghost Type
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
                    .map_or(0, |decl| store.telescope_len(decl.own_params));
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

/// A closed local is held at `ghost`: a parameter of an erased function, which a
/// caller gives any list of contents, `[.Uninitialized; 8]` among them.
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

/// A top-level definition of class `ghost` is no value in the program, so it is
/// no constant and is not in hand (`lang.md` 2.15).
#[test]
fn a_top_level_definition_of_class_zero_is_not_filled() {
    assert_eq!(
        Fx::constant_filled(SortClass::Zero, false),
        Err(Why::Evidence)
    );
}

/// How `f` of `held(Array(Byte, 8), f(..))` is declared, an `external` in
/// each case but `Local`.
#[derive(Clone, Copy)]
enum Callee {
    /// `function (x: Array(Byte, 8)) -> Array(Byte, 8)`.
    Runs,
    /// The same, written `ghost function`.
    Erased,
    /// The same, written `tracked function`.
    Tracked,
    /// `function (x: ghost Array(Byte, 8)) -> Array(Byte, 8)`.
    ZeroBinder,
    /// `function (T: Type, x: T) -> T`, at `Array(Byte, 8)`.
    Unknown,
    /// `function (T: free Type, x: T) -> T`, at `Array(Byte, 8)`.
    Generic,
    /// `function (x: Array(Byte, 8), k: FixedInteger) -> Array(Byte, 8)`, given
    /// `k`, which is closed.
    Integer,
    /// `function (x: Array(Byte, 8)) -> (a: Array(Byte, 8), k: FixedInteger)`,
    /// read at its field `a`.
    Field,
    /// A local `f: ghost function (x: Array(Byte, 8)) -> Array(Byte, 8)`, whose
    /// call is a term.
    Local,
}

impl Fx {
    /// What the kernel says of `held(Array(Byte, 8), f(.., x))` as a proof of
    /// `Filled`, under `[f, x, k]`: `f` the local of [`Callee::Local`], `x`
    /// in hand where `in_hand` holds and closed otherwise, and `k: FixedInteger`
    /// closed.
    fn call_filled(callee: Callee, in_hand: bool) -> Result<(), Why> {
        let mut fx = Fx::new();
        let word = fx.word;
        let b = &mut fx.m.b;
        let many = b.sort_of(SortClass::Many);
        let integer = b.declare_global(
            "FixedInteger",
            many,
            None,
            Unfold::Transparent,
            GlobalKind::Extern,
        );
        b.signature
            .builtins_mut()
            .set(Known::FixedIntegersFixedInteger, Found::Global(integer));
        let integer = b.global(integer);
        let x = b.binder(Mark::Many, "x", word);
        let erased = b.pi_of(&[x], word, PiClass::Zero);
        let ty = match callee {
            Callee::Runs | Callee::Local => b.pi(&[x], word),
            Callee::Erased => erased,
            Callee::Tracked => b.tracked_pi(&[x], word),
            Callee::ZeroBinder => {
                let x = b.erased("x", word);
                b.pi(&[x], word)
            }
            Callee::Unknown | Callee::Generic => {
                let sort = match callee {
                    Callee::Unknown => b.sort(),
                    _ => b.sort_of(SortClass::Many),
                };
                let t = b.erased("T", sort);
                let of = b.var(0);
                let x = b.binder(Mark::Many, "x", of);
                let result = b.var(1);
                b.pi(&[t, x], result)
            }
            Callee::Integer => {
                let k = b.binder(Mark::Many, "k", integer);
                b.pi(&[x, k], word)
            }
            Callee::Field => {
                let a = b.binder(Mark::Many, "a", word);
                let k = b.binder(Mark::Many, "k", integer);
                let pair = b.tuple_ty(&[a, k]);
                b.pi(&[x], pair)
            }
        };
        let f = b.declare_global("f", ty, None, Unfold::Transparent, GlobalKind::Extern);
        // Under [f, x, k].
        let head = match callee {
            Callee::Local => b.var(2),
            _ => b.global(f),
        };
        let (x, k) = (b.var(1), b.var(0));
        let args = match callee {
            Callee::Unknown | Callee::Generic => vec![word, x],
            Callee::Integer => vec![x, k],
            _ => vec![x],
        };
        let mut call = b.app(head, &args);
        if let Callee::Field = callee {
            call = b.proj(call, 0, "a");
        }
        let held = b.global(fx.held);
        let proof = b.app(held, &[word, call]);
        let info = fx.info();
        let mut kernel = Kernel::new(&fx.m.b.store, &fx.m.b.signature, &info);
        let mut locals = Vec::new();
        for (ty, closedness) in [
            (erased, Closedness::ByType),
            (
                word,
                if in_hand {
                    Closedness::ByType
                } else {
                    Closedness::Closed
                },
            ),
            (integer, Closedness::Closed),
        ] {
            locals.push((
                eval(&mut kernel, &Env::new(), ty).expect("a type"),
                closedness,
            ));
        }
        let mut cx = Context::new();
        for (ty, closedness) in locals {
            cx = cx.push_as(
                Local {
                    ty,
                    definition: None,
                },
                closedness,
            );
        }
        lus_kernel::typing::type_of(&mut kernel, &cx, proof)
            .map(|_| ())
            .map_err(|refusal| refusal.why)
    }
}

/// A function that runs, given values, gives values (`lang.md` 2.10): its
/// call is in hand, and `held` proves `Filled` of it.
#[test]
fn a_call_of_a_function_that_runs_given_values_is_filled() {
    assert_eq!(Fx::call_filled(Callee::Runs, true), Ok(()));
    assert_eq!(Fx::call_filled(Callee::Generic, true), Ok(()));
}

/// A field in the program of such a call is in hand, as a field of a name
/// is.
#[test]
fn a_field_of_a_call_given_values_is_filled() {
    assert_eq!(Fx::call_filled(Callee::Field, true), Ok(()));
}

/// An argument for a binder held at `ghost` is not looked at, and one of an
/// integer type is given whatever it is.
#[test]
fn an_argument_at_zero_or_of_an_integer_type_is_not_asked_in_hand() {
    assert_eq!(Fx::call_filled(Callee::ZeroBinder, false), Ok(()));
    assert_eq!(Fx::call_filled(Callee::Integer, true), Ok(()));
}

/// An argument for a binder held in the program that is no value in hand
/// makes the call none: `id(cells)` with `cells` held at `ghost`.
#[test]
fn a_call_given_a_value_not_in_hand_is_not_filled() {
    assert_eq!(Fx::call_filled(Callee::Runs, false), Err(Why::Evidence));
    assert_eq!(Fx::call_filled(Callee::Field, false), Err(Why::Evidence));
}

/// A `ghost` or a `tracked` function runs nothing, and a result declared of a
/// class not known, as `absurd`'s and `cast`'s, is out though the call is
/// at a type of class `free`.
#[test]
fn a_call_of_a_function_that_runs_nothing_or_of_no_known_class_is_not_filled() {
    assert_eq!(Fx::call_filled(Callee::Erased, true), Err(Why::Evidence));
    assert_eq!(Fx::call_filled(Callee::Tracked, true), Err(Why::Evidence));
    assert_eq!(Fx::call_filled(Callee::Unknown, true), Err(Why::Evidence));
}

/// The callee is a global name: a call of a local function is none.
#[test]
fn a_call_of_a_local_function_is_not_filled() {
    assert_eq!(Fx::call_filled(Callee::Local, true), Err(Why::Evidence));
}
