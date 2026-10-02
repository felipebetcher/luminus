//! A literal of an integer type (`lang.md` 2.11): its type is `Integer` at
//! its sign and its width, and its bits are zero above the width.

use lus_core::ids::{Class, CtorId, GlobalId, TermId, TypeConId};
use lus_core::integer::{IntegerType, Sign, Width};
use lus_core::signature::GlobalKind;
use lus_core::term::{SortClass, Term};
use lus_kernel::Why;

use crate::fixture::{Case, Fx};

/// `Sign`, `Width` and `Integer` of `machine.lus`, as the signature names
/// them.
pub struct Machine {
    pub fx: Fx,
    pub sign: TypeConId,
    pub width: TypeConId,
    pub integer: GlobalId,
    pub signs: [CtorId; 2],
    pub widths: [CtorId; 4],
}

impl Machine {
    pub fn new() -> Machine {
        let mut fx = Fx::new();
        // Sign = 0 type { Unsigned, Signed };
        // Width = 0 type { W8, W16, W32, W64 };
        let sign = fx.b.declare_type_of("Sign", &[], &[], Some(Class::Zero));
        let signs = ["Unsigned", "Signed"].map(|name| fx.b.declare_ctor(sign, name, &[], &[]));
        let width = fx.b.declare_type_of("Width", &[], &[], Some(Class::Zero));
        let widths =
            ["W8", "W16", "W32", "W64"].map(|name| fx.b.declare_ctor(width, name, &[], &[]));
        // extern Integer: function (sign: Sign, width: Width) -> * Type;
        let sign_ty = fx.b.type_con(sign);
        let sign_key = fx.erased("sign", sign_ty);
        let width_ty = fx.b.type_con(width);
        let width_key = fx.erased("width", width_ty);
        let many = fx.b.sort_of(SortClass::Many);
        let integer_ty = fx.b.pi(&[sign_key, width_key], many);
        let integer = fx.declare("Integer", integer_ty, None, GlobalKind::Extern, true);
        let builtins = fx.b.signature.builtins_mut();
        builtins.integer = Some(integer);
        builtins.sign = Some(sign);
        builtins.unsigned = Some(signs[0]);
        builtins.signed = Some(signs[1]);
        builtins.width = Some(width);
        builtins.widths = widths.map(Some);
        Machine {
            fx,
            sign,
            width,
            integer,
            signs,
            widths,
        }
    }

    /// `Integer(sign, width)` at the constructors of `ty`.
    pub fn ty(&mut self, ty: IntegerType) -> TermId {
        let sign = match ty.sign {
            Sign::Unsigned => self.signs[0],
            Sign::Signed => self.signs[1],
        };
        let width = match ty.width {
            Width::W8 => self.widths[0],
            Width::W16 => self.widths[1],
            Width::W32 => self.widths[2],
            Width::W64 => self.widths[3],
        };
        let sign = self.fx.ctor(sign);
        let width = self.fx.ctor(width);
        self.fx.call(self.integer, &[sign, width])
    }

    /// The literal of `ty` with those bits, at `HERE`.
    pub fn literal(&mut self, ty: IntegerType, bits: u64) -> TermId {
        let literal = self.fx.b.add(Term::Integer(ty, bits));
        self.fx.here(literal)
    }

    /// `x: declared = literal;`
    fn defined(mut self, declared: IntegerType, literal: IntegerType, bits: u64) -> Case {
        let ty = self.ty(declared);
        let value = self.literal(literal, bits);
        let x = self.fx.define("x", ty, value, false);
        let info = self.fx.info();
        self.fx.case(info, x)
    }
}

const fn of(sign: Sign, width: Width) -> IntegerType {
    IntegerType { sign, width }
}

const I8: IntegerType = of(Sign::Signed, Width::W8);
const U8: IntegerType = of(Sign::Unsigned, Width::W8);
const U16: IntegerType = of(Sign::Unsigned, Width::W16);

#[test]
fn a_literal_has_the_integer_type_of_its_sign_and_its_width() {
    for sign in [Sign::Unsigned, Sign::Signed] {
        for width in Width::ALL {
            let ty = of(sign, width);
            Machine::new().defined(ty, ty, 1).accepted();
        }
    }
}

#[test]
fn a_literal_of_another_sign_is_refused() {
    Machine::new().defined(U8, I8, 1).refused(Why::Mismatch);
}

#[test]
fn a_literal_of_another_width_is_refused() {
    Machine::new().defined(U8, U16, 1).refused(Why::Mismatch);
}

#[test]
fn every_bit_of_the_width_may_be_set() {
    Machine::new().defined(I8, I8, 0xff).accepted();
    let wide = of(Sign::Signed, Width::W64);
    Machine::new().defined(wide, wide, u64::MAX).accepted();
}

#[test]
fn a_bit_above_the_width_is_refused() {
    Machine::new()
        .defined(I8, I8, 0x100)
        .refused(Why::Malformed);
    let half = of(Sign::Unsigned, Width::W32);
    Machine::new()
        .defined(half, half, 1 << 32)
        .refused(Why::Malformed);
}

#[test]
fn a_literal_is_refused_where_the_signature_names_no_integer() {
    let mut machine = Machine::new();
    machine.fx.b.signature.builtins_mut().widths[0] = None;
    machine.defined(U8, U8, 1).refused(Why::Malformed);
    let mut machine = Machine::new();
    machine.fx.b.signature.builtins_mut().signed = None;
    machine.defined(I8, I8, 1).refused(Why::Malformed);
    let mut machine = Machine::new();
    machine.fx.b.signature.builtins_mut().integer = None;
    machine.defined(U8, U8, 1).refused(Why::Malformed);
}

/// `Is: function (0 n: Integer(.Unsigned, .W8)) -> Type` an extern,
/// `given: Is(a)` an extern, and `x: Is(b) = given;`: the two literals
/// are compared.
fn compared(a: (IntegerType, u64), b: (IntegerType, u64)) -> Case {
    let mut machine = Machine::new();
    let byte = machine.ty(U8);
    let n = machine.fx.erased("n", byte);
    let sort = machine.fx.sort();
    let family = machine.fx.b.pi(&[n], sort);
    let is = machine
        .fx
        .declare("Is", family, None, GlobalKind::Extern, true);
    let first = machine.fx.b.add(Term::Integer(a.0, a.1));
    let of_first = machine.fx.call(is, &[first]);
    let given = machine
        .fx
        .declare("given", of_first, None, GlobalKind::Extern, true);
    let second = machine.fx.b.add(Term::Integer(b.0, b.1));
    let of_second = machine.fx.call(is, &[second]);
    let value = machine.fx.b.global(given);
    let value = machine.fx.here(value);
    let x = machine.fx.define("x", of_second, value, true);
    let info = machine.fx.info();
    machine.fx.case(info, x)
}

#[test]
fn two_literals_of_one_type_and_the_same_bits_are_equal() {
    compared((U8, 7), (U8, 7)).accepted();
}

#[test]
fn two_literals_of_other_bits_are_not_equal() {
    compared((U8, 7), (U8, 8)).refused(Why::Mismatch);
}
