//! A literal of an integer type (`lang.md` 2.11): its type is `FixedInteger` at
//! its sign and its width, and its bits are zero above the width.

use lus_core::ids::{CtorId, GlobalId, TermId, TypeConId};
use lus_core::integer::{IntegerType, Sign, Width};
use lus_core::library::Known;
use lus_core::signature::GlobalKind;
use lus_core::term::Term;
use lus_kernel::Why;

use crate::fixture::{Case, Fx};

/// `Sign`, `Width` and `FixedInteger` of `fixed_integers.lus`, as the signature names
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
        let fx = Fx::new();
        // The fixture declares them as `fixed_integers.lus` does.
        let known = *fx.b.signature.builtins();
        let missing = "the fixture declares the integer types";
        let sign = known.type_con(Known::FixedIntegersSign).expect(missing);
        let width = known.type_con(Known::FixedIntegersWidth).expect(missing);
        let integer = known
            .global(Known::FixedIntegersFixedInteger)
            .expect(missing);
        let signs = [
            known.ctor(Known::FixedIntegersSignUnsigned),
            known.ctor(Known::FixedIntegersSignSigned),
        ]
        .map(|ctor| ctor.expect(missing));
        let widths = known.ctors(Known::WIDTHS).map(|ctor| ctor.expect(missing));
        Machine {
            fx,
            sign,
            width,
            integer,
            signs,
            widths,
        }
    }

    /// `FixedInteger(sign, width)` at the constructors of `ty`.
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
    machine
        .fx
        .b
        .signature
        .builtins_mut()
        .clear(Known::FixedIntegersWidthBits8);
    machine.defined(U8, U8, 1).refused(Why::Malformed);
    let mut machine = Machine::new();
    machine
        .fx
        .b
        .signature
        .builtins_mut()
        .clear(Known::FixedIntegersSignSigned);
    machine.defined(I8, I8, 1).refused(Why::Malformed);
    let mut machine = Machine::new();
    machine
        .fx
        .b
        .signature
        .builtins_mut()
        .clear(Known::FixedIntegersFixedInteger);
    machine.defined(U8, U8, 1).refused(Why::Malformed);
}

/// `Is: function (ghost n: FixedInteger(.Unsigned, .Bits8)) -> Type` an extern,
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
