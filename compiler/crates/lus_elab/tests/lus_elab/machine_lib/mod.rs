//! The library the tests of the operators run over (`lang.md` 2.11 and
//! 2.12): two small files. The prelude declares what the formers of
//! `machine.lus` speak of, and the functions of `Natural` and of `Integer` that no
//! test computes are declared with no body. A hole reads each by its name.
//! The machine module writes the formers and the fourteen operations as
//! `machine.lus` does.

#![allow(dead_code)]

pub const PRELUDE: &str = "\
public Unit = ghost type { public Unit };
public Empty = type { };
public Not = function (P: Type) -> Type {
    function (proof: P) -> Empty
};
public Equal = type (T: Type, left: T, right: T) { public Reflexivity: Self(left, left) };
public sym = function (T: Type, a: T, b: T, equal: a == b) -> b == a {
    match equal {
        .Reflexivity { .Reflexivity }
    }
};
public trans = function (T: Type, a: T, b: T, c: T, ab: a == b, bc: b == c) -> a == c {
    match bc {
        .Reflexivity { ab }
    }
};
public cong = function (
    A: Type,
    B: Type,
    f: ghost function (x: A) -> B,
    a: A,
    b: A,
    equal: a == b,
) -> f(a) == f(b) {
    match equal {
        .Reflexivity { .Reflexivity }
    }
};
public Natural = type {
    public Zero,
    public Successor(predecessor: Self),
};
public Integer = type {
    public NonNeg(value: Natural),
    public Neg(predecessor: Natural),
};
public NaturalLessOrEqual = type (m: Natural, n: Natural) {
    public LessOrEqualReflexive: Self(m, m),
    public LessOrEqualStep(k: Natural, rest: Self(m, k)): Self(m, .Successor(k)),
};
public NaturalLess = function (m: Natural, n: Natural) -> Type { .Successor(m) <= n };
public Decision = free type (P: ghost Type) { public Yes(proof: P), public No(refutation: Not(P)) };
public external natural_sum: function (a: Natural, b: Natural) -> Natural;
public external sub: function (a: Natural, b: Natural) -> Natural;
public external natural_product: function (a: Natural, b: Natural) -> Natural;
public external div: function (a: Natural, b: Natural) -> Natural;
public external rem: function (a: Natural, b: Natural) -> Natural;
public external pow2: function (w: Natural) -> Natural;
public Bitwise = type { public And, public Or, public Xor };
public external bitwise: function (operation: Bitwise, w: Natural, a: Natural, b: Natural) -> Natural;
public external magnitude: function (x: Integer) -> Natural;
public int_diff = function (a: Natural, b: Natural) -> Integer {
    match b {
        .Zero { .NonNeg(a) }
        .Successor(b1) {
            match a {
                .Zero { .Neg(b1) }
                .Successor(a1) { self(a1, b1) }
            }
        }
    }
};
public external int_neg: function (x: Integer) -> Integer;
public external integer_sum: function (x: Integer, y: Integer) -> Integer;
public integer_difference = function (x: Integer, y: Integer) -> Integer {
    x + int_neg(y)
};
public external integer_product: function (x: Integer, y: Integer) -> Integer;
public external int_div: function (x: Integer, y: Integer) -> Integer;
public external int_rem: function (x: Integer, y: Integer) -> Integer;
public external int_floor: function (x: Integer, m: Natural) -> Integer;
public external int_mod: function (x: Integer, m: Natural) -> Natural;
public external IntegerLessOrEqual: function (x: Integer, y: Integer) -> ghost Type;
public external IntegerLess: function (x: Integer, y: Integer) -> ghost Type;
";

pub const MACHINE: &str = "\
public Sign = ghost type { public Unsigned, public Signed };
public Width = ghost type { public Bits8, public Bits16, public Bits32, public Bits64 };
public bits = function (width: Width) -> Natural {
    match width {
        .Bits8 { 8 }
        .Bits16 { 16 }
        .Bits32 { 32 }
        .Bits64 { 64 }
    }
};
public external MachineInteger: function (sign: Sign, width: Width) -> free Type;
public u8 = MachineInteger(.Unsigned, .Bits8);
public u16 = MachineInteger(.Unsigned, .Bits16);
public u32 = MachineInteger(.Unsigned, .Bits32);
public u64 = MachineInteger(.Unsigned, .Bits64);
public i8 = MachineInteger(.Signed, .Bits8);
public i16 = MachineInteger(.Signed, .Bits16);
public i32 = MachineInteger(.Signed, .Bits32);
public i64 = MachineInteger(.Signed, .Bits64);
public external natural: function (width: Width, x: MachineInteger(.Unsigned, width)) -> Natural;
public external integer: function (sign: Sign, width: Width, x: MachineInteger(sign, width)) -> Integer;
public external equal_naturals_give_equal_unsigned: function (
    width: Width,
    a: MachineInteger(.Unsigned, width),
    b: MachineInteger(.Unsigned, width),
    same: natural(a) == natural(b),
) -> a == b;
public external integer_injective: function (
    sign: Sign,
    width: Width,
    a: MachineInteger(sign, width),
    b: MachineInteger(sign, width),
    same: integer(a) == integer(b),
) -> a == b;
public integer_low = function (width: Width) -> Integer { int_diff(.Zero, pow2(sub(bits(width), 1))) };
public integer_high = function (width: Width) -> Integer { .NonNeg(pow2(sub(bits(width), 1))) };
public pattern = function (sign: Sign, width: Width, x: MachineInteger(sign, width)) -> Natural {
    match sign {
        .Unsigned { x }
        .Signed { int_mod(x, pow2(bits(width))) }
    }
};
public Arith = ghost type { public Add, public Sub, public Mul, public Div, public Rem };
public natural_operation = function (operation: Arith, a: Natural, b: Natural) -> Natural {
    match operation {
        .Add { a + b }
        .Sub { sub(a, b) }
        .Mul { a * b }
        .Div { div(a, b) }
        .Rem { rem(a, b) }
    }
};
public integer_operation = function (operation: Arith, x: Integer, y: Integer) -> Integer {
    match operation {
        .Add { x + y }
        .Sub { x - y }
        .Mul { x * y }
        .Div { int_div(x, y) }
        .Rem { int_rem(x, y) }
    }
};
public Is = function (
    sign: Sign,
    width: Width,
    operation: Arith,
    result: MachineInteger(sign, width),
    a: MachineInteger(sign, width),
    b: MachineInteger(sign, width),
) -> ghost Type {
    match sign {
        .Unsigned { result == natural_operation(operation, a, b) }
        .Signed { result == integer_operation(operation, a, b) }
    }
};
public Fits = function (
    sign: Sign,
    width: Width,
    operation: Arith,
    a: MachineInteger(sign, width),
    b: MachineInteger(sign, width),
) -> ghost Type {
    match sign {
        .Unsigned {
            match operation {
                .Sub { natural(b) <= natural(a) }
                _ { natural_operation(operation, a, b) < pow2(bits(width)) }
            }
        }
        .Signed { integer_low(width) <= integer_operation(operation, a, b) }
    }
};
public Under = function (
    sign: Sign,
    width: Width,
    operation: Arith,
    a: MachineInteger(sign, width),
    b: MachineInteger(sign, width),
) -> ghost Type {
    match sign {
        .Unsigned { Unit }
        .Signed { integer_operation(operation, a, b) < integer_high(width) }
    }
};
public MachineIntegerLess = function (sign: Sign, width: Width, a: MachineInteger(sign, width), b: MachineInteger(sign, width))
    -> ghost Type {
    match sign {
        .Unsigned { natural(a) < natural(b) }
        .Signed { integer(a) < integer(b) }
    }
};
public MachineIntegerLessOrEqual = function (sign: Sign, width: Width, a: MachineInteger(sign, width), b: MachineInteger(sign, width))
    -> ghost Type {
    match sign {
        .Unsigned { natural(a) <= natural(b) }
        .Signed { integer(a) <= integer(b) }
    }
};
public NotZero = function (sign: Sign, width: Width, b: MachineInteger(sign, width)) -> ghost Type {
    match sign {
        .Unsigned { natural(b) != 0 }
        .Signed { integer(b) != 0 }
    }
};
public Divides = function (
    sign: Sign,
    width: Width,
    a: MachineInteger(sign, width),
    b: MachineInteger(sign, width),
) -> ghost Type {
    match sign {
        .Unsigned { Unit }
        .Signed { function (lowest: a == integer_low(width)) -> integer(b) != -1 }
    }
};
public Counts = function (sign: Sign, width: Width, b: MachineInteger(sign, width)) -> ghost Type {
    match sign {
        .Unsigned { Unit }
        .Signed { 0 <= integer(b) }
    }
};
public Shifts = function (sign: Sign, width: Width, b: MachineInteger(sign, width)) -> ghost Type {
    match sign {
        .Unsigned { b < bits(width) }
        .Signed { integer(b) < .NonNeg(bits(width)) }
    }
};
public shift = function (sign: Sign, width: Width, b: MachineInteger(sign, width)) -> Natural {
    match sign {
        .Unsigned { b }
        .Signed { magnitude(b) }
    }
};
public ShiftedRight = function (
    sign: Sign,
    width: Width,
    result: MachineInteger(sign, width),
    a: MachineInteger(sign, width),
    b: MachineInteger(sign, width),
) -> ghost Type {
    match sign {
        .Unsigned { result == div(a, pow2(shift(b))) }
        .Signed { result == int_floor(a, pow2(shift(b))) }
    }
};
public external machine_integer_sum: function (
    sign: constant Sign,
    width: constant Width,
    a: MachineInteger(sign, width),
    b: MachineInteger(sign, width),
    fits: Fits(.Add, a, b),
    under: Under(.Add, a, b),
) -> (sum: MachineInteger(sign, width), same: Is(.Add, sum, a, b));
public external machine_integer_difference: function (
    sign: constant Sign,
    width: constant Width,
    a: MachineInteger(sign, width),
    b: MachineInteger(sign, width),
    fits: Fits(.Sub, a, b),
    under: Under(.Sub, a, b),
) -> (diff: MachineInteger(sign, width), same: Is(.Sub, diff, a, b));
public external machine_integer_product: function (
    sign: constant Sign,
    width: constant Width,
    a: MachineInteger(sign, width),
    b: MachineInteger(sign, width),
    fits: Fits(.Mul, a, b),
    under: Under(.Mul, a, b),
) -> (product: MachineInteger(sign, width), same: Is(.Mul, product, a, b));
public external machine_integer_quotient: function (
    sign: constant Sign,
    width: constant Width,
    a: MachineInteger(sign, width),
    b: MachineInteger(sign, width),
    not_zero: NotZero(b),
    divides: Divides(a, b),
) -> (quotient: MachineInteger(sign, width), same: Is(.Div, quotient, a, b));
public external machine_integer_remainder: function (
    sign: constant Sign,
    width: constant Width,
    a: MachineInteger(sign, width),
    b: MachineInteger(sign, width),
    not_zero: NotZero(b),
    divides: Divides(a, b),
) -> (remainder: MachineInteger(sign, width), same: Is(.Rem, remainder, a, b));
public external and: function (
    sign: constant Sign,
    width: constant Width,
    a: MachineInteger(sign, width),
    b: MachineInteger(sign, width),
) -> (
    result: MachineInteger(sign, width),
    same: pattern(result) == bitwise(.And, bits(width), pattern(a), pattern(b)),
);
public external or: function (
    sign: constant Sign,
    width: constant Width,
    a: MachineInteger(sign, width),
    b: MachineInteger(sign, width),
) -> (
    result: MachineInteger(sign, width),
    same: pattern(result) == bitwise(.Or, bits(width), pattern(a), pattern(b)),
);
public external xor: function (
    sign: constant Sign,
    width: constant Width,
    a: MachineInteger(sign, width),
    b: MachineInteger(sign, width),
) -> (
    result: MachineInteger(sign, width),
    same: pattern(result) == bitwise(.Xor, bits(width), pattern(a), pattern(b)),
);
public external shift_left: function (
    sign: constant Sign,
    width: constant Width,
    a: MachineInteger(sign, width),
    b: MachineInteger(sign, width),
    counts: Counts(b),
    shifts: Shifts(b),
) -> (
    result: MachineInteger(sign, width),
    same: pattern(result) == rem(pattern(a) * pow2(shift(b)), pow2(bits(width))),
);
public external shift_right: function (
    sign: constant Sign,
    width: constant Width,
    a: MachineInteger(sign, width),
    b: MachineInteger(sign, width),
    counts: Counts(b),
    shifts: Shifts(b),
) -> (result: MachineInteger(sign, width), same: ShiftedRight(result, a, b));
public external less: function (
    sign: constant Sign,
    width: constant Width,
    a: MachineInteger(sign, width),
    b: MachineInteger(sign, width),
) -> Decision(a < b);
public external less_or_equal: function (
    sign: constant Sign,
    width: constant Width,
    a: MachineInteger(sign, width),
    b: MachineInteger(sign, width),
) -> Decision(a <= b);
public external equal: function (
    sign: constant Sign,
    width: constant Width,
    a: MachineInteger(sign, width),
    b: MachineInteger(sign, width),
) -> Decision(a == b);
public external not_equal: function (
    sign: constant Sign,
    width: constant Width,
    a: MachineInteger(sign, width),
    b: MachineInteger(sign, width),
) -> Decision(a != b);
";
