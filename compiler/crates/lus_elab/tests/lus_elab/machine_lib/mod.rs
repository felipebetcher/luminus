//! The library the tests of the operators run over (`lang.md` 2.11 and
//! 2.12): two small files. The prelude declares what the formers of
//! `machine.lus` speak of, and the functions of `Nat` and of `Int` that no
//! test computes are declared with no body. A hole reads each by its name.
//! The machine module writes the formers and the fourteen operations as
//! `machine.lus` does.

#![allow(dead_code)]

pub const PRELUDE: &str = "\
pub Unit = ghost type { pub Unit };
pub Empty = type { };
pub Not = function (P: Type) -> Type {
    function (proof: P) -> Empty
};
pub Eq = type (T: Type, left: T, right: T) { pub Refl: Self(left, left) };
pub sym = function (T: Type, a: T, b: T, eq: a == b) -> b == a {
    match eq {
        .Refl { .Refl }
    }
};
pub trans = function (T: Type, a: T, b: T, c: T, ab: a == b, bc: b == c) -> a == c {
    match bc {
        .Refl { ab }
    }
};
pub cong = function (
    A: Type,
    B: Type,
    f: ghost function (x: A) -> B,
    a: A,
    b: A,
    eq: a == b,
) -> f(a) == f(b) {
    match eq {
        .Refl { .Refl }
    }
};
pub Nat = type {
    pub Zero,
    pub Succ(pred: Self),
};
pub Int = type {
    pub NonNeg(value: Nat),
    pub Neg(pred: Nat),
};
pub Le = type (m: Nat, n: Nat) {
    pub LeRefl: Self(m, m),
    pub LeStep(k: Nat, rest: Self(m, k)): Self(m, .Succ(k)),
};
pub Lt = function (m: Nat, n: Nat) -> Type { .Succ(m) <= n };
pub Dec = free type (P: ghost Type) { pub Yes(proof: P), pub No(refutation: Not(P)) };
pub extern add: function (a: Nat, b: Nat) -> Nat;
pub extern sub: function (a: Nat, b: Nat) -> Nat;
pub extern mul: function (a: Nat, b: Nat) -> Nat;
pub extern div: function (a: Nat, b: Nat) -> Nat;
pub extern rem: function (a: Nat, b: Nat) -> Nat;
pub extern pow2: function (w: Nat) -> Nat;
pub Bitwise = type { pub And, pub Or, pub Xor };
pub extern bitwise: function (op: Bitwise, w: Nat, a: Nat, b: Nat) -> Nat;
pub extern magnitude: function (x: Int) -> Nat;
pub int_diff = function (a: Nat, b: Nat) -> Int {
    match b {
        .Zero { .NonNeg(a) }
        .Succ(b1) {
            match a {
                .Zero { .Neg(b1) }
                .Succ(a1) { self(a1, b1) }
            }
        }
    }
};
pub extern int_neg: function (x: Int) -> Int;
pub extern int_add: function (x: Int, y: Int) -> Int;
pub int_sub = function (x: Int, y: Int) -> Int {
    x + int_neg(y)
};
pub extern int_mul: function (x: Int, y: Int) -> Int;
pub extern int_div: function (x: Int, y: Int) -> Int;
pub extern int_rem: function (x: Int, y: Int) -> Int;
pub extern int_floor: function (x: Int, m: Nat) -> Int;
pub extern int_mod: function (x: Int, m: Nat) -> Nat;
pub extern IntLe: function (x: Int, y: Int) -> ghost Type;
pub extern IntLt: function (x: Int, y: Int) -> ghost Type;
";

pub const MACHINE: &str = "\
pub Sign = ghost type { pub Unsigned, pub Signed };
pub Width = ghost type { pub W8, pub W16, pub W32, pub W64 };
pub bits = function (width: Width) -> Nat {
    match width {
        .W8 { 8 }
        .W16 { 16 }
        .W32 { 32 }
        .W64 { 64 }
    }
};
pub extern Integer: function (sign: Sign, width: Width) -> free Type;
pub u8 = Integer(.Unsigned, .W8);
pub u16 = Integer(.Unsigned, .W16);
pub u32 = Integer(.Unsigned, .W32);
pub u64 = Integer(.Unsigned, .W64);
pub i8 = Integer(.Signed, .W8);
pub i16 = Integer(.Signed, .W16);
pub i32 = Integer(.Signed, .W32);
pub i64 = Integer(.Signed, .W64);
pub extern nat: function (width: Width, x: Integer(.Unsigned, width)) -> Nat;
pub extern int: function (sign: Sign, width: Width, x: Integer(sign, width)) -> Int;
pub extern nat_inj: function (
    width: Width,
    a: Integer(.Unsigned, width),
    b: Integer(.Unsigned, width),
    same: nat(a) == nat(b),
) -> a == b;
pub extern int_inj: function (
    sign: Sign,
    width: Width,
    a: Integer(sign, width),
    b: Integer(sign, width),
    same: int(a) == int(b),
) -> a == b;
pub int_low = function (width: Width) -> Int { int_diff(.Zero, pow2(sub(bits(width), 1))) };
pub int_high = function (width: Width) -> Int { .NonNeg(pow2(sub(bits(width), 1))) };
pub pattern = function (sign: Sign, width: Width, x: Integer(sign, width)) -> Nat {
    match sign {
        .Unsigned { nat(x) }
        .Signed { int_mod(int(x), pow2(bits(width))) }
    }
};
pub Arith = ghost type { pub Add, pub Sub, pub Mul, pub Div, pub Rem };
pub nat_op = function (op: Arith, a: Nat, b: Nat) -> Nat {
    match op {
        .Add { a + b }
        .Sub { sub(a, b) }
        .Mul { a * b }
        .Div { div(a, b) }
        .Rem { rem(a, b) }
    }
};
pub int_op = function (op: Arith, x: Int, y: Int) -> Int {
    match op {
        .Add { x + y }
        .Sub { x - y }
        .Mul { x * y }
        .Div { int_div(x, y) }
        .Rem { int_rem(x, y) }
    }
};
pub Is = function (
    sign: Sign,
    width: Width,
    op: Arith,
    result: Integer(sign, width),
    a: Integer(sign, width),
    b: Integer(sign, width),
) -> ghost Type {
    match sign {
        .Unsigned { result == nat_op(op, nat(a), nat(b)) }
        .Signed { result == int_op(op, int(a), int(b)) }
    }
};
pub Fits = function (
    sign: Sign,
    width: Width,
    op: Arith,
    a: Integer(sign, width),
    b: Integer(sign, width),
) -> ghost Type {
    match sign {
        .Unsigned {
            match op {
                .Sub { nat(b) <= nat(a) }
                _ { nat_op(op, nat(a), nat(b)) < pow2(bits(width)) }
            }
        }
        .Signed { int_low(width) <= int_op(op, int(a), int(b)) }
    }
};
pub Under = function (
    sign: Sign,
    width: Width,
    op: Arith,
    a: Integer(sign, width),
    b: Integer(sign, width),
) -> ghost Type {
    match sign {
        .Unsigned { Unit }
        .Signed { int_op(op, int(a), int(b)) < int_high(width) }
    }
};
pub Less = function (sign: Sign, width: Width, a: Integer(sign, width), b: Integer(sign, width))
    -> ghost Type {
    match sign {
        .Unsigned { nat(a) < nat(b) }
        .Signed { int(a) < int(b) }
    }
};
pub LessEqual = function (sign: Sign, width: Width, a: Integer(sign, width), b: Integer(sign, width))
    -> ghost Type {
    match sign {
        .Unsigned { nat(a) <= nat(b) }
        .Signed { int(a) <= int(b) }
    }
};
pub NotZero = function (sign: Sign, width: Width, b: Integer(sign, width)) -> ghost Type {
    match sign {
        .Unsigned { nat(b) != 0 }
        .Signed { int(b) != 0 }
    }
};
pub Divides = function (
    sign: Sign,
    width: Width,
    a: Integer(sign, width),
    b: Integer(sign, width),
) -> ghost Type {
    match sign {
        .Unsigned { Unit }
        .Signed { function (lowest: a == int_low(width)) -> int(b) != -1 }
    }
};
pub Counts = function (sign: Sign, width: Width, b: Integer(sign, width)) -> ghost Type {
    match sign {
        .Unsigned { Unit }
        .Signed { 0 <= int(b) }
    }
};
pub Shifts = function (sign: Sign, width: Width, b: Integer(sign, width)) -> ghost Type {
    match sign {
        .Unsigned { b < bits(width) }
        .Signed { int(b) < .NonNeg(bits(width)) }
    }
};
pub shift = function (sign: Sign, width: Width, b: Integer(sign, width)) -> Nat {
    match sign {
        .Unsigned { nat(b) }
        .Signed { magnitude(int(b)) }
    }
};
pub ShiftedRight = function (
    sign: Sign,
    width: Width,
    result: Integer(sign, width),
    a: Integer(sign, width),
    b: Integer(sign, width),
) -> ghost Type {
    match sign {
        .Unsigned { result == div(nat(a), pow2(shift(b))) }
        .Signed { result == int_floor(int(a), pow2(shift(b))) }
    }
};
pub extern add_exact: function (
    sign: const Sign,
    width: const Width,
    a: Integer(sign, width),
    b: Integer(sign, width),
    fits: Fits(.Add, a, b),
    under: Under(.Add, a, b),
) -> (sum: Integer(sign, width), same: Is(.Add, sum, a, b));
pub extern sub_exact: function (
    sign: const Sign,
    width: const Width,
    a: Integer(sign, width),
    b: Integer(sign, width),
    fits: Fits(.Sub, a, b),
    under: Under(.Sub, a, b),
) -> (diff: Integer(sign, width), same: Is(.Sub, diff, a, b));
pub extern mul_exact: function (
    sign: const Sign,
    width: const Width,
    a: Integer(sign, width),
    b: Integer(sign, width),
    fits: Fits(.Mul, a, b),
    under: Under(.Mul, a, b),
) -> (product: Integer(sign, width), same: Is(.Mul, product, a, b));
pub extern div_exact: function (
    sign: const Sign,
    width: const Width,
    a: Integer(sign, width),
    b: Integer(sign, width),
    not_zero: NotZero(b),
    divides: Divides(a, b),
) -> (quotient: Integer(sign, width), same: Is(.Div, quotient, a, b));
pub extern rem_exact: function (
    sign: const Sign,
    width: const Width,
    a: Integer(sign, width),
    b: Integer(sign, width),
    not_zero: NotZero(b),
    divides: Divides(a, b),
) -> (remainder: Integer(sign, width), same: Is(.Rem, remainder, a, b));
pub extern and: function (
    sign: const Sign,
    width: const Width,
    a: Integer(sign, width),
    b: Integer(sign, width),
) -> (
    result: Integer(sign, width),
    same: pattern(result) == bitwise(.And, bits(width), pattern(a), pattern(b)),
);
pub extern or: function (
    sign: const Sign,
    width: const Width,
    a: Integer(sign, width),
    b: Integer(sign, width),
) -> (
    result: Integer(sign, width),
    same: pattern(result) == bitwise(.Or, bits(width), pattern(a), pattern(b)),
);
pub extern xor: function (
    sign: const Sign,
    width: const Width,
    a: Integer(sign, width),
    b: Integer(sign, width),
) -> (
    result: Integer(sign, width),
    same: pattern(result) == bitwise(.Xor, bits(width), pattern(a), pattern(b)),
);
pub extern shift_left: function (
    sign: const Sign,
    width: const Width,
    a: Integer(sign, width),
    b: Integer(sign, width),
    counts: Counts(b),
    shifts: Shifts(b),
) -> (
    result: Integer(sign, width),
    same: pattern(result) == rem(pattern(a) * pow2(shift(b)), pow2(bits(width))),
);
pub extern shift_right: function (
    sign: const Sign,
    width: const Width,
    a: Integer(sign, width),
    b: Integer(sign, width),
    counts: Counts(b),
    shifts: Shifts(b),
) -> (result: Integer(sign, width), same: ShiftedRight(result, a, b));
pub extern lt: function (
    sign: const Sign,
    width: const Width,
    a: Integer(sign, width),
    b: Integer(sign, width),
) -> Dec(a < b);
pub extern le: function (
    sign: const Sign,
    width: const Width,
    a: Integer(sign, width),
    b: Integer(sign, width),
) -> Dec(a <= b);
pub extern eq: function (
    sign: const Sign,
    width: const Width,
    a: Integer(sign, width),
    b: Integer(sign, width),
) -> Dec(a == b);
pub extern ne: function (
    sign: const Sign,
    width: const Width,
    a: Integer(sign, width),
    b: Integer(sign, width),
) -> Dec(a != b);
";
