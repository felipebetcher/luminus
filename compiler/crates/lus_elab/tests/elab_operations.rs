//! The operators at the type of their operands (`lang.md` 2.12): each is
//! the call of one operation of `machine.lus`, declared once for the eight
//! integer types, with the sign and the width found from an operand and with
//! what the operation owes left as holes.
//!
//! The library of a test is two small files. The prelude declares what the
//! formers of `machine.lus` speak of, and the functions of `Nat` and of `Int`
//! that no test computes are declared with no body. A hole reads each by its
//! name. The machine module
//! writes the formers and the twelve operations as `machine.lus` does
//! (`lang.md` 2.11).

mod elab_lib;

use elab_lib::{Out, as_written};

const PRELUDE: &str = "\
pub Unit = 0 type { pub Unit };
pub Empty = type { };
pub Not = function (P: Type) -> Type {
    function (proof: P) -> Empty
};
pub Eq = type (T: Type, left: T, right: T) { pub Refl: Self(left, left) };
pub sym = function (T: Type, a: T, b: T, eq: Eq(a, b)) -> Eq(b, a) {
    match eq {
        .Refl { .Refl }
    }
};
pub trans = function (T: Type, a: T, b: T, c: T, ab: Eq(a, b), bc: Eq(b, c)) -> Eq(a, c) {
    match bc {
        .Refl { ab }
    }
};
pub cong = function (
    A: Type,
    B: Type,
    f: 0 function (x: A) -> B,
    a: A,
    b: A,
    eq: Eq(a, b),
) -> Eq(f(a), f(b)) {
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
pub Lt = function (m: Nat, n: Nat) -> Type { Le(.Succ(m), n) };
pub Dec = * type (P: 0 Type) { pub Yes(proof: P), pub No(refutation: Not(P)) };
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
pub extern int_add: function (x: Int, y: Int) -> Int;
pub extern int_sub: function (x: Int, y: Int) -> Int;
pub extern int_mul: function (x: Int, y: Int) -> Int;
pub extern int_div: function (x: Int, y: Int) -> Int;
pub extern int_rem: function (x: Int, y: Int) -> Int;
pub extern int_floor: function (x: Int, m: Nat) -> Int;
pub extern int_mod: function (x: Int, m: Nat) -> Nat;
pub extern IntLe: function (x: Int, y: Int) -> 0 Type;
pub extern IntLt: function (x: Int, y: Int) -> 0 Type;
";

const MACHINE: &str = "\
pub Sign = 0 type { pub Unsigned, pub Signed };
pub Width = 0 type { pub W8, pub W16, pub W32, pub W64 };
pub bits = function (width: Width) -> Nat {
    match width {
        .W8 { 8 }
        .W16 { 16 }
        .W32 { 32 }
        .W64 { 64 }
    }
};
pub extern Integer: function (sign: Sign, width: Width) -> * Type;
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
    same: Eq(nat(a), nat(b)),
) -> Eq(a, b);
pub extern int_inj: function (
    width: Width,
    a: Integer(.Signed, width),
    b: Integer(.Signed, width),
    same: Eq(int(a), int(b)),
) -> Eq(a, b);
pub int_low = function (width: Width) -> Int { int_diff(.Zero, pow2(sub(bits(width), 1))) };
pub int_high = function (width: Width) -> Int { .NonNeg(pow2(sub(bits(width), 1))) };
pub pattern = function (sign: Sign, width: Width, x: Integer(sign, width)) -> Nat {
    match sign {
        .Unsigned { nat(x) }
        .Signed { int_mod(int(x), pow2(bits(width))) }
    }
};
pub Arith = 0 type { pub Add, pub Sub, pub Mul, pub Div, pub Rem };
pub nat_op = function (op: Arith, a: Nat, b: Nat) -> Nat {
    match op {
        .Add { add(a, b) }
        .Sub { sub(a, b) }
        .Mul { mul(a, b) }
        .Div { div(a, b) }
        .Rem { rem(a, b) }
    }
};
pub int_op = function (op: Arith, x: Int, y: Int) -> Int {
    match op {
        .Add { int_add(x, y) }
        .Sub { int_sub(x, y) }
        .Mul { int_mul(x, y) }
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
) -> 0 Type {
    match sign {
        .Unsigned { Eq(nat(result), nat_op(op, nat(a), nat(b))) }
        .Signed { Eq(int(result), int_op(op, int(a), int(b))) }
    }
};
pub Fits = function (
    sign: Sign,
    width: Width,
    op: Arith,
    a: Integer(sign, width),
    b: Integer(sign, width),
) -> 0 Type {
    match sign {
        .Unsigned {
            match op {
                .Sub { Le(nat(b), nat(a)) }
                _ { Lt(nat_op(op, nat(a), nat(b)), pow2(bits(width))) }
            }
        }
        .Signed { IntLe(int_low(width), int_op(op, int(a), int(b))) }
    }
};
pub Under = function (
    sign: Sign,
    width: Width,
    op: Arith,
    a: Integer(sign, width),
    b: Integer(sign, width),
) -> 0 Type {
    match sign {
        .Unsigned { Unit }
        .Signed { IntLt(int_op(op, int(a), int(b)), int_high(width)) }
    }
};
pub Less = function (sign: Sign, width: Width, a: Integer(sign, width), b: Integer(sign, width))
    -> 0 Type {
    match sign {
        .Unsigned { Lt(nat(a), nat(b)) }
        .Signed { IntLt(int(a), int(b)) }
    }
};
pub NotZero = function (sign: Sign, width: Width, b: Integer(sign, width)) -> 0 Type {
    match sign {
        .Unsigned { Not(Eq(nat(b), 0)) }
        .Signed { Not(Eq(int(b), 0)) }
    }
};
pub Divides = function (
    sign: Sign,
    width: Width,
    a: Integer(sign, width),
    b: Integer(sign, width),
) -> 0 Type {
    match sign {
        .Unsigned { Unit }
        .Signed { function (lowest: Eq(int(a), int_low(width))) -> Not(Eq(int(b), -1)) }
    }
};
pub Counts = function (sign: Sign, width: Width, b: Integer(sign, width)) -> 0 Type {
    match sign {
        .Unsigned { Unit }
        .Signed { IntLe(0, int(b)) }
    }
};
pub Shifts = function (sign: Sign, width: Width, b: Integer(sign, width)) -> 0 Type {
    match sign {
        .Unsigned { Lt(nat(b), bits(width)) }
        .Signed { IntLt(int(b), .NonNeg(bits(width))) }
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
) -> 0 Type {
    match sign {
        .Unsigned { Eq(nat(result), div(nat(a), pow2(shift(b)))) }
        .Signed { Eq(int(result), int_floor(int(a), pow2(shift(b)))) }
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
    same: Eq(pattern(result), bitwise(.And, bits(width), pattern(a), pattern(b))),
);
pub extern or: function (
    sign: const Sign,
    width: const Width,
    a: Integer(sign, width),
    b: Integer(sign, width),
) -> (
    result: Integer(sign, width),
    same: Eq(pattern(result), bitwise(.Or, bits(width), pattern(a), pattern(b))),
);
pub extern xor: function (
    sign: const Sign,
    width: const Width,
    a: Integer(sign, width),
    b: Integer(sign, width),
) -> (
    result: Integer(sign, width),
    same: Eq(pattern(result), bitwise(.Xor, bits(width), pattern(a), pattern(b))),
);
pub extern shl: function (
    sign: const Sign,
    width: const Width,
    a: Integer(sign, width),
    b: Integer(sign, width),
    counts: Counts(b),
    shifts: Shifts(b),
) -> (
    result: Integer(sign, width),
    same: Eq(pattern(result), rem(mul(pattern(a), pow2(shift(b))), pow2(bits(width)))),
);
pub extern shr: function (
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
) -> Dec(Less(a, b));
pub extern eq: function (
    sign: const Sign,
    width: const Width,
    a: Integer(sign, width),
    b: Integer(sign, width),
) -> Dec(Eq(a, b));
";

fn run(text: &str) -> Out {
    as_written(&[
        ("lib/prelude.lus", PRELUDE),
        ("lib/machine.lus", MACHINE),
        ("main.lus", text),
    ])
}

/// The codes of the elaborator and then those of the passes.
fn codes(out: &Out) -> Vec<String> {
    let mut found = out.codes();
    found.extend(out.pass_codes());
    found
}

fn none() -> Vec<String> {
    Vec::new()
}

/// Two unsigned types and two signed ones, each with its keys and the number
/// of its bits.
const TYPES: [(&str, &str, &str, u32); 4] = [
    ("u8", "Unsigned", "W8", 8),
    ("u64", "Unsigned", "W64", 64),
    ("i16", "Signed", "W16", 16),
    ("i32", "Signed", "W32", 32),
];

/// The two unsigned types of [`TYPES`].
fn unsigned() -> impl Iterator<Item = (&'static str, &'static str, u32)> {
    TYPES
        .into_iter()
        .filter(|(_, sign, _, _)| *sign == "Unsigned")
        .map(|(name, _, width, bits)| (name, width, bits))
}

/// The two signed types of [`TYPES`].
fn signed() -> impl Iterator<Item = (&'static str, &'static str)> {
    TYPES
        .into_iter()
        .filter(|(_, sign, _, _)| *sign == "Signed")
        .map(|(name, _, width, _)| (name, width))
}

/// `pow2(bits)`, as a program writes it.
fn pow2(bits: u32) -> String {
    (1u128 << bits).to_string()
}

// ---- the operators that owe nothing ----------------------------------------

#[test]
fn an_operator_on_bits_is_its_operation_at_the_keys_of_its_operands() {
    for (name, sign, width, _) in TYPES {
        for (op, operation) in [("&", "and"), ("|", "or"), ("^", "xor")] {
            let out = run(&format!(
                "pub f = function (a: {name}, b: {name}) -> {name} {{ a {op} b }};\n"
            ));
            assert_eq!(codes(&out), none(), "{name} {op}");
            let call = format!("{operation}({sign}, {width}, a, b)");
            assert!(out.dump.contains(&call), "{name} {op}: {}", out.dump);
        }
    }
}

#[test]
fn a_comparison_is_a_dec_of_the_order_and_of_the_equation_at_either_sign() {
    for (name, sign, width, _) in TYPES {
        let order = match sign {
            "Unsigned" => "Lt(nat(a), nat(b))",
            _ => "IntLt(int(a), int(b))",
        };
        let out = run(&format!(
            "pub less = function (a: {name}, b: {name}) -> Dec({order}) {{ a < b }};\n\
             pub same = function (a: {name}, b: {name}) -> Dec(Eq(a, b)) {{ a == b }};\n"
        ));
        assert_eq!(codes(&out), none(), "{name}");
        let less = format!("lt({sign}, {width}, a, b)");
        let same = format!("eq({sign}, {width}, a, b)");
        assert!(out.dump.contains(&less), "{name}: {}", out.dump);
        assert!(out.dump.contains(&same), "{name}: {}", out.dump);
    }
}

#[test]
fn a_comparison_is_matched_where_it_stands() {
    for (name, _, _, _) in TYPES {
        let out = run(&format!(
            "pub pick = function (a: {name}, b: {name}) -> {name} {{\n\
             \x20   match a < b {{\n\
             \x20       .Yes {{ a }}\n\
             \x20       .No {{ b }}\n\
             \x20   }}\n\
             }};\n"
        ));
        assert_eq!(codes(&out), none(), "{name}");
    }
}

// ---- a literal operand -----------------------------------------------------

#[test]
fn a_literal_operand_takes_the_type_of_the_other_on_either_side() {
    for (name, sign, width, _) in TYPES {
        let out = run(&format!(
            "pub right = function (a: {name}) -> {name} {{ a & 3 }};\n\
             pub left = function (a: {name}) -> {name} {{ 3 & a }};\n"
        ));
        assert_eq!(codes(&out), none(), "{name}");
        let right = format!("and({sign}, {width}, a, 3)");
        let left = format!("and({sign}, {width}, 3, a)");
        assert!(out.dump.contains(&right), "{name}: {}", out.dump);
        assert!(out.dump.contains(&left), "{name}: {}", out.dump);
    }
}

#[test]
fn a_literal_operand_that_does_not_fit_the_type_of_the_other_is_refused() {
    let out = run("pub f = function (a: u8) -> u8 { 256 & a };\n");
    assert_eq!(out.codes(), vec!["LUS2015"]);
    assert_eq!(out.field("type"), vec!["u8"]);
    let negative = run("pub f = function (a: u64) -> u64 { a | -1 };\n");
    assert_eq!(negative.codes(), vec!["LUS2015"]);
    let signed = run("pub f = function (a: i16) -> i16 { a | -1 };\n");
    assert_eq!(codes(&signed), none());
}

#[test]
fn two_literals_give_no_sign_and_no_width() {
    let out = run("pub f = function (a: u8) -> Dec(Lt(1, 2)) { 1 < 2 };\n");
    assert_eq!(out.codes(), vec!["LUS2002"]);
}

#[test]
fn two_operands_of_two_types_are_a_type_error() {
    let width = run("pub f = function (a: u8, b: u16) -> u8 { a & b };\n");
    assert_eq!(width.codes(), vec!["LUS2001"]);
    assert_eq!(width.field("expected"), vec!["Integer(Unsigned, W8)"]);
    assert_eq!(width.field("found"), vec!["u16"]);
    let sign = run("pub f = function (a: i32, b: u32) -> i32 { a ^ b };\n");
    assert_eq!(sign.codes(), vec!["LUS2001"]);
    let other = run("pub f = function (a: Nat, b: Nat) -> Nat { a | b };\n");
    assert_eq!(other.codes(), vec!["LUS2001"]);
    assert_eq!(other.field("expected"), vec!["an integer type"]);
    assert_eq!(other.field("found"), vec!["Nat"]);
}

// ---- what an operator owes, on an unsigned type ----------------------------

#[test]
fn a_sum_of_an_unsigned_type_owes_that_it_is_below_pow2_of_the_width() {
    for (name, width, bits) in unsigned() {
        let bound = pow2(bits);
        let out = run(&format!(
            "pub f = function (a: {name}, b: {name}, room: Lt(add(nat(a), nat(b)), {bound}))\n\
             \x20   -> {name} {{ a + b }};\n"
        ));
        assert_eq!(codes(&out), none(), "{name}");
        let call = format!("add_exact(Unsigned, {width}, a, b, ");
        assert!(out.dump.contains(&call), "{name}: {}", out.dump);
        // With no bound in scope the hole fails, and names what is owed.
        let bare = run(&format!(
            "pub f = function (a: {name}, b: {name}) -> {name} {{ a + b }};\n"
        ));
        assert_eq!(bare.codes(), vec!["LUS3001"], "{name}");
        assert_eq!(bare.field("goal"), vec!["Fits(Add, a, b)"], "{name}");
    }
}

#[test]
fn a_difference_of_an_unsigned_type_owes_that_it_is_not_below_zero() {
    for (name, width, _) in unsigned() {
        let out = run(&format!(
            "pub f = function (a: {name}, b: {name}, above: Le(nat(b), nat(a)))\n\
             \x20   -> {name} {{ a - b }};\n\
             pub g = function (a: {name}) -> {name} {{ a - 0 }};\n"
        ));
        assert_eq!(codes(&out), none(), "{name}");
        let call = format!("sub_exact(Unsigned, {width}, a, b, ");
        assert!(out.dump.contains(&call), "{name}: {}", out.dump);
        let bare = run(&format!(
            "pub f = function (a: {name}, b: {name}) -> {name} {{ a - b }};\n"
        ));
        assert_eq!(bare.codes(), vec!["LUS3001"], "{name}");
        assert_eq!(bare.field("goal"), vec!["Fits(Sub, a, b)"], "{name}");
    }
}

#[test]
fn a_product_of_an_unsigned_type_owes_that_it_fits() {
    for (name, width, bits) in unsigned() {
        let bound = pow2(bits);
        let out = run(&format!(
            "pub f = function (a: {name}, b: {name}, room: Lt(mul(nat(a), nat(b)), {bound}))\n\
             \x20   -> {name} {{ a * b }};\n"
        ));
        assert_eq!(codes(&out), none(), "{name}");
        let call = format!("mul_exact(Unsigned, {width}, a, b, ");
        assert!(out.dump.contains(&call), "{name}: {}", out.dump);
    }
}

#[test]
fn a_division_of_an_unsigned_type_owes_that_the_divisor_is_not_zero() {
    for (name, width, _) in unsigned() {
        for (op, operation) in [("/", "div_exact"), ("%", "rem_exact")] {
            // By a literal it is decided.
            let out = run(&format!(
                "pub f = function (a: {name}) -> {name} {{ a {op} 3 }};\n"
            ));
            assert_eq!(codes(&out), none(), "{name} {op}");
            let call = format!("{operation}(Unsigned, {width}, a, 3, ");
            assert!(out.dump.contains(&call), "{name} {op}: {}", out.dump);
            let zero = run(&format!(
                "pub f = function (a: {name}) -> {name} {{ a {op} 0 }};\n"
            ));
            assert_eq!(zero.codes().len(), 1, "{name} {op}");
            // Of a variable it is a fact in scope.
            let given = run(&format!(
                "pub f = function (a: {name}, b: {name}, some: Not(Eq(nat(b), 0)))\n\
                 \x20   -> {name} {{ a {op} b }};\n"
            ));
            assert_eq!(codes(&given), none(), "{name} {op}");
        }
    }
}

#[test]
fn a_shift_of_an_unsigned_type_owes_that_the_count_is_below_the_width() {
    for (name, width, bits) in unsigned() {
        for (op, operation) in [("<<", "shl"), (">>", "shr")] {
            let out = run(&format!(
                "pub f = function (a: {name}) -> {name} {{ a {op} 3 }};\n\
                 pub g = function (a: {name}, b: {name}, small: Lt(nat(b), {bits}))\n\
                 \x20   -> {name} {{ a {op} b }};\n"
            ));
            assert_eq!(codes(&out), none(), "{name} {op}");
            let call = format!("{operation}(Unsigned, {width}, a, 3, ");
            assert!(out.dump.contains(&call), "{name} {op}: {}", out.dump);
            // A count of the width itself is one too many.
            let wide = run(&format!(
                "pub f = function (a: {name}) -> {name} {{ a {op} {bits} }};\n"
            ));
            assert_eq!(wide.codes(), vec!["LUS3001"], "{name} {op}");
            assert_eq!(wide.field("goal"), vec![format!("Shifts({bits})")]);
        }
    }
}

// ---- what an operator owes, on a signed type -------------------------------

#[test]
fn arithmetic_of_a_signed_type_owes_its_two_bounds_over_int() {
    for (name, width) in signed() {
        for (op, former, operation) in [("+", "Add", "add_exact"), ("-", "Sub", "sub_exact")] {
            // With nothing in scope the lower bound, the first of the two,
            // is what fails.
            let bare = run(&format!(
                "pub f = function (a: {name}, b: {name}) -> {name} {{ a {op} b }};\n"
            ));
            assert_eq!(bare.codes(), vec!["LUS3001"], "{name} {op}");
            let goal = format!("Fits({former}, a, b)");
            assert_eq!(bare.field("goal"), vec![goal], "{name} {op}");
            // Of two operands that are small both bounds are decided.
            let out = run(&format!(
                "pub f = function (\n\
                 \x20   a: {name},\n\
                 \x20   b: {name},\n\
                 \x20   a_low: IntLe(-100, int(a)),\n\
                 \x20   a_high: IntLt(int(a), 100),\n\
                 \x20   b_low: IntLe(-100, int(b)),\n\
                 \x20   b_high: IntLt(int(b), 100),\n\
                 ) -> {name} {{ a {op} b }};\n"
            ));
            assert_eq!(codes(&out), none(), "{name} {op}");
            let call = format!("{operation}(Signed, {width}, a, b, ");
            assert!(out.dump.contains(&call), "{name} {op}: {}", out.dump);
        }
    }
}

#[test]
fn a_sum_of_a_signed_type_that_does_not_fit_is_refused() {
    for (name, _) in signed() {
        // Two numbers that are not below zero: the sum is not below the
        // lowest value, and nothing says it is not above the highest.
        let above = run(&format!(
            "pub f = function (a: {name}, b: {name}, a_low: IntLe(0, int(a)), b_low: IntLe(0, int(b)))\n\
             \x20   -> {name} {{ a + b }};\n"
        ));
        assert_eq!(above.codes(), vec!["LUS3001"], "{name}");
        assert_eq!(above.field("goal"), vec!["Under(Add, a, b)"], "{name}");
        // Two numbers that are not above zero: the lower bound fails.
        let below = run(&format!(
            "pub f = function (a: {name}, b: {name}, a_high: IntLe(int(a), 0), b_high: IntLe(int(b), 0))\n\
             \x20   -> {name} {{ a + b }};\n"
        ));
        assert_eq!(below.codes(), vec!["LUS3001"], "{name}");
        assert_eq!(below.field("goal"), vec!["Fits(Add, a, b)"], "{name}");
        // One of each sign always fits.
        let mixed = run(&format!(
            "pub f = function (a: {name}, b: {name}, a_low: IntLe(0, int(a)), b_high: IntLe(int(b), 0))\n\
             \x20   -> {name} {{ a + b }};\n"
        ));
        assert_eq!(codes(&mixed), none(), "{name}");
    }
}

#[test]
fn a_product_of_a_signed_type_is_decided_by_a_literal_and_not_of_two_variables() {
    for (name, _) in signed() {
        let out = run(&format!(
            "pub f = function (a: {name}, low: IntLe(-100, int(a)), high: IntLt(int(a), 100))\n\
             \x20   -> {name} {{ a * 3 }};\n\
             pub g = function (a: {name}, low: IntLe(-100, int(a)), high: IntLt(int(a), 100))\n\
             \x20   -> {name} {{ -3 * a }};\n"
        ));
        assert_eq!(codes(&out), none(), "{name}");
        // A product of two variables is one atom, which nothing bounds.
        let two = run(&format!(
            "pub f = function (a: {name}, b: {name}, a_is: Eq(int(a), 2), b_is: Eq(int(b), 3))\n\
             \x20   -> {name} {{ a * b }};\n"
        ));
        assert_eq!(two.codes(), vec!["LUS3001"], "{name}");
        assert_eq!(two.field("goal"), vec!["Fits(Mul, a, b)"], "{name}");
    }
}

#[test]
fn a_division_of_a_signed_type_by_a_literal_is_decided_and_rounds_towards_zero() {
    let out = run("pub f = function (a: i16) -> i16 {\n\
         \x20   h = a / 2;\n\
         \x20   high: IntLe(int(h), 16383) = _;\n\
         \x20   low: IntLe(-16384, int(h)) = _;\n\
         \x20   h\n\
         };\n\
         pub g = function (a: i16, below: IntLt(int(a), 0)) -> i16 {\n\
         \x20   r = a % 4;\n\
         \x20   sign: IntLe(int(r), 0) = _;\n\
         \x20   least: IntLe(-3, int(r)) = _;\n\
         \x20   r\n\
         };\n");
    assert_eq!(codes(&out), none());
    assert!(
        out.dump.contains("div_exact(Signed, W16, a, 2, "),
        "{}",
        out.dump
    );
    // The quotient of the highest value is the highest quotient.
    let tight = run("pub f = function (a: i16) -> i16 {\n\
         \x20   h = a / 2;\n\
         \x20   high: IntLe(int(h), 16382) = _;\n\
         \x20   h\n\
         };\n");
    assert_eq!(tight.codes(), vec!["LUS3001"]);
    assert_eq!(
        tight.field("counterexample"),
        vec!["int(h)=16383", "int(a)=32766"]
    );
    let zero = run("pub f = function (a: i16) -> i16 { a / 0 };\n");
    assert_eq!(zero.codes().len(), 1);
}

#[test]
fn a_shift_of_a_signed_type_owes_two_facts_of_its_count() {
    for (name, _) in signed() {
        for op in ["<<", ">>"] {
            // That the count is not below zero is the first of the two.
            let bare = run(&format!(
                "pub f = function (a: {name}, b: {name}) -> {name} {{ a {op} b }};\n"
            ));
            assert_eq!(bare.codes(), vec!["LUS3001"], "{name} {op}");
            assert_eq!(bare.field("goal"), vec!["Counts(b)"], "{name} {op}");
            // That it is below the width is the second.
            let half = run(&format!(
                "pub f = function (a: {name}, b: {name}, low: IntLe(0, int(b)))\n\
                 \x20   -> {name} {{ a {op} b }};\n"
            ));
            assert_eq!(half.codes(), vec!["LUS3001"], "{name} {op}");
            assert_eq!(half.field("goal"), vec!["Shifts(b)"], "{name} {op}");
            let out = run(&format!(
                "pub f = function (a: {name}, b: {name}, low: IntLe(0, int(b)), high: IntLt(int(b), 16))\n\
                 \x20   -> {name} {{ a {op} b }};\n"
            ));
            assert_eq!(codes(&out), none(), "{name} {op}");
        }
    }
}

// ---- the value of an integer is in the range of its type -------------------

#[test]
fn a_nat_is_below_pow2_of_the_width_of_its_type() {
    for (name, _, bits) in unsigned() {
        let bound = pow2(bits);
        let out = run(&format!(
            "pub f = function (a: {name}) -> {name} {{ keep: Lt(nat(a), {bound}) = _; a }};\n"
        ));
        assert_eq!(codes(&out), none(), "{name}");
        // One less is the highest value, which the type holds.
        let highest = (1u128 << bits) - 1;
        let tight = run(&format!(
            "pub f = function (a: {name}) -> {name} {{ keep: Lt(nat(a), {highest}) = _; a }};\n"
        ));
        assert_eq!(tight.codes(), vec!["LUS3001"], "{name}");
        assert_eq!(
            tight.field("counterexample"),
            vec![format!("nat(a)={highest}")],
            "{name}"
        );
    }
}

#[test]
fn an_int_of_a_signed_type_is_within_the_range_of_the_type() {
    let out = run("pub f = function (a: i16) -> i16 {\n\
         \x20   low: IntLe(-32768, int(a)) = _;\n\
         \x20   high: IntLt(int(a), 32768) = _;\n\
         \x20   a\n\
         };\n");
    assert_eq!(codes(&out), none());
    let low = run("pub f = function (a: i16) -> i16 { low: IntLe(-32767, int(a)) = _; a };\n");
    assert_eq!(low.codes(), vec!["LUS3001"]);
    assert_eq!(low.field("counterexample"), vec!["int(a)=-32768"]);
    let high = run("pub f = function (a: i16) -> i16 { high: IntLt(int(a), 32767) = _; a };\n");
    assert_eq!(high.codes(), vec!["LUS3001"]);
    assert_eq!(high.field("counterexample"), vec!["int(a)=32767"]);
}

#[test]
fn an_int_of_an_unsigned_type_is_its_nat() {
    let out = run("pub f = function (a: u8, small: Lt(nat(a), 10)) -> u8 {\n\
         \x20   low: IntLe(0, int(a)) = _;\n\
         \x20   high: IntLt(int(a), 256) = _;\n\
         \x20   same: IntLt(int(a), 10) = _;\n\
         \x20   a\n\
         };\n");
    assert_eq!(codes(&out), none());
}

#[test]
fn the_order_of_a_signed_type_is_decided() {
    for (name, _) in signed() {
        // It is transitive, and of two values that differ one is below the
        // other.
        let out = run(&format!(
            "pub trans = function (\n\
             \x20   a: {name},\n\
             \x20   b: {name},\n\
             \x20   c: {name},\n\
             \x20   ab: IntLt(int(a), int(b)),\n\
             \x20   bc: IntLt(int(b), int(c)),\n\
             ) -> {name} {{ keep: IntLt(int(a), int(c)) = _; a }};\n\
             pub total = function (\n\
             \x20   a: {name},\n\
             \x20   b: {name},\n\
             \x20   no_lt: Not(IntLt(int(a), int(b))),\n\
             \x20   no_eq: Not(Eq(a, b)),\n\
             ) -> {name} {{ keep: IntLt(int(b), int(a)) = _; a }};\n"
        ));
        assert_eq!(codes(&out), none(), "{name}");
        // Without the hypothesis that the two differ they may be the same.
        let same = run(&format!(
            "pub total = function (a: {name}, b: {name}, no_lt: Not(IntLt(int(a), int(b))))\n\
             \x20   -> {name} {{ keep: IntLt(int(b), int(a)) = _; a }};\n"
        ));
        assert_eq!(same.codes(), vec!["LUS3001"], "{name}");
    }
}

#[test]
fn two_integers_that_are_equal_have_one_value() {
    // An `Eq` between two integers identifies their values (`lang.md` 3.1),
    // on an unsigned type and on a signed one.
    for (name, sign, _, _) in TYPES {
        let (value, order) = match sign {
            "Unsigned" => ("nat", "Le"),
            _ => ("int", "IntLe"),
        };
        let out = run(&format!(
            "pub f = function (a: {name}, b: {name}, same: Eq(a, b)) -> {name} {{\n\
             \x20   keep: Eq({value}(a), {value}(b)) = _;\n\
             \x20   also: {order}({value}(a), {value}(b)) = _;\n\
             \x20   a\n\
             }};\n"
        ));
        assert_eq!(codes(&out), none(), "{name}");
        let apart = run(&format!(
            "pub f = function (a: {name}, b: {name}) -> {name} {{\n\
             \x20   keep: {order}({value}(a), {value}(b)) = _;\n\
             \x20   a\n\
             }};\n"
        ));
        assert_eq!(apart.codes(), vec!["LUS3001"], "{name}");
    }
}

// ---- a division by a literal -----------------------------------------------

#[test]
fn a_quotient_and_a_remainder_by_a_literal_are_interpreted() {
    for (name, _, _) in unsigned() {
        let out = run(&format!(
            "pub f = function (a: {name}) -> {name} {{\n\
             \x20   h = a / 2;\n\
             \x20   keep: Le(nat(h), nat(a)) = _;\n\
             \x20   h\n\
             }};\n\
             pub g = function (a: {name}) -> {name} {{\n\
             \x20   r = a % 8;\n\
             \x20   keep: Lt(nat(r), 8) = _;\n\
             \x20   r\n\
             }};\n"
        ));
        assert_eq!(codes(&out), none(), "{name}");
        let tight = run(&format!(
            "pub g = function (a: {name}) -> {name} {{\n\
             \x20   r = a % 8;\n\
             \x20   keep: Lt(nat(r), 7) = _;\n\
             \x20   r\n\
             }};\n"
        ));
        assert_eq!(tight.codes(), vec!["LUS3001"], "{name}");
    }
}

#[test]
fn the_middle_of_two_bounds_is_between_them() {
    // The sum of the two bounds may not fit, so the middle is written from
    // the lower one.
    let out = run(
        "pub mid = function (lower: u64, upper: u64, low: Lt(nat(lower), nat(upper))) -> u64 {\n\
         \x20   mid = lower + { upper - lower } / 2;\n\
         \x20   above: Le(nat(lower), nat(mid)) = _;\n\
         \x20   below: Lt(nat(mid), nat(upper)) = _;\n\
         \x20   mid\n\
         };\n",
    );
    assert_eq!(codes(&out), none());
}

// ---- the equation an operator leaves ---------------------------------------

#[test]
fn the_equation_of_an_operator_is_a_hypothesis_of_a_later_hole() {
    for (name, _, bits) in unsigned() {
        let bound = pow2(bits);
        // The sum is `add(nat(a), nat(b))`, so `b` is not above it.
        let out = run(&format!(
            "pub f = function (a: {name}, b: {name}, room: Lt(add(nat(a), nat(b)), {bound}))\n\
             \x20   -> {name} {{ a + b - b }};\n"
        ));
        assert_eq!(codes(&out), none(), "{name}");
        // Without the equation of the sum nothing says so.
        let apart = run(&format!(
            "pub f = function (sum: {name}, b: {name}) -> {name} {{ sum - b }};\n"
        ));
        assert_eq!(apart.codes(), vec!["LUS3001"], "{name}");
    }
}

#[test]
fn operators_are_bound_left_to_right_each_at_the_type_of_its_operands() {
    let out = run("pub f = function (a: i16, b: i16, c: i16) -> i16 { a & b | c ^ 1 };\n");
    assert_eq!(codes(&out), none());
    for call in ["and(Signed, W16, a, b)", "xor(Signed, W16, c, 1)"] {
        assert!(out.dump.contains(call), "{}", out.dump);
    }
    assert!(out.dump.contains("or(Signed, W16, "), "{}", out.dump);
}

// ---- nat and int of a literal ----------------------------------------------

#[test]
fn nat_of_a_literal_is_that_literal_as_a_nat() {
    for (name, _, _) in unsigned() {
        let out = run(&format!(
            "pub seven: {name} = 7;\n\
             pub same: Eq(nat(seven), 7) = .Refl;\n"
        ));
        assert_eq!(codes(&out), none(), "{name}");
    }
}

#[test]
fn int_of_a_literal_is_that_literal_as_an_int() {
    for (name, _, _, _) in TYPES {
        let out = run(&format!(
            "pub seven: {name} = 7;\n\
             pub same: Eq(int(seven), 7) = .Refl;\n\
             pub spelled: Eq(int(seven), .NonNeg(7)) = .Refl;\n"
        ));
        assert_eq!(codes(&out), none(), "{name}");
    }
    for (name, _) in signed() {
        let out = run(&format!(
            "pub low: {name} = -7;\n\
             pub same: Eq(int(low), -7) = .Refl;\n\
             pub spelled: Eq(int(low), .Neg(6)) = .Refl;\n"
        ));
        assert_eq!(codes(&out), none(), "{name}");
        let other = run(&format!(
            "pub low: {name} = -7;\n\
             pub same: Eq(int(low), 7) = .Refl;\n"
        ));
        assert_eq!(other.codes().len(), 1, "{name}");
    }
}

// ---- two addresses ----------------------------------------------------------

/// The names of `memory.lus` that `==` on two addresses reads.
const MEMORY: &str = "\
pub extern Ref: function (T: 1 Type) -> * Type;
pub extern address: function (T: 1 Type, at: Ref(T)) -> u64;
pub extern eq_ref: function (T: 1 Type, a: Ref(T), b: Ref(T))
    -> Dec(Eq(address(at = a), address(at = b)));
";

#[test]
fn two_addresses_are_compared_by_their_numbers() {
    let out = as_written(&[
        ("lib/prelude.lus", PRELUDE),
        ("lib/machine.lus", MACHINE),
        ("lib/memory.lus", MEMORY),
        (
            "main.lus",
            "(Ref, address) = std.memory;\n\
             pub same = function (a: Ref(u8), b: Ref(u8))\n\
             \x20   -> Dec(Eq(address(at = a), address(at = b))) { a == b };\n",
        ),
    ]);
    assert_eq!(codes(&out), none());
    assert!(out.dump.contains("eq_ref(u8, a, b)"), "{}", out.dump);
    // No other operator takes an address.
    let less = as_written(&[
        ("lib/prelude.lus", PRELUDE),
        ("lib/machine.lus", MACHINE),
        ("lib/memory.lus", MEMORY),
        (
            "main.lus",
            "(Ref) = std.memory;\n\
             pub less = function (a: Ref(u8), b: Ref(u8)) -> Unit { match a < b { _ { .Unit } } };\n",
        ),
    ]);
    assert_eq!(less.codes(), vec!["LUS2001"]);
    assert_eq!(less.field("expected"), vec!["an integer type"]);
}

// ---- the operations on literals ---------------------------------------------

#[test]
fn an_operation_on_two_literals_is_the_value_its_equation_names() {
    // The keys are written: two literals give none. What arithmetic owes on
    // a signed type is a fact of `Int`, so the signed cases are the
    // operations that owe nothing.
    let cases = [
        ("add_exact", "4", "3", "Unsigned", "W8", "sum", "7"),
        ("sub_exact", "7", "4", "Unsigned", "W64", "diff", "3"),
        ("div_exact", "7", "2", "Unsigned", "W16", "quotient", "3"),
        ("rem_exact", "7", "2", "Unsigned", "W64", "remainder", "1"),
        ("and", "12", "10", "Unsigned", "W8", "result", "8"),
        ("or", "12", "10", "Unsigned", "W64", "result", "14"),
        ("and", "-4", "7", "Signed", "W16", "result", "4"),
        ("or", "-128", "1", "Signed", "W8", "result", "-127"),
        ("xor", "-1", "1", "Signed", "W8", "result", "-2"),
        ("xor", "-1", "1", "Signed", "W32", "result", "-2"),
        // The bits pushed past the width are lost.
        ("shl", "200", "1", "Unsigned", "W8", "result", "144"),
        ("shl", "200", "1", "Unsigned", "W16", "result", "400"),
        ("shr", "200", "3", "Unsigned", "W8", "result", "25"),
    ];
    for (operation, a, b, sign, width, field, value) in cases {
        let call =
            format!("{operation}(a = {a}, b = {b}, sign = .{sign}, width = .{width}).{field}");
        let out = run(&format!("pub same: Eq({call}, {value}) = .Refl;\n"));
        assert_eq!(codes(&out), none(), "{call}");
        let other = run(&format!("pub same: Eq({call}, 5) = .Refl;\n"));
        assert_eq!(other.codes().len(), 1, "{call}");
    }
}

#[test]
fn an_operation_whose_result_does_not_fit_has_no_value() {
    // The sum is one past the highest value of a `u8`, so the hole of what
    // the operation owes fails and the call computes nothing.
    let out = run(
        "pub same: Eq(add_exact(a = 200, b = 56, sign = .Unsigned, width = .W8).sum, 0) = .Refl;\n",
    );
    assert!(
        out.codes().contains(&"LUS3001".to_string()),
        "{:?}",
        out.codes()
    );
}

// ---- a library that has `u64` alone ----------------------------------------

/// The machine module of a library that declares `u64` as a type of its own
/// and the five externs of its operators.
const U64_ALONE: &str = "\
pub extern u64: * Type;
pub extern nat: function (x: u64) -> Nat;
pub extern lt_u64: function (a: u64, b: u64) -> Dec(Lt(nat(a), nat(b)));
pub extern eq_u64: function (a: u64, b: u64) -> Dec(Eq(a, b));
pub extern add_u64: function (a: u64, b: u64, room: Le(nat(a), add(nat(a), nat(b))))
    -> (sum: u64, eq: Eq(nat(sum), add(nat(a), nat(b))));
pub extern sub_u64: function (a: u64, b: u64, above: Le(nat(b), nat(a)))
    -> (diff: u64, eq: Eq(nat(diff), sub(nat(a), nat(b))));
";

#[test]
fn a_library_that_declares_the_externs_of_u64_is_read_by_them() {
    let out = as_written(&[
        ("lib/prelude.lus", PRELUDE),
        ("lib/machine.lus", U64_ALONE),
        (
            "main.lus",
            "pub f = function (a: u64, b: u64) -> u64 { a + b };\n\
             pub g = function (a: u64, b: u64) -> Dec(Lt(nat(a), nat(b))) { a < b };\n",
        ),
    ]);
    assert_eq!(codes(&out), none());
    assert!(out.dump.contains("add_u64(a, b, "), "{}", out.dump);
    assert!(out.dump.contains("lt_u64(a, b)"), "{}", out.dump);
}

#[test]
fn an_operator_whose_operation_the_library_lacks_names_it() {
    // The library declares `Integer` and no `mul_exact`.
    let machine = MACHINE.replace("pub extern mul_exact:", "pub extern mul_other:");
    let out = as_written(&[
        ("lib/prelude.lus", PRELUDE),
        ("lib/machine.lus", &machine),
        (
            "main.lus",
            "pub f = function (a: u8, b: u8) -> u8 { a * b };\n",
        ),
    ]);
    assert_eq!(out.codes(), vec!["LUS1004"]);
    assert_eq!(out.field("name"), vec!["mul_exact"]);
}
