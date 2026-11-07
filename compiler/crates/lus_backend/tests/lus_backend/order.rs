//! A `match` on the order of two integers, lowered to the comparisons that
//! tell its outcomes apart (`lang.md` 5). Each program is written in the text
//! form, with a function that decides an order the way `std` writes
//! `decide_order_of_fixed_integer`, and a caller that matches on it. The pass
//! runs, the program still verifies, and it gives what it gave before on
//! every order of its two numbers.

use lus_backend::layout::Target;
use lus_backend::lower::order::branch_on_orders;
use lus_backend::rir::interp::{Steps, Strict, Value, run_function};
use lus_backend::rir::parse::parse_program;
use lus_backend::rir::print::print_program;
use lus_backend::rir::verify::verify;
use lus_backend::rir::{FuncId, Program, Ty};

/// Reads a program in the text form. A text that does not read is a mistake
/// in the test itself.
fn program(text: &str) -> Program {
    match parse_program(text) {
        Ok(program) => program,
        Err(found) => {
            let lines: Vec<String> = found.iter().map(|error| error.to_string()).collect();
            panic!("this text does not read:\n{text}\n{}", lines.join("\n"));
        }
    }
}

/// The program after the pass, which still verifies.
fn branched(text: &str) -> Program {
    let mut program = program(text);
    branch_on_orders(&mut program);
    assert!(verify(&program).is_ok(), "{}", print_program(&program));
    program
}

/// The function named `name`.
fn named(program: &Program, name: &str) -> FuncId {
    let index = program
        .functions
        .iter()
        .position(|function| function.name == name)
        .unwrap_or_else(|| panic!("no function {name}"));
    FuncId::new(u32::try_from(index).unwrap_or(u32::MAX))
}

/// What `pick` gives on `a` and `b`, as bits of a byte.
fn pick(program: &Program, a: u64, b: u64) -> Option<(Ty, u64)> {
    let args = [
        Value::integer(Ty::I8, a).unwrap_or_else(|| panic!("{a} is no byte")),
        Value::integer(Ty::I8, b).unwrap_or_else(|| panic!("{b} is no byte")),
    ];
    let (values, _) = run_function(
        program,
        Target::X8664Linux,
        named(program, "pick"),
        &args,
        Steps::DEFAULT,
        Strict::Yes,
    )
    .unwrap_or_else(|error| panic!("{error:?}\n{}", print_program(program)));
    values.first().and_then(Value::integer_bits)
}

/// `pick` gives the same before the pass and after it, on bytes below,
/// equal to and above each other, read signed and unsigned.
fn same_on_every_order(text: &str) {
    let before = program(text);
    let after = branched(text);
    let numbers = [0, 1, 2, 0x7f, 0x80, 0xfe, 0xff];
    for a in numbers {
        for b in numbers {
            assert_eq!(pick(&before, a, b), pick(&after, a, b), "{a} and {b}");
        }
    }
}

/// The variants, and `decide` as `std` writes the order of a fixed integer:
/// `a < b`, then `a == b`. `LESS` stands for the comparison it makes of a sign.
fn head(less: &str) -> String {
    format!(
        "variant Decision {{ Yes; No; }}
variant Comparison {{ Less; Equal; Greater; }}
function decide(v0: i8, v1: i8) -> (Comparison) total {{
b0(v0: i8, v1: i8):
    v2 = compare {less} i8 v0, v1 : Decision
    switch v2 {{ Yes => b1, No => b2 }}
b1():
    v3 = make Comparison.Less()
    return v3
b2():
    v4 = compare eq i8 v0, v1 : Decision
    switch v4 {{ Yes => b3, No => b4 }}
b3():
    v5 = make Comparison.Equal()
    return v5
b4():
    v6 = make Comparison.Greater()
    return v6
}}
"
    )
}

/// A caller that gives 1, 2 or 3 by the order of its two numbers.
const THREE_ARMS: &str = "function pick(v0: i8, v1: i8) -> (i8) total {
b0(v0: i8, v1: i8):
    v2 = call decide(v0, v1)
    switch v2 { Less => b1, Equal => b2, Greater => b3 }
b1():
    v3 = const i8 1
    return v3
b2():
    v4 = const i8 2
    return v4
b3():
    v5 = const i8 3
    return v5
}
";

#[test]
fn a_match_of_three_arms_on_an_order_is_equality_then_one_comparison() {
    let text = format!("{}{THREE_ARMS}", head("ult"));
    let found = print_program(&branched(&text));
    let pick = found
        .split("function pick")
        .nth(1)
        .unwrap_or_else(|| panic!("{found}"));
    assert!(!pick.contains("call decide"), "{found}");
    let equal = pick.find("compare eq i8 v0, v1").unwrap_or(usize::MAX);
    let above = pick.find("compare ult i8 v1, v0").unwrap_or(usize::MAX);
    assert!(equal < above && above < usize::MAX, "{found}");
    // The second comparison is in the block right after the first.
    assert!(pick.contains("No => b1 }\nb1():\n    v"), "{found}");
    same_on_every_order(&text);
}

#[test]
fn a_signed_order_compares_signed_numbers() {
    let text = format!("{}{THREE_ARMS}", head("slt"));
    let found = print_program(&branched(&text));
    assert!(found.contains("compare slt i8 v1, v0"), "{found}");
    same_on_every_order(&text);
}

#[test]
fn two_arms_on_an_order_are_one_comparison() {
    // `Less` and `Greater` go to one block: what is asked is `a == b`.
    let apart = "function pick(v0: i8, v1: i8) -> (i8) total {
b0(v0: i8, v1: i8):
    v2 = call decide(v0, v1)
    switch v2 { Less => b1, Equal => b2, Greater => b1 }
b1():
    v3 = const i8 1
    return v3
b2():
    v4 = const i8 2
    return v4
}
";
    let text = format!("{}{apart}", head("ult"));
    let found = print_program(&branched(&text));
    let pick = found.split("function pick").nth(1).unwrap_or_default();
    assert!(!pick.contains("call decide"), "{found}");
    assert_eq!(pick.matches("compare").count(), 1, "{found}");
    assert!(pick.contains("compare eq i8 v0, v1"), "{found}");
    same_on_every_order(&text);
}

#[test]
fn an_order_whose_result_is_used_again_stays_a_call() {
    let kept = "function pick(v0: i8, v1: i8) -> (i8) total {
b0(v0: i8, v1: i8):
    v2 = call decide(v0, v1)
    switch v2 { Less => b1, Equal => b2, Greater => b2 }
b1():
    v3 = const i8 1
    return v3
b2():
    jump b3(v2)
b3(v4: Comparison):
    switch v4 { Less => b1, Equal => b4, Greater => b5 }
b4():
    v5 = const i8 2
    return v5
b5():
    v6 = const i8 3
    return v6
}
";
    let text = format!("{}{kept}", head("ult"));
    let found = print_program(&branched(&text));
    assert!(found.contains("call decide(v0, v1)"), "{found}");
}

#[test]
fn a_function_marked_noinline_keeps_its_calls() {
    let text = format!("{}{THREE_ARMS}", head("ult")).replace(
        "-> (Comparison) total {",
        "-> (Comparison) total noinline {",
    );
    let found = print_program(&branched(&text));
    assert!(found.contains("call decide(v0, v1)"), "{found}");
}

#[test]
fn a_function_that_does_more_than_compare_decides_no_order() {
    // `decide` adds before it compares: its result is no function of the
    // order of its parameters alone.
    let text = format!("{}{THREE_ARMS}", head("ult")).replace(
        "    v2 = compare ult i8 v0, v1 : Decision",
        "    v7 = const i8 1\n    v8 = int add i8 v0, v7\n    v2 = compare ult i8 v8, v1 : Decision",
    );
    let found = print_program(&branched(&text));
    assert!(found.contains("call decide(v0, v1)"), "{found}");
    same_on_every_order(&text);
}
