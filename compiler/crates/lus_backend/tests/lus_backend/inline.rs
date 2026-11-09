//! A `match` on what a small function returns, with the function put in
//! place and each return jumping to its arm (`lang.md` 5). Each program is
//! written in the text form, the pass runs, the program still verifies, and
//! `pick` gives on every pair of bytes what it gave before.

use lus_backend::layout::Target;
use lus_backend::lower::inline::inline_matched_calls;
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

/// What `pick` gives on `a` and `b`, as bits of a byte.
fn pick(program: &Program, a: u64, b: u64) -> Option<(Ty, u64)> {
    let index = program
        .functions
        .iter()
        .position(|function| function.name == "pick")
        .unwrap_or_else(|| panic!("no function pick"));
    let args = [
        Value::integer(Ty::I8, a).unwrap_or_else(|| panic!("{a} is no byte")),
        Value::integer(Ty::I8, b).unwrap_or_else(|| panic!("{b} is no byte")),
    ];
    let (values, _) = run_function(
        program,
        Target::X8664Linux,
        FuncId::new(u32::try_from(index).unwrap_or(u32::MAX)),
        &args,
        Steps::DEFAULT,
        Strict::Yes,
    )
    .unwrap_or_else(|error| panic!("{error:?}\n{}", print_program(program)));
    values.first().and_then(Value::integer_bits)
}

/// The text of `pick` after the pass, which leaves a program that verifies
/// and gives what it gave before, on bytes below, equal to and above each
/// other.
fn inlined(text: &str) -> String {
    let before = program(text);
    let mut after = program(text);
    inline_matched_calls(&mut after);
    let printed = print_program(&after);
    assert!(verify(&after).is_ok(), "{printed}");
    let numbers = [0, 1, 2, 0x7f, 0x80, 0xfe, 0xff];
    for a in numbers {
        for b in numbers {
            assert_eq!(pick(&before, a, b), pick(&after, a, b), "{a} and {b}");
        }
    }
    let after = printed
        .split("function pick")
        .nth(1)
        .unwrap_or_else(|| panic!("{printed}"));
    // Up to the function after it, if one follows.
    after
        .split("\nfunction ")
        .next()
        .unwrap_or(after)
        .to_string()
}

/// `decide` as `std` writes the order of a fixed integer: `a == b`, then
/// `b < a`.
const DECIDE: &str = "variant Decision { Yes; No; }
variant Comparison { Less; Equal; Greater; }
function decide(v0: i8, v1: i8) -> (Comparison) total {
b0(v0: i8, v1: i8):
    v2 = compare eq i8 v0, v1 : Decision
    switch v2 { Yes => b1, No => b2 }
b1():
    v3 = make Comparison.Equal()
    return v3
b2():
    v4 = compare ult i8 v1, v0 : Decision
    switch v4 { Yes => b3, No => b4 }
b3():
    v5 = make Comparison.Greater()
    return v5
b4():
    v6 = make Comparison.Less()
    return v6
}
";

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
fn a_match_on_an_order_runs_its_comparisons_as_written() {
    let pick = inlined(&format!("{DECIDE}{THREE_ARMS}"));
    assert!(!pick.contains("call") && !pick.contains("make"), "{pick}");
    let equal = pick.find("compare eq i8").unwrap_or(usize::MAX);
    let above = pick.find("compare ult i8").unwrap_or(usize::MAX);
    assert!(equal < above && above < usize::MAX, "{pick}");
}

#[test]
fn a_return_of_a_constructor_with_a_field_jumps_to_its_arm_with_the_field() {
    let text = "variant Decision { Yes; No; }
variant Maybe { None; Some(i8); }
function above(v0: i8, v1: i8) -> (Maybe) total {
b0(v0: i8, v1: i8):
    v2 = compare ult i8 v1, v0 : Decision
    switch v2 { Yes => b1, No => b2 }
b1():
    v3 = int sub i8 v0, v1
    v4 = make Maybe.Some(v3)
    return v4
b2():
    v5 = make Maybe.None()
    return v5
}
function pick(v0: i8, v1: i8) -> (i8) total {
b0(v0: i8, v1: i8):
    v2 = call above(v0, v1)
    switch v2 { None => b1, Some => b2 }
b1():
    v3 = const i8 0
    return v3
b2(v4: i8):
    return v4
}
";
    let pick = inlined(text);
    assert!(!pick.contains("call") && !pick.contains("make"), "{pick}");
}

#[test]
fn an_order_built_from_another_is_put_in_place_level_by_level() {
    // `reversed` matches on `decide` and gives the other side.
    let text = format!(
        "{DECIDE}function reversed(v0: i8, v1: i8) -> (Comparison) total {{
b0(v0: i8, v1: i8):
    v2 = call decide(v0, v1)
    switch v2 {{ Less => b1, Equal => b2, Greater => b3 }}
b1():
    v3 = make Comparison.Greater()
    return v3
b2():
    v4 = make Comparison.Equal()
    return v4
b3():
    v5 = make Comparison.Less()
    return v5
}}
{}",
        THREE_ARMS.replace("call decide", "call reversed")
    );
    let pick = inlined(&text);
    assert!(!pick.contains("call") && !pick.contains("make"), "{pick}");
    assert_eq!(pick.matches("compare").count(), 2, "{pick}");
}

/// `reversed` as the `index`th level of a chain: it matches on the level
/// below and gives the other side.
fn level(index: usize) -> String {
    let below = match index {
        1 => "decide".to_string(),
        _ => format!("reversed{}", index - 1),
    };
    format!(
        "function reversed{index}(v0: i8, v1: i8) -> (Comparison) total {{
b0(v0: i8, v1: i8):
    v2 = call {below}(v0, v1)
    switch v2 {{ Less => b1, Equal => b2, Greater => b3 }}
b1():
    v3 = make Comparison.Greater()
    return v3
b2():
    v4 = make Comparison.Equal()
    return v4
b3():
    v5 = make Comparison.Less()
    return v5
}}
"
    )
}

#[test]
fn an_order_built_from_orders_at_any_depth_is_put_in_place_whatever_the_order_of_the_text() {
    // Ten levels, each written before the one it calls: the callers come
    // first in the program, so only a walk of callees first reaches them all
    // in one walk.
    let depth = 10;
    let (variants, decide) = DECIDE.split_at(DECIDE.find("function").unwrap_or(0));
    let mut text = variants.to_string();
    text.push_str(&THREE_ARMS.replace("call decide", &format!("call reversed{depth}")));
    for index in (1..=depth).rev() {
        text.push_str(&level(index));
    }
    text.push_str(decide);
    let pick = inlined(&text);
    assert!(!pick.contains("call") && !pick.contains("make"), "{pick}");
    assert_eq!(pick.matches("compare").count(), 2, "{pick}");
}

#[test]
fn a_make_read_by_more_than_the_return_stays() {
    // `wrapped` puts what it returns in another value too: the return jumps
    // to its arm, and the `make` stays for the other reader.
    let text = "variant Maybe { None; Some(i8); }
variant Box { Empty; Has(Maybe); }
function wrapped(v0: i8, v1: i8) -> (Maybe) total {
b0(v0: i8, v1: i8):
    v2 = make Maybe.Some(v0)
    v3 = make Box.Has(v2)
    return v2
}
function pick(v0: i8, v1: i8) -> (i8) total {
b0(v0: i8, v1: i8):
    v2 = call wrapped(v0, v1)
    switch v2 { None => b1, Some => b2 }
b1():
    v3 = const i8 0
    return v3
b2(v4: i8):
    return v4
}
";
    let pick = inlined(text);
    assert!(!pick.contains("call"), "{pick}");
    assert!(pick.contains("make Maybe.Some"), "{pick}");
}

#[test]
fn a_call_keeps_its_place_where_the_pass_may_not_take_it() {
    // A callee marked `noinline`.
    let marked = format!("{DECIDE}{THREE_ARMS}").replace(
        "-> (Comparison) total {",
        "-> (Comparison) total noinline {",
    );
    assert!(inlined(&marked).contains("call decide"));
    // A callee marked `cold`: it is called rarely, and its code stays out of
    // the caller's path.
    let cold = format!("{DECIDE}{THREE_ARMS}")
        .replace("-> (Comparison) total {", "-> (Comparison) total cold {");
    assert!(inlined(&cold).contains("call decide"));
    // A result read again after the `switch`.
    let again = format!(
        "{DECIDE}function pick(v0: i8, v1: i8) -> (i8) total {{
b0(v0: i8, v1: i8):
    v2 = call decide(v0, v1)
    switch v2 {{ Less => b1, Equal => b2, Greater => b2 }}
b1():
    v3 = const i8 1
    return v3
b2():
    jump b3(v2)
b3(v4: Comparison):
    switch v4 {{ Less => b1, Equal => b4, Greater => b5 }}
b4():
    v5 = const i8 2
    return v5
b5():
    v6 = const i8 3
    return v6
}}
"
    );
    assert!(inlined(&again).contains("call decide"));
    // A callee that returns what it did not make: the tag is not known.
    let passed = "variant Decision { Yes; No; }
variant Comparison { Less; Equal; Greater; }
function forward(v0: Comparison) -> (Comparison) total {
b0(v0: Comparison):
    return v0
}
function pick(v0: i8, v1: i8) -> (i8) total {
b0(v0: i8, v1: i8):
    v2 = make Comparison.Equal()
    v3 = call forward(v2)
    switch v3 { Less => b1, Equal => b2, Greater => b1 }
b1():
    v4 = const i8 1
    return v4
b2():
    v5 = const i8 2
    return v5
}
";
    assert!(inlined(passed).contains("call forward"));
}

#[test]
fn the_arm_of_a_constructor_the_callee_never_gives_goes() {
    // `twice` only gives `Some`: the arm of `None` is reached by no path,
    // and a block no path reaches does not verify.
    let text = "variant Maybe { None; Some(i8); }
function twice(v0: i8, v1: i8) -> (Maybe) total {
b0(v0: i8, v1: i8):
    v2 = int add i8 v0, v1
    v3 = make Maybe.Some(v2)
    return v3
}
function pick(v0: i8, v1: i8) -> (i8) total {
b0(v0: i8, v1: i8):
    v2 = call twice(v0, v1)
    switch v2 { None => b1, Some => b2 }
b1():
    v3 = const i8 0
    return v3
b2(v4: i8):
    return v4
}
";
    let pick = inlined(text);
    assert!(
        !pick.contains("call") && !pick.contains("const i8 0"),
        "{pick}"
    );
}

#[test]
fn the_facts_of_a_parameter_put_in_place_hold_of_its_argument() {
    // `below` is told its first number is a power of two and its address is
    // never null; put in place, the copy of its entry says so of what `pick`
    // gives it. `noalias` says what a call does, and is left.
    let text = "variant Decision { Yes; No; }
variant Comparison { Less; Equal; Greater; }
function below(v0: i8 pow2, v1: i8, v2: ptr noalias nonnull deref 1) -> (Comparison) total {
b0(v0: i8, v1: i8, v2: ptr):
    v3 = compare ult i8 v1, v0 : Decision
    switch v3 { Yes => b1, No => b2 }
b1():
    v4 = make Comparison.Less()
    return v4
b2():
    v5 = make Comparison.Greater()
    return v5
}
function pick(v0: i8, v1: i8) -> (i8) total {
b0(v0: i8, v1: i8):
    v2 = const i8 8
    v3 = slot i8
    v4 = call below(v2, v0, v3)
    switch v4 { Less => b1, Equal => b2, Greater => b3 }
b1():
    v5 = const i8 1
    return v5
b2():
    v6 = const i8 2
    return v6
b3():
    v7 = const i8 3
    return v7
}
";
    let pick = inlined(text);
    assert!(!pick.contains("call"), "{pick}");
    let stated: Vec<&str> = pick
        .lines()
        .map(str::trim)
        .filter(|line| line.starts_with("assume"))
        .collect();
    assert_eq!(stated.len(), 2, "{pick}");
    assert!(stated.iter().any(|line| line.ends_with(" pow2")), "{pick}");
    assert!(
        stated.iter().any(|line| line.ends_with(" nonnull deref 1")),
        "{pick}"
    );
}

#[test]
fn an_assume_that_states_what_a_call_does_does_not_verify() {
    let text = "function f(v0: ptr) -> () total {
b0(v0: ptr):
    assume v0 noalias
    return
}
";
    assert!(verify(&program(text)).is_err());
}
