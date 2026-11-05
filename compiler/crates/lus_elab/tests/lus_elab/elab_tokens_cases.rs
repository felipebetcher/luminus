//! An address that is a `match` (`lang.md` 4.6), from source: a request
//! whose address is stuck on a scrutinee, or that an equation in scope ties
//! to an address stuck on one, is answered under each constructor of the
//! scrutinee. The tokens each case finds are taken apart in front of the
//! statement by a `match` on the scrutinee, and each comes out with the
//! type every case gives it. A scrutinee that is a call or a name with a
//! value is bound with no name first, and the `match` is on the binding.
//!
//! `peek` takes an access to a `u64` cell at any content and any part and
//! gives it back, as a function that only reads does. A read through
//! `.dereference` is the same request with a content that is `.Initialized`.
//!
//! Where the kernel refuses a program here that the elaborator and the
//! passes over the core accept, what it says is written beside it.

use crate::std_lib;
use std_lib::{Out, accepted_but, refused};

const FILE: &str = "elab_tokens_cases";

/// The declarations every program here starts with.
const PEEK: &str = "\
public external peek: function (at: Pointer(u64), c: Content(u64), access: Access(at, c, part = _))
    -> (value: u64, access);
";

/// The function of `lang.md` 4.6 that gives back the address of the larger
/// of two cells, with a fact of which one it is.
const PICK: &str = "\
pick = function (first: Pointer(u64), second: Pointer(u64), x: ghost u64, y: ghost u64,
                 left: Access(first, x, part = _), right: Access(second, y, part = _),
                 is_second: Decision(natural(x) < natural(y)))
    -> (larger: Pointer(u64),
        same: Equal(larger, match is_second { .Yes { second } .No { first } }),
        left, right) {
    match is_second {
        .Yes { (larger = second, same = .Reflexivity) }
        .No { (larger = first, same = .Reflexivity) }
    }
};
";

fn passes(name: &str, text: &str, refusals: &[&str]) -> Out {
    accepted_but(FILE, name, &format!("{PEEK}{PICK}{text}"), refusals)
}

fn fails(name: &str, code: &str, text: &str) -> Out {
    refused(FILE, name, code, &format!("{PEEK}{PICK}{text}"))
}

/// The address is a `match` on a parameter. Under `.Yes` it is `second`
/// and under `.No` it is `first`, so the access each case finds is taken
/// apart by case, and `peek` takes the one found. At the end each of
/// `left` and `right` is asked at its own address, which the tokens that
/// came out of the split are at by case: they are taken apart again. The
/// access to `third` has nothing to do with it and stays out.
#[test]
fn a_request_whose_address_is_a_match_is_answered_under_each_case() {
    let out = passes(
        "a_request_whose_address_is_a_match_is_answered_under_each_case",
        "public larger = function (first: Pointer(u64), second: Pointer(u64), third: Pointer(u64),\n\
         \x20                     x: ghost u64, y: ghost u64, z: ghost u64,\n\
         \x20                     left: Access(first, x), right: Access(second, y),\n\
         \x20                     other: Access(third, z), is_second: Decision(natural(x) < natural(y)))\n\
         \x20   -> (value: u64, left, right, other) {\n\
         \x20   at = match is_second { .Yes { second } .No { first } };\n\
         \x20   (value = got) = peek(at);\n\
         \x20   (value = got)\n\
         };\n",
        &[],
    );
    assert!(
        out.dump.contains("case: (found: tracked Access("),
        "{}",
        out.dump
    );
    assert!(!out.dump.contains("rest'1: tracked"), "{}", out.dump);
}

/// The content of the access each case finds differs, `y` under `.Yes` and
/// `x` under `.No`: the token found holds `.Initialized` of the `match` of the
/// two, the head they share, so the cell is known to be full and the read
/// goes through.
#[test]
fn a_read_whose_address_is_a_match_reads_the_content_each_case_has() {
    let out = passes(
        "a_read_whose_address_is_a_match_reads_the_content_each_case_has",
        "public larger = function (first: Pointer(u64), second: Pointer(u64), x: ghost u64, y: ghost u64,\n\
         \x20                     left: Access(first, x, part = _), right: Access(second, y, part = _),\n\
         \x20                     is_second: Decision(natural(x) < natural(y)))\n\
         \x20   -> (value: u64, left, right) {\n\
         \x20   at = match is_second { .Yes { second } .No { first } };\n\
         \x20   got = at.dereference;\n\
         \x20   (value = got)\n\
         };\n",
        &[],
    );
    assert!(
        out.dump
            .contains("Initialized(MachineInteger(Unsigned, Bits64), match is_second"),
        "{}",
        out.dump
    );
}

/// The example of `lang.md` 4.6: the address `larger` is no `match`, and
/// the fact `same` ties it to one. Under each case `same` says which cell
/// `larger` is, so 3.2 proves the access of that cell at `larger`, and the
/// token is cast there.
#[test]
fn an_address_an_equation_ties_to_a_match_is_answered_under_each_case() {
    let out = passes(
        "an_address_an_equation_ties_to_a_match_is_answered_under_each_case",
        "public use_it = function (first: Pointer(u64), second: Pointer(u64), x: ghost u64, y: ghost u64,\n\
         \x20                     left: Access(first, x), right: Access(second, y),\n\
         \x20                     is_second: Decision(natural(x) < natural(y)))\n\
         \x20   -> (value: u64, left, right) {\n\
         \x20   (larger) = pick(first, second, is_second);\n\
         \x20   (value = got) = peek(at = larger);\n\
         \x20   (value = got)\n\
         };\n",
        &[],
    );
    assert!(out.dump.contains("cast(Pointer(u64)"), "{}", out.dump);
}

/// The same example with the read the text writes.
#[test]
fn the_read_of_the_example_finds_the_access_under_each_case() {
    passes(
        "the_read_of_the_example_finds_the_access_under_each_case",
        "public use_it = function (a: Pointer(u64), b: Pointer(u64), x: ghost u64, y: ghost u64,\n\
         \x20                     left: Access(a, x), right: Access(b, y),\n\
         \x20                     is_second: Decision(natural(x) < natural(y)))\n\
         \x20   -> (value: u64, left, right) {\n\
         \x20   (larger) = pick(first = a, second = b, is_second);\n\
         \x20   value = larger.dereference;\n\
         \x20   (value)\n\
         };\n",
        &[],
    );
}

/// An address stuck on two locals: under `.Yes` of the first it is still a
/// `match` on the second, which is split in its turn.
#[test]
fn an_address_stuck_on_two_locals_is_split_on_each() {
    let out = passes(
        "an_address_stuck_on_two_locals_is_split_on_each",
        "public three = function (p: Pointer(u64), q: Pointer(u64), r: Pointer(u64), x: ghost u64, y: ghost u64, z: ghost u64,\n\
         \x20                    one: Access(p, x), two: Access(q, y), three: Access(r, z),\n\
         \x20                    outer: Decision(natural(x) < natural(y)), inner: Decision(natural(y) < natural(z)))\n\
         \x20   -> (value: u64, one, two, three) {\n\
         \x20   at = match outer { .Yes { match inner { .Yes { r } .No { q } } } .No { p } };\n\
         \x20   (value = got) = peek(at);\n\
         \x20   (value = got)\n\
         };\n",
        &[],
    );
    assert!(out.dump.contains("match inner"), "{}", out.dump);
}

/// The read asks `Full` under each case, and under `.Yes` the access found
/// is the one of `second`, which is `.Uninitialized`. The goal that fails there is
/// the read's own, LUS4005 (`lang.md` 3.1 and 8), and the error says what
/// the content is stuck on and the case where it is not full.
#[test]
fn a_read_whose_case_is_not_full_shows_that_case() {
    let out = fails(
        "a_read_whose_case_is_not_full_shows_that_case",
        "LUS4005",
        "public larger = function (first: Pointer(u64), second: Pointer(u64), x: ghost u64,\n\
         \x20                     left: Access(first, x), right: Access(second, .Uninitialized),\n\
         \x20                     is_second: Decision(natural(x) < 5))\n\
         \x20   -> (value: u64, left, right) {\n\
         \x20   at = match is_second { .Yes { second } .No { first } };\n\
         \x20   got = at.dereference;\n\
         \x20   (value = got)\n\
         };\n",
    );
    assert!(
        out.text
            .contains("where `is_second` is `.Yes`: the content there is `.Uninitialized`"),
        "{}",
        out.text
    );
}

/// The scrutinee is a call, `n < m`, which no branch defines. It is bound
/// with no name in front of the statement and the split is on the binding,
/// which each case defines, so the address reduces there. The binding reads
/// the one the program's `match` made for the call. At the end each
/// of `left` and `right` is asked at its own address, and the tokens that
/// came out are at a `match` on the call: they are split on it again, and
/// each is cast in its case along the hypothesis of the branch.
#[test]
fn a_scrutinee_that_is_a_call_is_split_on_its_binding() {
    let out = passes(
        "a_scrutinee_that_is_a_call_is_split_on_its_binding",
        "public larger = function (first: Pointer(u64), second: Pointer(u64), x: ghost u64, y: ghost u64,\n\
         \x20                     left: Access(first, x), right: Access(second, y), n: u64, m: u64)\n\
         \x20   -> (value: u64, left, right) {\n\
         \x20   at = match n < m { .Yes { second } .No { first } };\n\
         \x20   (value = got) = peek(at);\n\
         \x20   (value = got)\n\
         };\n",
        &[],
    );
    assert!(
        out.dump
            .contains("Decision(MachineIntegerLess(Unsigned, Bits64, n, m)) = _'2; match"),
        "{}",
        out.dump
    );
    assert!(
        out.dump.contains("cast(Decision(MachineIntegerLess("),
        "{}",
        out.dump
    );
}

/// The scrutinee is a name bound to a call, which unfolds to the call: it
/// is split on as the call is. The read asks `Full` of the content, which
/// is `.Initialized` in each case, so the cell is known to be full.
#[test]
fn a_scrutinee_that_is_a_name_bound_to_a_call_is_split_on_its_binding() {
    passes(
        "a_scrutinee_that_is_a_name_bound_to_a_call_is_split_on_its_binding",
        "public larger = function (first: Pointer(u64), second: Pointer(u64), x: ghost u64, y: ghost u64,\n\
         \x20                     left: Access(first, x), right: Access(second, y), n: u64, m: u64)\n\
         \x20   -> (value: u64, left, right) {\n\
         \x20   less = std.machine.less(a = n, b = m);\n\
         \x20   at = match less { .Yes { second } .No { first } };\n\
         \x20   got = at.dereference;\n\
         \x20   (value = got)\n\
         };\n",
        &[],
    );
}

/// The fact `same` ties `larger` to a `match` on a call. No case defines
/// the call, so the fact does not reduce there: the cases answer the
/// address it ties `larger` to, and the request asked again finds the
/// token by 3.2 along `same`. At the end the token `peek` gave back is at
/// `larger`, and is read at that same address to be split again.
#[test]
fn an_address_an_equation_ties_to_a_match_on_a_call_is_answered_under_each_case() {
    let out = passes(
        "an_address_an_equation_ties_to_a_match_on_a_call_is_answered_under_each_case",
        "choose = function (first: Pointer(u64), second: Pointer(u64), n: u64, m: u64)\n\
         \x20   -> (larger: Pointer(u64),\n\
         \x20       same: Equal(larger, match std.machine.less(a = n, b = m) { .Yes { second } .No { first } })) {\n\
         \x20   match n < m { .Yes { (larger = second, same = .Reflexivity) } .No { (larger = first, same = .Reflexivity) } }\n\
         };\n\
         public use_it = function (first: Pointer(u64), second: Pointer(u64), x: ghost u64, y: ghost u64,\n\
         \x20                     left: Access(first, x), right: Access(second, y), n: u64, m: u64)\n\
         \x20   -> (value: u64, left, right) {\n\
         \x20   (larger) = choose(first, second, n, m);\n\
         \x20   (value = got) = peek(at = larger);\n\
         \x20   (value = got)\n\
         };\n",
        &[],
    );
    assert!(
        out.dump.contains("cast(Pointer(MachineInteger("),
        "{}",
        out.dump
    );
    assert!(
        out.dump.contains("cast(Decision(MachineIntegerLess("),
        "{}",
        out.dump
    );
}

/// An address stuck on a local and, under `.Yes` of it, on a call: the
/// split on the call is bound with no name inside that branch.
#[test]
fn an_address_stuck_on_a_local_then_on_a_call_is_split_on_each() {
    let out = passes(
        "an_address_stuck_on_a_local_then_on_a_call_is_split_on_each",
        "public three = function (p: Pointer(u64), q: Pointer(u64), r: Pointer(u64), x: ghost u64, y: ghost u64, z: ghost u64,\n\
         \x20                    one: Access(p, x), two: Access(q, y), three: Access(r, z),\n\
         \x20                    outer: Decision(natural(x) < natural(y)), n: u64, m: u64)\n\
         \x20   -> (value: u64, one, two, three) {\n\
         \x20   at = match outer { .Yes { match n < m { .Yes { r } .No { q } } } .No { p } };\n\
         \x20   (value = got) = peek(at);\n\
         \x20   (value = got)\n\
         };\n",
        &[],
    );
    assert!(out.dump.contains("match outer"), "{}", out.dump);
}

/// The scrutinee is a call that holds a function. It is bound with no name
/// as any other call is: its terms stay past the undo of the statement, in
/// front of which the binding is written.
#[test]
fn a_scrutinee_that_holds_a_function_is_split_on_its_binding() {
    let out = passes(
        "a_scrutinee_that_holds_a_function_is_split_on_its_binding",
        "public external decide: function (test: function (v: u64) -> u64, v: u64) -> Decision(v == 0);\n\
         public larger = function (first: Pointer(u64), second: Pointer(u64), x: ghost u64, y: ghost u64,\n\
         \x20                     left: Access(first, x), right: Access(second, y), n: u64)\n\
         \x20   -> (value: u64, left, right) {\n\
         \x20   at = match decide(test = function (v: u64) -> u64 { v }, v = n) { .Yes { second } .No { first } };\n\
         \x20   (value = got) = peek(at);\n\
         \x20   (value = got)\n\
         };\n",
        &[],
    );
    assert!(out.dump.contains("match decide("), "{}", out.dump);
}

/// The same, with the `match` and the function written in the statement
/// that asks: the binding in front of it holds the function written again
/// from its value.
#[test]
fn a_scrutinee_that_holds_a_function_the_statement_writes_is_split_on() {
    passes(
        "a_scrutinee_that_holds_a_function_the_statement_writes_is_split_on",
        "public external decide: function (test: function (v: u64) -> u64, v: u64) -> Decision(v == 0);\n\
         public larger = function (first: Pointer(u64), second: Pointer(u64), x: ghost u64, y: ghost u64,\n\
         \x20                     left: Access(first, x), right: Access(second, y), n: u64)\n\
         \x20   -> (value: u64, left, right) {\n\
         \x20   (value = got) = peek(at = match decide(test = function (v: u64) -> u64 { v }, v = n) {\n\
         \x20       .Yes { second } .No { first }\n\
         \x20   });\n\
         \x20   (value = got)\n\
         };\n",
        &[],
    );
}

/// The call takes a proof that a hole of the program gives. The address
/// holds that hole, and the search decides it where it compares the
/// address (`lang.md` 3.1, "When"), so the scrutinee has no unknown left
/// and is bound.
#[test]
fn a_scrutinee_whose_call_takes_a_hole_is_split_on_its_binding() {
    passes(
        "a_scrutinee_whose_call_takes_a_hole_is_split_on_its_binding",
        "public external decide: function (v: u64, small: natural(v) < 10) -> Decision(v == 0);\n\
         public larger = function (first: Pointer(u64), second: Pointer(u64), x: ghost u64, y: ghost u64,\n\
         \x20                     left: Access(first, x), right: Access(second, y), n: u64,\n\
         \x20                     ok: natural(n) < 10)\n\
         \x20   -> (value: u64, left, right) {\n\
         \x20   (value = got) = peek(at = match decide(v = n) { .Yes { second } .No { first } });\n\
         \x20   (value = got)\n\
         };\n",
        &[],
    );
}

/// The callee is a definition: the `match` the search finds stuck is on
/// what the call computes to, while the types of the tokens name the call
/// as it is written. The cases read each as the binding.
#[test]
fn a_scrutinee_that_calls_a_definition_is_split_on_its_binding() {
    passes(
        "a_scrutinee_that_calls_a_definition_is_split_on_its_binding",
        "decide = function (v: u64) -> Decision(v == 0) { v == 0 };\n\
         public larger = function (first: Pointer(u64), second: Pointer(u64), x: ghost u64, y: ghost u64,\n\
         \x20                     left: Access(first, x), right: Access(second, y), n: u64)\n\
         \x20   -> (value: u64, left, right) {\n\
         \x20   at = match decide(v = n) { .Yes { second } .No { first } };\n\
         \x20   (value = got) = peek(at);\n\
         \x20   (value = got)\n\
         };\n",
        &[],
    );
}

/// The function the scrutinee holds binds the value of `v + 0` in its
/// body. Written again from its value in front of the statement, the body
/// would `match` on the call `machine_integer_sum(v, 0)`: the binding takes it apart
/// on a binding of that call, as the program writes one (`lang.md` 2.6).
#[test]
fn a_scrutinee_that_holds_a_function_whose_body_binds_a_value_is_split_on() {
    let out = passes(
        "a_scrutinee_that_holds_a_function_whose_body_binds_a_value_is_split_on",
        "public external decide: function (test: function (v: u64) -> u64, v: u64) -> Decision(v == 0);\n\
         public larger = function (first: Pointer(u64), second: Pointer(u64), x: ghost u64, y: ghost u64,\n\
         \x20                     left: Access(first, x), right: Access(second, y), n: u64)\n\
         \x20   -> (value: u64, left, right) {\n\
         \x20   at = match decide(test = function (v: u64) -> u64 { v + 0 }, v = n) { .Yes { second } .No { first } };\n\
         \x20   (value = got) = peek(at);\n\
         \x20   (value = got)\n\
         };\n",
        &[],
    );
    assert!(out.dump.contains("= machine_integer_sum("), "{}", out.dump);
}

/// The same with the function written in the statement that asks.
#[test]
fn a_scrutinee_that_holds_such_a_function_the_statement_writes_is_split_on() {
    passes(
        "a_scrutinee_that_holds_such_a_function_the_statement_writes_is_split_on",
        "public external decide: function (test: function (v: u64) -> u64, v: u64) -> Decision(v == 0);\n\
         public larger = function (first: Pointer(u64), second: Pointer(u64), x: ghost u64, y: ghost u64,\n\
         \x20                     left: Access(first, x), right: Access(second, y), n: u64)\n\
         \x20   -> (value: u64, left, right) {\n\
         \x20   (value = got) = peek(at = match decide(test = function (v: u64) -> u64 { v / 2 }, v = n) {\n\
         \x20       .Yes { second } .No { first }\n\
         \x20   });\n\
         \x20   (value = got)\n\
         };\n",
        &[],
    );
}

/// The call bound to a name in a statement before: the binding in front of
/// the request reads that name.
#[test]
fn a_scrutinee_bound_to_a_name_before_is_split_on_through_that_name() {
    passes(
        "a_scrutinee_bound_to_a_name_before_is_split_on_through_that_name",
        "public external decide: function (test: function (v: u64) -> u64, v: u64) -> Decision(v == 0);\n\
         public larger = function (first: Pointer(u64), second: Pointer(u64), x: ghost u64, y: ghost u64,\n\
         \x20                     left: Access(first, x), right: Access(second, y), n: u64)\n\
         \x20   -> (value: u64, left, right) {\n\
         \x20   d = decide(test = function (v: u64) -> u64 { v + 0 }, v = n);\n\
         \x20   at = match d { .Yes { second } .No { first } };\n\
         \x20   (value = got) = peek(at);\n\
         \x20   (value = got)\n\
         };\n",
        &[],
    );
}

/// Nine locals in a row: past the eighth the checker stops, as a limit of
/// the compiler (LUS9006).
#[test]
fn an_address_stuck_on_more_than_eight_locals_is_a_limit_of_the_compiler() {
    let mut params = String::new();
    let mut address = String::from("second");
    for number in (1..=9).rev() {
        params.push_str(&format!(" d{number}: Decision(natural(x) < natural(y)),"));
        address = format!("match d{number} {{ .Yes {{ {address} }} .No {{ first }} }}");
    }
    fails(
        "an_address_stuck_on_more_than_eight_locals_is_a_limit_of_the_compiler",
        "LUS9006",
        &format!(
            "public deep = function (first: Pointer(u64), second: Pointer(u64), x: ghost u64, y: ghost u64,\n\
             \x20                   left: Access(first, x), right: Access(second, y),{params})\n\
             \x20   -> (value: u64, left, right) {{\n\
             \x20   at = {address};\n\
             \x20   (value = got) = peek(at);\n\
             \x20   (value = got)\n\
             }};\n"
        ),
    );
}
