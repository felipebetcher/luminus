//! The search for a token (`lang.md` 2.3, 2.5, 2.7 and 4.6), from source: a
//! binder declared `tracked` that a call leaves out is found among the
//! tokens in scope, by its type.
//!
//! Every test runs over one small library, the module `std.tokens`: two
//! declared token types, functions that make one, take one and take one of
//! each, a tracked function with a body, a `tracked type` with one
//! constructor, one whose index leaves one constructor of two, and one whose
//! constructor only the library sees.
//!
//! A program that passes leaves the dump of its core beside this file, and a
//! program that is refused leaves the text of its error: the code, the
//! message, the place and what the row of the code shows.

use crate::elab_lib;
use std::path::PathBuf;

use lus_core::ids::GlobalId;
use lus_diag::text::render_text;
use lus_elab::{dump, passes, top};
use lus_testkit::{repo_root, snapshot};

/// The prelude, as the library writes it.
const PRELUDE: &str = "pub Nat = type { pub Zero, pub Succ(pred: Self) };\n\
     pub Unit = * type { pub Unit };\n\
     pub Bool = * type { pub False, pub True };\n\
     pub Eq = type (T: Type, left: T, right: T) { pub Refl: Self(left, left) };\n\
     pub sym = function (T: Type, a: T, b: T, eq: Eq(a, b)) -> Eq(b, a) {\n\
     \x20   match eq { .Refl { .Refl } }\n\
     };\n\
     pub trans = function (T: Type, a: T, b: T, c: T, ab: Eq(a, b), bc: Eq(b, c)) -> Eq(a, c) {\n\
     \x20   match bc { .Refl { ab } }\n\
     };\n\
     pub cong = function (A: Type, B: Type, f: 0 function (x: A) -> B, a: A, b: A, eq: Eq(a, b))\n\
     \x20   -> Eq(f(a), f(b)) {\n\
     \x20   match eq { .Refl { .Refl } }\n\
     };\n";

/// The machine: `u64` and one value of it.
const MACHINE: &str = crate::machine!("pub one: u64 = 1;\n");

/// The library of tokens.
///
/// `Deal(Give)` is a token over a type of tokens: `stash` takes a `Kept`
/// of any such type and `settle` takes a deal and what it asks.
///
/// `say` runs and gives back the token it takes, as an effect does. `open`
/// gives a second token for the first and `close` takes it back. `known`
/// gives a fact beside the token, `with` takes a tracked function, and
/// `freeze` gives a fact that the search reads, which `peek` asks.
///
/// `Token` and `Other` are declared types of class `tracked`. `make` and
/// `make_other` give one, `take` uses one up and `both` one of each, all
/// tracked. `spend` runs and takes a token, and `keep` runs and gives back
/// the one it takes beside a value. `pass` is a tracked function with a
/// body. `Stake(n)` is a token type with an argument, which `stake` gives
/// and `claim` takes.
///
/// `Pair` is a `tracked type` with one constructor. `Holds(full)` has two,
/// and its index leaves one of them when it is known. The constructor of
/// `Sealed` is not exported: only this module takes one apart or builds
/// one. `Frozen` is a fact that the search reads.
const TOKENS: &str = "pub extern Token: tracked Type;\n\
     pub extern Other: tracked Type;\n\
     pub extern Stake: function (n: Nat) -> tracked Type;\n\
     pub extern make: tracked function () -> (token: Token);\n\
     pub extern make_other: tracked function () -> (other: Other);\n\
     pub extern take: tracked function (token: Token);\n\
     pub extern both: tracked function (token: Token, other: Other);\n\
     pub extern spend: function (token: Token, x: u64) -> u64;\n\
     pub extern keep: function (x: u64, token: Token) -> (got: u64, token);\n\
     pub pass = tracked function (token: Token) -> (token) { (token) };\n\
     pub extern stake: tracked function (n: Nat) -> (stake: Stake(n));\n\
     pub extern claim: tracked function (n: Nat, stake: Stake(n));\n\
     pub extern claim_next: tracked function (n: Nat, stake: Stake(.Succ(n)));\n\
     pub Pair = tracked type { pub Pair(token: Token, other: Other) };\n\
     pub extern take_pair: tracked function (pair: Pair);\n\
     pub Holds = tracked type (full: Bool) {\n\
     \x20   pub Empty: Self(.False),\n\
     \x20   pub Full(token: Token): Self(.True)\n\
     };\n\
     pub extern take_holds: tracked function (full: 0 Bool, holds: Holds(full));\n\
     pub Sealed = tracked type { Sealed(token: Token) };\n\
     pub extern seal: tracked function (token: Token) -> (sealed: Sealed);\n\
     pub extern take_sealed: tracked function (sealed: Sealed);\n\
     pub extern say: function (token: Token, x: u64) -> (token);\n\
     pub extern open: tracked function (token: Token) -> (token, other: Other);\n\
     pub extern close: tracked function (token: Token, other: Other) -> (token);\n\
     pub extern decide: function (x: u64) -> Bool;\n\
     pub extern known: tracked function (token: Token, x: u64) -> (token, same: Eq(x, one));\n\
     pub extern with: tracked function (token: Token, step: tracked function (token: Token) -> (other: Other))\n\
     \x20   -> (other: Other);\n\
     pub extern swap: tracked function (token: Token) -> (other: Other);\n\
     pub extern hold: tracked function (T: tracked Type, held: T) -> (held: T);\n\
     pub extern Deal: function (Give: tracked Type) -> tracked Type;\n\
     pub extern stash: tracked function (Kept: tracked Type, kept: Kept) -> (deal: Deal(Kept));\n\
     pub extern settle: tracked function (Give: tracked Type, deal: Deal(Give), give: Give)\n\
     \x20   -> (other: Other);\n\
     pub extern unpair: tracked function (P: tracked Type, Q: tracked Type, deal: Deal((left: P, right: Q)))\n\
     \x20   -> (left: Deal(P), right: Deal(Q));\n\
     pub extern Seat: function (n: Nat) -> tracked Type;\n\
     pub extern sit_next: tracked function (n: Nat, seat: Seat(.Succ(n)));\n\
     pub extern Frozen: function (n: Nat) -> 0 Type;\n\
     pub extern freeze: tracked function (n: Nat, stake: Stake(n)) -> Frozen(n);\n\
     pub extern peek: function (n: Nat, frozen: Frozen(n), x: u64) -> u64;\n";

/// The names of the library a test writes bare.
const NAMES: &str = "(Token, Other, Stake, make, make_other, take, both, spend, keep, pass, stake, claim, \
     Pair, take_pair, Holds, take_holds, Sealed, seal, take_sealed, say, open, close, decide, known, \
     claim_next, Deal, stash, settle, unpair, Seat, sit_next, \
     with, swap, hold, Frozen, freeze, peek) = std.tokens;\n\
     (one) = std.machine;\n";

/// What one run left.
struct Out {
    /// The code of each error, the ones of the elaborator and then the ones
    /// of the passes over the core.
    codes: Vec<String>,
    /// The errors as a reader sees them, in the same order.
    text: String,
    /// The dump of the core of `main.lus`.
    dump: String,
    /// What the kernel refuses of `main.lus`, where the checker reports
    /// nothing.
    kernel: Vec<String>,
    /// The statements the elaborator elaborated, each time it did.
    statements: u64,
}

/// Elaborates one file over the library and runs the passes over its core.
fn run(text: &str) -> Out {
    let main = format!("{NAMES}{text}");
    let session = elab_lib::session(&[
        ("lib/prelude.lus", PRELUDE),
        ("lib/machine.lus", MACHINE),
        ("lib/tokens.lus", TOKENS),
        ("main.lus", &main),
    ]);
    let phase_one: Vec<String> = session
        .diagnostics()
        .iter()
        .map(|diag| render_text(diag, &session.sources))
        .collect();
    assert!(phase_one.is_empty(), "phase 1 reported {phase_one:?}");
    let mut run = top::elaborate(&session);
    let dump = match session.module_by_name("main") {
        Some(module) => dump::print_module(&mut run, module),
        None => String::new(),
    };
    let mut diagnostics = run.diagnostics().to_vec();
    diagnostics.extend(passes::run(&mut run));
    let kernel = match diagnostics.is_empty() {
        true => kernel(&session, &run),
        false => Vec::new(),
    };
    Out {
        kernel,
        statements: run.ctx().counts().statements,
        codes: diagnostics
            .iter()
            .map(|diag| diag.code.to_string())
            .collect(),
        text: diagnostics
            .iter()
            .map(|diag| render_text(diag, &session.sources))
            .collect::<Vec<String>>()
            .join("\n"),
        dump,
    }
}

/// The kernel over the definitions of `main.lus`: what it refuses.
fn kernel(session: &lus_elab::session::Session, run: &top::Elaboration) -> Vec<String> {
    let own: Vec<GlobalId> = run
        .declared()
        .iter()
        .filter(|declared| session.name_of(declared.module) == "main")
        .flat_map(|declared| (declared.globals.0..declared.globals.1).map(GlobalId::new))
        .collect();
    let ctx = run.ctx();
    let cx = ctx.cx();
    let is_some_value = |name| ctx.text_of(name) == lus_core::term::SOME_VALUE;
    // Each definition named `main` is the `main` of its program
    // (`lang.md` 4.2).
    let mains: Vec<GlobalId> = run
        .definitions()
        .iter()
        .filter(|defined| ctx.text_of(defined.name) == "main")
        .map(|defined| defined.global)
        .collect();
    match lus_kernel::check_program(
        cx.store(),
        cx.signature(),
        run.check_info(),
        &own,
        &is_some_value,
        &mains,
    ) {
        Ok(()) => Vec::new(),
        Err(refusals) => refusals
            .iter()
            .map(|refusal| format!("{:?}", refusal.why))
            .collect(),
    }
}

/// Where the snapshots of this file live.
fn snapshot_path(name: &str) -> PathBuf {
    repo_root()
        .join("compiler/crates/lus_elab/tests/snapshots/elab_tokens_search")
        .join(name)
}

/// A program that elaborates and that every pass accepts. Its core is the
/// snapshot `name.core`.
fn accepted(name: &str, text: &str) -> Out {
    let out = run(text);
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    snapshot(&snapshot_path(&format!("{name}.core")), &out.dump);
    out
}

/// A program with one error, of that code. What the error prints is the
/// snapshot `name.txt`.
fn refused(name: &str, code: &str, text: &str) -> Out {
    let out = run(text);
    assert_eq!(out.codes, vec![code.to_string()], "{}", out.text);
    snapshot(&snapshot_path(&format!("{name}.txt")), &out.text);
    out
}

// ---- what passes ----------------------------------------------------------------

/// A call used as a statement leaves the token it gives in scope with no
/// name (`lang.md` 2.7), and the next call finds it: `spend` writes `x` and
/// leaves `token` out.
#[test]
fn a_token_made_by_a_statement_is_found_by_the_next_call() {
    let out = accepted(
        "a_token_made_by_a_statement_is_found_by_the_next_call",
        "once = function (x: u64) -> u64 {\n\
         \x20   make();\n\
         \x20   spend(x)\n\
         };\n",
    );
    assert!(out.dump.contains("spend(make().token, x)"), "{}", out.dump);
}

/// Two tokens of two types are in scope, and each request takes the one of
/// its type, whatever order they came in.
#[test]
fn two_tokens_of_two_types_are_each_found() {
    accepted(
        "two_tokens_of_two_types_are_each_found",
        "pair = function (x: u64) -> u64 {\n\
         \x20   make_other();\n\
         \x20   make();\n\
         \x20   both();\n\
         \x20   x\n\
         };\n",
    );
}

/// A local that holds a record is its fields (`lang.md` 2.10): the token in
/// the value `keep` gives is found as a field of `kept`.
#[test]
fn a_token_is_found_among_the_fields_of_a_local_record() {
    let out = accepted(
        "a_token_is_found_among_the_fields_of_a_local_record",
        "held = function (x: u64, token: Token) -> u64 {\n\
         \x20   kept = keep(x);\n\
         \x20   take();\n\
         \x20   kept.got\n\
         };\n",
    );
    assert!(out.dump.contains("take(kept.token)"), "{}", out.dump);
}

/// A result of class `tracked` names no field, so the body has no value and
/// the result is found where it ends (`lang.md` 2.5): the token `make` left
/// is the one given back.
#[test]
fn a_result_is_found_at_the_exit_of_a_body_with_no_value() {
    accepted(
        "a_result_is_found_at_the_exit_of_a_body_with_no_value",
        "renew = function (token: Token) -> (token) {\n\
         \x20   take();\n\
         \x20   make();\n\
         };\n\
         as_it_was = tracked function (token: Token, other: Other) -> (other, token) { };\n",
    );
}

/// The fields a tuple value leaves out are found at that exit too: the body
/// writes `got`, and `token` is the one `keep` gave back.
#[test]
fn a_tuple_value_finds_the_token_it_leaves_out() {
    accepted(
        "a_tuple_value_finds_the_token_it_leaves_out",
        "through = function (x: u64, token: Token) -> (got: u64, token) {\n\
         \x20   (got = y) = keep(x);\n\
         \x20   (got = y)\n\
         };\n",
    );
}

/// A pattern that leaves a `tracked` field out puts it in scope with no
/// name (`lang.md` 2.6), and a tracked function with a body is called as any
/// other: `pass` finds the token and gives it back.
#[test]
fn a_token_a_pattern_leaves_out_is_found() {
    accepted(
        "a_token_a_pattern_leaves_out_is_found",
        "again = function (x: u64, token: Token) -> u64 {\n\
         \x20   (got) = keep(x);\n\
         \x20   pass();\n\
         \x20   spend(x = got)\n\
         };\n",
    );
}

/// A request that no candidate answers is built where its type leaves one
/// constructor (`lang.md` 4.6): `take_pair` asks a `Pair`, and the checker
/// applies `.Pair` to the two tokens in scope.
#[test]
fn a_tracked_value_is_built_from_its_fields_at_a_call() {
    let out = accepted(
        "a_tracked_value_is_built_from_its_fields_at_a_call",
        "join = tracked function (token: Token, other: Other) {\n\
         \x20   take_pair();\n\
         };\n",
    );
    assert!(
        out.dump.contains("take_pair(Pair(token, other))"),
        "{}",
        out.dump
    );
}

/// The same value is opened: its `tracked` fields are candidates, and each
/// request takes its one out of the pair.
#[test]
fn a_tracked_value_is_opened_at_a_call() {
    let out = accepted(
        "a_tracked_value_is_opened_at_a_call",
        "split = tracked function (pair: Pair) {\n\
         \x20   both();\n\
         };\n",
    );
    assert!(
        out.dump.contains("both(pair.token, pair.other)"),
        "{}",
        out.dump
    );
}

/// A type with two constructors is built where its index leaves one:
/// `Holds(.True)` is `.Full`, whose token is found.
#[test]
fn a_variant_is_built_where_its_index_leaves_one_constructor() {
    let out = accepted(
        "a_variant_is_built_where_its_index_leaves_one_constructor",
        "fill = tracked function (token: Token) {\n\
         \x20   take_holds(full = .True);\n\
         };\n\
         none = tracked function (n: Nat) {\n\
         \x20   take_holds(full = .False);\n\
         };\n",
    );
    assert!(
        out.dump.contains("take_holds(True, Full(token))"),
        "{}",
        out.dump
    );
}

/// A token whose index leaves one constructor is opened where a request
/// asks one of its fields (`lang.md` 4.6): `Holds(.True)` is a `.Full`, and
/// the checker takes it apart in front of the call, as a pattern binding
/// would.
#[test]
fn a_variant_is_opened_where_its_index_leaves_one_constructor() {
    let out = accepted(
        "a_variant_is_opened_where_its_index_leaves_one_constructor",
        "drain = tracked function (holds: Holds(.True)) {\n\
         \x20   take();\n\
         };\n\
         Kept = type { Kept(count: u64, holds: Holds(.True)) };\n\
         unpack = function (kept: Kept) -> u64 {\n\
         \x20   take();\n\
         \x20   kept.count\n\
         };\n",
    );
    assert!(out.dump.contains("match holds"), "{}", out.dump);
}

/// A constructor written for a found binder builds the token, and its own
/// `tracked` fields are requests (`lang.md` 4.6).
#[test]
fn a_constructor_written_for_a_token_finds_its_fields() {
    accepted(
        "a_constructor_written_for_a_token_finds_its_fields",
        "fill = tracked function (full: 0 Bool, token: Token) {\n\
         \x20   take_holds(full = .True, holds = .Full);\n\
         };\n",
    );
}

/// `name = e` tells the search which token is meant (`lang.md` 2.3): the
/// first call names `first`, and the second finds the one that is left.
#[test]
fn a_token_written_by_name_is_chosen_among_two() {
    let out = accepted(
        "a_token_written_by_name_is_chosen_among_two",
        "choose = tracked function (first: Token, second: Token) {\n\
         \x20   take(token = first);\n\
         \x20   take();\n\
         };\n",
    );
    assert!(out.dump.contains("take(second)"), "{}", out.dump);
}

/// A token is found by the arguments its request fixes (`lang.md` 4.6): two
/// stakes are in scope, and each `claim` takes the one of its name.
#[test]
fn a_token_is_found_by_the_argument_its_request_fixes() {
    accepted(
        "a_token_is_found_by_the_argument_its_request_fixes",
        "claims = tracked function (a: Stake(.Zero), b: Stake(.Succ(.Zero))) {\n\
         \x20   claim(n = .Succ(.Zero));\n\
         \x20   claim(n = .Zero);\n\
         };\n",
    );
}

/// An argument that the request leaves open is found from the one candidate
/// (`lang.md` 4.6): `claim` writes no `n`, and the stake in scope gives it.
#[test]
fn an_open_argument_is_found_from_the_token() {
    accepted(
        "an_open_argument_is_found_from_the_token",
        "any = tracked function (n: Nat, held: Stake(n)) {\n\
         \x20   claim();\n\
         };\n",
    );
}

/// An argument that the request leaves open under a constructor is found
/// by unification with the one candidate that nothing rules out, where the
/// statement ends (`lang.md` 2.3 and 4.6).
#[test]
fn an_argument_open_under_a_constructor_is_found_by_unification() {
    let out = accepted(
        "an_argument_open_under_a_constructor_is_found_by_unification",
        "next = tracked function (held: Stake(.Succ(.Zero))) {\n\
         \x20   claim_next();\n\
         };\n",
    );
    assert!(out.dump.contains("claim_next(0, held)"), "{}", out.dump);
}

/// A request fixes the constructor that stands over what it leaves open
/// (`lang.md` 4.6): a candidate of another constructor does not answer, so
/// the seat above zero is the one that `sit_next` takes.
#[test]
fn a_candidate_of_another_constructor_does_not_answer() {
    let out = accepted(
        "a_candidate_of_another_constructor_does_not_answer",
        "next = tracked function (none: Seat(.Zero), some: Seat(.Succ(.Zero))) -> (none) {\n\
         \x20   sit_next();\n\
         };\n",
    );
    assert!(out.dump.contains("sit_next(0, some)"), "{}", out.dump);
    assert_eq!(out.kernel, Vec::<String>::new());
}

/// A request fixes the type former that stands over what it leaves open
/// (`lang.md` 4.6): `unpair` asks a deal of a tuple of two, and of the three
/// deals in scope only one is of a tuple type.
#[test]
fn a_candidate_of_another_type_former_does_not_answer() {
    let out = accepted(
        "a_candidate_of_another_type_former_does_not_answer",
        "split = tracked function (\n\
         \x20   plain: Deal(Token),\n\
         \x20   staked: Deal(Stake(.Zero)),\n\
         \x20   pair: Deal((left: Token, right: Other)),\n\
         ) -> (plain, staked, left: Deal(Token), right: Deal(Other)) {\n\
         \x20   (left = first, right = second) = unpair();\n\
         \x20   (left = first, right = second)\n\
         };\n",
    );
    assert!(
        out.dump.contains("unpair(Token, Other, pair)"),
        "{}",
        out.dump
    );
    assert_eq!(out.kernel, Vec::<String>::new());
}

/// A token that is found fixes what the next request of the same call asks
/// (`lang.md` 4.6): `settle` writes nothing, the deal in scope gives `Give`,
/// and the `Token` is found after it.
#[test]
fn a_token_found_fixes_what_the_next_request_asks() {
    let out = accepted(
        "a_token_found_fixes_what_the_next_request_asks",
        "pay = tracked function (token: Token, deal: Deal(Token)) -> (other: Other) {\n\
         \x20   settle();\n\
         };\n",
    );
    assert!(
        out.dump.contains("settle(Token, deal, token)"),
        "{}",
        out.dump
    );
}

/// A request for a tuple type of tokens is answered field by field
/// (`lang.md` 4.6): the checker makes the tuple from the two tokens in
/// scope.
#[test]
fn a_tuple_of_tokens_is_built_field_by_field() {
    accepted(
        "a_tuple_of_tokens_is_built_field_by_field",
        "keep_both = tracked function (token: Token, other: Other)\n\
         \x20   -> (deal: Deal((token: Token, other: Other))) {\n\
         \x20   stash(Kept = (token: Token, other: Other));\n\
         };\n",
    );
}

/// Eight builds nested in one request are made (`lang.md` 4.6). Each
/// constructor is exported: one that is not is never built.
#[test]
fn eight_builds_nest_in_one_request() {
    accepted(
        "eight_builds_nest_in_one_request",
        "pub N1 = tracked type { pub N1(token: Token) };\n\
         pub N2 = tracked type { pub N2(inner: N1) };\n\
         pub N3 = tracked type { pub N3(inner: N2) };\n\
         pub N4 = tracked type { pub N4(inner: N3) };\n\
         pub N5 = tracked type { pub N5(inner: N4) };\n\
         pub N6 = tracked type { pub N6(inner: N5) };\n\
         pub N7 = tracked type { pub N7(inner: N6) };\n\
         pub N8 = tracked type { pub N8(inner: N7) };\n\
         extern take_deep: tracked function (deep: N8);\n\
         deep = tracked function (token: Token) {\n\
         \x20   take_deep();\n\
         };\n",
    );
}

/// A whole body in which no call writes a token (`lang.md` 4.2 and 4.6):
/// each effect takes the token the one before it gave back, and the result
/// is found at the end of the body and at the end of the branch that leaves
/// early. Each branch starts with the tokens the `match` found in scope.
#[test]
fn a_body_passes_its_tokens_from_call_to_call() {
    accepted(
        "a_body_passes_its_tokens_from_call_to_call",
        "main = function (x: u64, token: Token) -> (token) {\n\
         \x20   say(x);\n\
         \x20   open();\n\
         \x20   .True = decide(x) else {\n\
         \x20       .False {\n\
         \x20           say(x);\n\
         \x20           close();\n\
         \x20       }\n\
         \x20   };\n\
         \x20   say(x);\n\
         \x20   say(x);\n\
         \x20   close();\n\
         };\n",
    );
}

/// A lambda for a tracked function type binds none of its tokens: they are
/// in scope in its body with no name, and its result is found where the body
/// ends (`lang.md` 2.3 and 2.5). It captures no token of the scope around
/// it.
#[test]
fn a_tracked_lambda_finds_the_tokens_it_is_given() {
    accepted(
        "a_tracked_lambda_finds_the_tokens_it_is_given",
        "turn = tracked function (token: Token) -> (other: Other) {\n\
         \x20   with(step = function () { swap(); });\n\
         };\n",
    );
}

/// A lambda for a tracked function type that is the last argument of its
/// call is checked after the tokens of the call are found (`lang.md` 2.3).
/// The token `with` asks is in `holds`, which a move takes apart in front of
/// the statement, and the move elaborates the statement again: the body of
/// `step` is checked once, after it, so one more statement in the body is
/// one more statement elaborated.
#[test]
fn a_last_tracked_lambda_is_checked_after_the_tokens_of_its_call() {
    let program = |body: &str| {
        format!(
            "turn = tracked function (holds: Holds(.True)) -> (other: Other) {{\n\
             \x20   with(step = function () {{ {body} }});\n\
             }};\n"
        )
    };
    let one = run(&program("swap();"));
    let two = run(&program("pass(); swap();"));
    for out in [&one, &two] {
        assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
        assert!(out.dump.contains("match holds"), "{}", out.dump);
    }
    assert_eq!(two.statements, one.statements + 1);
}

/// A fact that a statement leaves is a hypothesis when it is a goal form
/// (`lang.md` 2.7): the `same` that `known` gives beside the token decides
/// the `fact` of the result.
#[test]
fn a_fact_a_statement_gives_is_a_hypothesis() {
    accepted(
        "a_fact_a_statement_gives_is_a_hypothesis",
        "learn = tracked function (x: u64, token: Token) -> (token, fact: Eq(x, one)) {\n\
         \x20   known(x);\n\
         };\n",
    );
}

/// A fact that the search reads is found among the facts in scope, named or
/// left by a statement, and finding one uses nothing (`lang.md` 4.6): both
/// calls of `peek` find the one `Frozen`.
#[test]
fn a_fact_that_the_search_reads_is_found() {
    accepted(
        "a_fact_that_the_search_reads_is_found",
        "pinned = function (x: u64, held: Stake(.Zero)) -> u64 {\n\
         \x20   freeze();\n\
         \x20   y = peek(x);\n\
         \x20   peek(x = y)\n\
         };\n",
    );
}

// ---- what is refused ------------------------------------------------------------

/// No token of the type is in scope: LUS4018.
#[test]
fn a_request_with_no_candidate_is_refused() {
    let out = refused(
        "a_request_with_no_candidate_is_refused",
        "LUS4018",
        "none = function (x: u64) -> u64 {\n\
         \x20   spend(x)\n\
         };\n",
    );
    assert!(
        out.text.contains("no `Token` is in scope for `token`"),
        "{}",
        out.text
    );
}

/// A token that a call took is gone: a second request for it is LUS4018,
/// and the error says where the token went.
#[test]
fn a_token_asked_after_a_call_took_it_is_refused() {
    let out = refused(
        "a_token_asked_after_a_call_took_it_is_refused",
        "LUS4018",
        "gone = tracked function (token: Token) {\n\
         \x20   take();\n\
         \x20   take();\n\
         };\n",
    );
    assert!(
        out.text.contains("`token` went to `take` at line 4"),
        "{}",
        out.text
    );
}

/// So is one written by name before: the error says it was that call.
#[test]
fn a_token_asked_after_it_was_written_by_name_is_refused() {
    let out = refused(
        "a_token_asked_after_it_was_written_by_name_is_refused",
        "LUS4018",
        "gone = function (x: u64, token: Token) -> u64 {\n\
         \x20   y = spend(x, token = token);\n\
         \x20   spend(x = y)\n\
         };\n",
    );
    assert!(
        out.text.contains("`token` went to `spend` at line 4"),
        "{}",
        out.text
    );
}

/// A value is built only when each of its fields is found: with no `Other`
/// in scope the `Pair` is not made, and the error names the field and the
/// value it belongs to.
#[test]
fn a_build_with_a_field_that_nothing_answers_is_refused() {
    let out = refused(
        "a_build_with_a_field_that_nothing_answers_is_refused",
        "LUS4018",
        "half = tracked function (token: Token) {\n\
         \x20   take_pair();\n\
         };\n",
    );
    assert!(
        out.text
            .contains("for `other` of the `Pair` built for `pair`"),
        "{}",
        out.text
    );
}

/// A candidate that unification refuses does not answer: `claim_next` asks
/// a stake above zero, and the one in scope is at zero.
#[test]
fn a_candidate_that_does_not_unify_is_no_answer() {
    refused(
        "a_candidate_that_does_not_unify_is_no_answer",
        "LUS4018",
        "next = tracked function (held: Stake(.Zero)) -> (held) {\n\
         \x20   claim_next();\n\
         };\n",
    );
}

/// Two candidates of the type former that the request fixes both answer
/// what it leaves open under it: the call names the one it means.
#[test]
fn two_candidates_of_the_former_asked_are_refused() {
    refused(
        "two_candidates_of_the_former_asked_are_refused",
        "LUS2002",
        "split = tracked function (\n\
         \x20   one: Deal((left: Token, right: Other)),\n\
         \x20   two: Deal((left: Other, right: Token)),\n\
         ) -> (one, two) {\n\
         \x20   unpair();\n\
         };\n",
    );
}

/// A lambda captures no token (`lang.md` 2.5): one of the scope around it
/// is no candidate in its body.
#[test]
fn a_lambda_finds_no_token_of_the_scope_around_it() {
    refused(
        "a_lambda_finds_no_token_of_the_scope_around_it",
        "LUS4018",
        "turn = tracked function (token: Token, other: Other) -> (other) {\n\
         \x20   with(step = function () { take(); take(); swap(); });\n\
         };\n",
    );
}

/// A request whose type is still an unknown where its statement ends is
/// "cannot infer" (`lang.md` 4.6): nothing says which token `hold` takes.
#[test]
fn a_request_of_no_known_type_is_refused() {
    refused(
        "a_request_of_no_known_type_is_refused",
        "LUS2002",
        "any = tracked function (token: Token) {\n\
         \x20   hold();\n\
         };\n",
    );
}

/// A token whose index leaves two constructors is not opened: the request
/// for what it may hold is LUS4018.
#[test]
fn a_variant_whose_index_leaves_two_constructors_is_not_opened() {
    refused(
        "a_variant_whose_index_leaves_two_constructors_is_not_opened",
        "LUS4018",
        "shut = tracked function (full: 0 Bool, holds: Holds(full)) -> (holds) {\n\
         \x20   take();\n\
         };\n",
    );
}

/// Two tokens answer one request: LUS4020, with both. The search never
/// guesses.
#[test]
fn a_request_with_two_candidates_is_refused() {
    let out = refused(
        "a_request_with_two_candidates_is_refused",
        "LUS4020",
        "either = tracked function (first: Token, second: Token) {\n\
         \x20   take();\n\
         \x20   take();\n\
         };\n",
    );
    assert!(out.text.contains("`first`, `second`"), "{}", out.text);
}

/// A token left at the `}` with nowhere to go is the usage error
/// (`lang.md` 2.7): the token has no name, and the error says which call
/// gave it.
#[test]
fn a_token_left_at_the_end_of_a_block_is_refused() {
    let out = refused(
        "a_token_left_at_the_end_of_a_block_is_refused",
        "LUS4001",
        "left = function (x: u64) -> u64 {\n\
         \x20   make();\n\
         \x20   x\n\
         };\n",
    );
    assert!(out.text.contains("has no name"), "{}", out.text);
}

/// So is one that a pattern leaves out: the error names the field and the
/// call it came from.
#[test]
fn a_token_a_pattern_leaves_out_and_nothing_takes_is_refused() {
    let out = refused(
        "a_token_a_pattern_leaves_out_and_nothing_takes_is_refused",
        "LUS4001",
        "left = function (x: u64, token: Token) -> u64 {\n\
         \x20   (got) = keep(x);\n\
         \x20   got\n\
         };\n",
    );
    assert!(
        out.text
            .contains("`keep(x).token` is a token that has no name"),
        "{}",
        out.text
    );
}

/// A token is used once: one that a call found and that the body then gives
/// back is used twice, and the error names both uses.
#[test]
fn a_token_found_and_then_written_is_used_twice() {
    refused(
        "a_token_found_and_then_written_is_used_twice",
        "LUS4001",
        "twice = tracked function (token: Token) -> (token) {\n\
         \x20   take();\n\
         \x20   (token)\n\
         };\n",
    );
}

/// A type whose index leaves two constructors is neither opened nor built
/// (`lang.md` 4.6): with no `Holds(full)` in scope the request is LUS4018.
#[test]
fn a_variant_whose_index_leaves_two_constructors_is_not_built() {
    refused(
        "a_variant_whose_index_leaves_two_constructors_is_not_built",
        "LUS4018",
        "ajar = tracked function (full: 0 Bool, token: Token) -> (token) {\n\
         \x20   take_holds(full = full);\n\
         \x20   (token)\n\
         };\n",
    );
}

/// The token of a `Sealed` comes out only where its constructor is visible:
/// outside `tokens.lus` the request is LUS4022.
#[test]
fn a_value_opened_outside_its_module_is_refused() {
    let out = refused(
        "a_value_opened_outside_its_module_is_refused",
        "LUS4022",
        "break = tracked function (sealed: Sealed) {\n\
         \x20   take();\n\
         };\n",
    );
    assert!(
        out.text.contains("which only `tokens.lus` opens"),
        "{}",
        out.text
    );
}

/// Nor is one built there: a value used once whose constructor is not
/// exported is never built, and the request is LUS4018 (`lang.md` 4.6).
#[test]
fn a_value_built_outside_its_module_is_refused() {
    refused(
        "a_value_built_outside_its_module_is_refused",
        "LUS4018",
        "forge = tracked function (token: Token) {\n\
         \x20   take_sealed();\n\
         };\n",
    );
}

/// The ninth build nested in one request is a limit of the compiler:
/// LUS9006.
#[test]
fn nine_builds_nested_in_one_request_are_refused() {
    refused(
        "nine_builds_nested_in_one_request_are_refused",
        "LUS9006",
        "pub N1 = tracked type { pub N1(token: Token) };\n\
         pub N2 = tracked type { pub N2(inner: N1) };\n\
         pub N3 = tracked type { pub N3(inner: N2) };\n\
         pub N4 = tracked type { pub N4(inner: N3) };\n\
         pub N5 = tracked type { pub N5(inner: N4) };\n\
         pub N6 = tracked type { pub N6(inner: N5) };\n\
         pub N7 = tracked type { pub N7(inner: N6) };\n\
         pub N8 = tracked type { pub N8(inner: N7) };\n\
         pub N9 = tracked type { pub N9(inner: N8) };\n\
         extern take_deep: tracked function (deep: N9);\n\
         deep = tracked function (token: Token) {\n\
         \x20   take_deep();\n\
         };\n",
    );
}
