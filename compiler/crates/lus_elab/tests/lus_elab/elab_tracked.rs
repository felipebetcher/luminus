//! The fourth class, `tracked`, and the rule that an action is not a term
//! (`lang.md` 1.1 to 1.3, 2.3 to 2.8 and 2.13), from source.
//!
//! Every test runs over one small library, the module `std.tokens`: a
//! declared `tracked Type` with a function that makes one and functions that
//! take one, a defined `tracked function`, a `tracked type`, and a `ghost type`
//! that a binder holds `tracked`.
//!
//! A program that passes leaves the dump of its core beside this file, and a
//! program that is refused leaves the text of its error: the code, the
//! message, the place and what the row of the code shows.

use crate::elab_lib;
use std::path::PathBuf;

use lus_diag::text::render_text;
use lus_elab::{dump, passes, top};
use lus_testkit::{repo_root, snapshot};

/// The prelude, as the library writes it.
const PRELUDE: &str = "public Natural = type { public Zero, public Successor(predecessor: Self) };\n\
     public Unit = free type { public Unit };\n\
     public Equal = type (T: Type = _, left: T, right: T) { public Reflexivity: Self(left, left) };\n";

/// The machine: `u64` and one value of it.
const MACHINE: &str = crate::machine!("public one: u64 = 1;\n");

/// The library of tokens.
///
/// `Token` is a declared type of class `tracked`. `make` gives one and
/// `take` uses one up, both tracked, so neither is anything at runtime.
/// `freeze` is tracked and gives a fact. `spend` runs and takes a token.
/// `pass` is a tracked function with a body. `Box` is a `tracked type`,
/// whose `seal` is of class `free`. `List` is a `ghost type`, which a binder holds
/// `tracked` to hold tokens in it. `Access` is a token over two erased
/// values, and `Two` is a type of two constructors and no field.
const TOKENS: &str = "public external Token: tracked Type;\n\
     public external Fact: ghost Type;\n\
     public Above = ghost type { Last(n: Natural), More(n: Natural, rest: Self) };\n\
     public Part = ghost type { Whole(n: Natural), Fraction(whole: Natural, rest: Above) };\n\
     public external Access: function (at: u64, part: Part) -> tracked Type;\n\
     public external make: tracked function () -> (token: Token);\n\
     public external take: tracked function (token: Token);\n\
     public external freeze: tracked function (token: Token) -> Fact;\n\
     public external spend: function (token: Token, x: u64) -> u64;\n\
     public pass = tracked function (token: Token) -> (token) { (token) };\n\
     public Box = tracked type { public Box(token: Token, seal: u64) };\n\
     public List = ghost type (T: Type) { public Nil, public Prepend(head: T, tail: Self(T)) };\n\
     public Two = type { public Left, public Right };\n";

/// The names of the library a test writes bare.
const NAMES: &str =
    "(Token, Fact, Part, Access, make, take, freeze, spend, pass, Box, List, Two) = std.tokens;\n";

/// What one run left.
struct Out {
    /// The code of each error, the ones of the elaborator and then the ones
    /// of the passes over the core.
    codes: Vec<String>,
    /// The errors as a reader sees them, in the same order.
    text: String,
    /// The dump of the core of `main.lus`.
    dump: String,
    /// The dump of the core of the library.
    library: String,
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
    let printed = |module: &str, run: &mut top::Elaboration| match session.module_by_name(module) {
        Some(module) => dump::print_module(run, module),
        None => String::new(),
    };
    let dump = printed("main", &mut run);
    let library = printed("std.tokens", &mut run);
    let mut diagnostics = run.diagnostics().to_vec();
    diagnostics.extend(passes::run(&mut run));
    Out {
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
        library,
    }
}

/// Where the snapshots of this file live.
fn snapshot_path(name: &str) -> PathBuf {
    repo_root()
        .join("compiler/crates/lus_elab/tests/snapshots/elab_tracked")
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

// ---- the library --------------------------------------------------------------

/// The library elaborates, and its roles are what a call writes (`lang.md`
/// 2.3): a binder declared `tracked` is found, one declared `free` is named in
/// a tracked function too, and one of class `ghost` is implicit.
#[test]
fn the_library_declares_its_tokens_and_what_takes_them() {
    let out = run("");
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    snapshot(&snapshot_path("library.core"), &out.library);
    assert!(out.library.contains("external Token : tracked Type"));
    assert!(out.library.contains("roles take(token found)"));
    assert!(out.library.contains("roles spend(token found, x named)"));
    assert!(
        out.library
            .contains("roles Box.Box(token found, seal named)")
    );
}

// ---- what passes ----------------------------------------------------------------

/// A token is made, passed by its name, and given back by a result that
/// names the parameter bare (`lang.md` 2.5): the field has the name and the
/// type of the parameter. A token may always be written by name.
#[test]
fn a_token_is_made_passed_by_name_and_given_back() {
    let out = accepted(
        "a_token_is_made_passed_by_name_and_given_back",
        "keep = function (x: u64, token: Token) -> (got: u64, token) {\n\
         \x20   (got = x, token = token)\n\
         };\n\
         whole = function (x: u64) -> u64 {\n\
         \x20   (token = made) = make();\n\
         \x20   (got = y, token = kept) = keep(x, token = made);\n\
         \x20   take(token = kept);\n\
         \x20   y\n\
         };\n",
    );
    assert!(
        out.dump
            .contains("keep : function (x: u64, token: Token) -> (got: u64, token'1: Token)"),
        "{}",
        out.dump
    );
}

/// A pattern takes the token out of a `tracked type`, and a constructor puts
/// one in: the named field first, the token after it by its name
/// (`lang.md` 2.3 and 2.6).
#[test]
fn a_token_is_taken_out_of_a_tracked_type_by_a_pattern() {
    accepted(
        "a_token_is_taken_out_of_a_tracked_type_by_a_pattern",
        "unbox = tracked function (box: Box) -> (token: Token) {\n\
         \x20   .Box(token = inside) = box;\n\
         \x20   (token = inside)\n\
         };\n\
         rebox = tracked function (token: Token, seal: u64) -> (box: Box) {\n\
         \x20   (box = .Box(seal, token = token))\n\
         };\n",
    );
}

/// A `ghost type` that a binder holds `tracked` is taken apart with its fields
/// held as their own classes say (the table of `lang.md` 2.4): the head of a
/// list of tokens is a token, and the tail holds the rest.
#[test]
fn a_zero_type_held_tracked_is_taken_apart() {
    accepted(
        "a_zero_type_held_tracked_is_taken_apart",
        "drain = tracked function (tokens: tracked List(Token)) {\n\
         \x20   match tokens {\n\
         \x20       .Nil { }\n\
         \x20       .Prepend(head, tail) { take(token = head); self(tokens = tail); }\n\
         \x20   }\n\
         };\n",
    );
}

/// The head of a list held `tracked` is a token, so one that nothing uses is
/// the usage error (`lang.md` 1.1 and 2.4).
#[test]
fn a_field_of_a_zero_type_held_tracked_is_used_once() {
    refused(
        "a_field_of_a_zero_type_held_tracked_is_used_once",
        "LUS4001",
        "leak = tracked function (tokens: tracked List(Token)) {\n\
         \x20   match tokens {\n\
         \x20       .Nil { }\n\
         \x20       .Prepend(head, tail) { self(tokens = tail); }\n\
         \x20   }\n\
         };\n",
    );
}

/// A proposition about a list of tokens writes `ghost` on the fields that
/// mention the list, so no field of it may be used once: it is a fact in the
/// result of a tracked function, and is given twice (`lang.md` 1.2 and 2.4).
#[test]
fn a_proposition_over_tokens_with_its_fields_erased_is_a_fact() {
    accepted(
        "a_proposition_over_tokens_with_its_fields_erased_is_a_fact",
        "All = ghost type (tokens: List(Token)) {\n\
         \x20   Done: Self(.Nil),\n\
         \x20   More(head: ghost Token = _, rest: ghost List(Token) = _, more: Self(rest)): Self(.Prepend(head, rest)),\n\
         };\n\
         keep = tracked function (tokens: tracked List(Token), all: All(tokens))\n\
         \x20   -> (rest: tracked List(Token), one: All(rest), two: All(rest)) {\n\
         \x20   (rest = tokens, one = all, two = all)\n\
         };\n",
    );
}

/// Without the `ghost`, a value held `tracked` reads the proposition by its
/// fields, as it reads a list of tokens: in the result of a tracked function
/// it is counted, and the fact given there is the usage error (`lang.md`
/// 2.4).
#[test]
fn a_proposition_over_tokens_with_a_field_not_erased_is_counted() {
    let out = run("All = ghost type (tokens: List(Token)) {\n\
         \x20   Done: Self(.Nil),\n\
         \x20   More(head: ghost Token = _, rest: List(Token) = _, more: Self(rest)): Self(.Prepend(head, rest)),\n\
         };\n\
         keep = tracked function (tokens: tracked List(Token), all: All(tokens))\n\
         \x20   -> (rest: tracked List(Token), one: All(rest)) {\n\
         \x20   (rest = tokens, one = all)\n\
         };\n");
    assert_eq!(out.codes, vec!["LUS4001".to_string()], "{}", out.text);
}

/// A field of class `free` of a value held `tracked` is held at `ghost`: nothing of
/// the value is in the program (the table of `lang.md` 2.4). So a use of it
/// where the program runs is the usage error.
#[test]
fn a_copyable_field_of_a_tracked_type_is_only_mentioned() {
    refused(
        "a_copyable_field_of_a_tracked_type_is_only_mentioned",
        "LUS4001",
        "peek = function (box: Box) -> u64 {\n\
         \x20   .Box(seal, token = inside) = box;\n\
         \x20   take(token = inside);\n\
         \x20   seal\n\
         };\n",
    );
}

/// A binder written `tracked` on a type of a class not known only mentions
/// a copyable value at an instance where the type is of class `free`, and holds
/// a fact where it is of class `ghost` (`lang.md` 1.2): `y` is still in hand
/// after the call, and nothing is counted of `n`.
#[test]
fn a_tracked_binder_at_a_copyable_instance_only_mentions_the_value() {
    accepted(
        "a_tracked_binder_at_a_copyable_instance_only_mentions_the_value",
        "external hold: function (T: Type, x: tracked T) -> u64;\n\
         external consume: function (a: linear u64, b: u64) -> u64;\n\
         copyable = function (y: linear u64) -> u64 {\n\
         \x20   r = hold(x = y);\n\
         \x20   consume(a = y, b = r)\n\
         };\n\
         erased = function (n: Natural) -> u64 { hold(x = n) };\n",
    );
}

/// A field of a result written `tracked` is read at each instance as a
/// binder is (`lang.md` 1.2): where its type is of class `free`, it holds the
/// value at `ghost`. So the call leaves no token, and `y` is still in hand
/// after it.
#[test]
fn a_tracked_result_field_at_a_copyable_instance_leaves_no_token() {
    accepted(
        "a_tracked_result_field_at_a_copyable_instance_leaves_no_token",
        "keep = tracked function (T: Type, x: tracked T) -> (x: tracked T) { };\n\
         copyable = function (y: linear u64) -> u64 {\n\
         \x20   keep(T = u64, x = y);\n\
         \x20   y\n\
         };\n",
    );
}

/// `linear` on a type of a class not known is checked at each instance: there
/// the type is in the program (`lang.md` 1.2), and a token or an erased
/// value is LUS2019 at the call.
#[test]
fn a_binder_written_one_at_an_instance_not_in_the_program_is_refused() {
    let out = refused(
        "a_binder_written_one_at_an_instance_not_in_the_program_is_refused",
        "LUS2019",
        "external once: function (T: Type, x: linear T) -> u64;\n\
         token = function (t: Token) -> u64 { once(x = t) };\n",
    );
    assert!(
        out.text.contains("`x` is written `linear`") && out.text.contains("of class `tracked`"),
        "{}",
        out.text
    );
    let out = run("external once: function (T: Type, x: linear T) -> u64;\n\
         erased = function (n: Natural) -> u64 { once(x = n) };\n\
         copyable = function (y: u64) -> u64 { once(x = y) };\n");
    assert_eq!(out.codes, vec!["LUS2019".to_string()], "{}", out.text);
    assert!(out.text.contains("of class `ghost`"), "{}", out.text);
}

/// A tracked function admits any `match` (rule 5 of `lang.md` 1.3): `Two`
/// has two constructors and nothing in the program, and a tracked function
/// takes it apart.
#[test]
fn a_tracked_function_admits_a_match_on_what_is_not_in_the_program() {
    accepted(
        "a_tracked_function_admits_a_match_on_what_is_not_in_the_program",
        "choose = tracked function (which: Two, token: Token) -> (token) {\n\
         \x20   match which { .Left { (token) } .Right { (token) } }\n\
         };\n",
    );
}

/// The same `match` in a function that runs is LUS4003: a value that is not
/// in the program has no tag to jump on.
#[test]
fn a_function_that_runs_cannot_have_that_match() {
    refused(
        "a_function_that_runs_cannot_have_that_match",
        "LUS4003",
        "choose = function (which: Two, token: Token) -> (token) {\n\
         \x20   match which { .Left { (token) } .Right { (token) } }\n\
         };\n",
    );
}

/// A lambda for a tracked function type lists the binders a call would
/// write, none here, and binds the token it is given by name (`lang.md`
/// 2.3). Its type is of class `ghost`, so the binder that takes it is implicit,
/// and a call through it is nothing at runtime.
#[test]
fn a_lambda_stands_for_a_tracked_function_type() {
    accepted(
        "a_lambda_stands_for_a_tracked_function_type",
        "apply = function (f: tracked function (token: Token) -> (token), token: Token) -> (token) {\n\
         \x20   (token = f(token = token).token)\n\
         };\n\
         uses = function (token: Token) -> (token) {\n\
         \x20   (token = back) = apply(f = function (token = inside) { (token = inside) }, token = token);\n\
         \x20   (token = back)\n\
         };\n",
    );
}

/// A lambda for a tracked function type counts its tokens, and what it
/// mentions from outside is erased there: one that gives back the token of
/// the function around it leaves its own unused.
#[test]
fn a_tracked_lambda_counts_the_token_it_is_given() {
    refused(
        "a_tracked_lambda_counts_the_token_it_is_given",
        "LUS4001",
        "apply = function (f: tracked function (token: Token) -> (token), token: Token) -> (token) {\n\
         \x20   (token = f(token = token).token)\n\
         };\n\
         uses = function (token: Token) -> (token) {\n\
         \x20   (token = back) = apply(f = function () { (token) }, token = token);\n\
         \x20   (token = back)\n\
         };\n",
    );
}

/// A tuple pattern of one bare entry binds the field of that name and leaves
/// the others out (`lang.md` 2.13): in a binding, on a tuple of class `ghost`
/// too, and on a module. `as` names the whole value of a plain binding.
#[test]
fn a_pattern_of_one_bare_entry_binds_the_field_of_that_name() {
    accepted(
        "a_pattern_of_one_bare_entry_binds_the_field_of_that_name",
        "Is = type (x: u64) { Is };\n\
         pair = function (x: u64) -> (got: u64, same: got == x) { (got = x, same = .Reflexivity) };\n\
         first = function (x: u64) -> u64 { (got) = pair(x); got };\n\
         facts = function (x: u64 = _) -> ghost (a: Is(x), b: Is(x)) { (.Is, .Is) };\n\
         second = function (x: u64 = _) -> Is(x) { (b) = facts(x = x); b };\n\
         named = function (x: u64) -> u64 { (got, same = held) as both = pair(x); got };\n\
         local = function (token: Token) -> (token) { (take) = std.tokens; (token) };\n",
    );
}

/// The one bare name of a pattern that names no field is LUS2011, with the
/// closest field.
#[test]
fn a_pattern_of_one_bare_entry_that_names_no_field_is_refused() {
    refused(
        "a_pattern_of_one_bare_entry_that_names_no_field_is_refused",
        "LUS2011",
        "pair = function (x: u64) -> (got: u64, same: got == x) { (got = x, same = .Reflexivity) };\n\
         first = function (x: u64) -> u64 { (gto) = pair(x); x };\n",
    );
}

/// `(name)` is the tuple whose field `name` is the variable `name`, where a
/// tuple with a field of that name is expected (`lang.md` 2.13).
#[test]
fn one_bare_name_in_parentheses_is_the_field_of_that_name() {
    accepted(
        "one_bare_name_in_parentheses_is_the_field_of_that_name",
        "body = function (x: u64) -> (got: u64) { got = x; (got) };\n",
    );
}

/// Anywhere else `(name)` would be a grouping, and a block groups.
#[test]
fn one_bare_name_in_parentheses_groups_nothing() {
    refused(
        "one_bare_name_in_parentheses_groups_nothing",
        "LUS0001",
        "group = function (x: u64) -> u64 { (x) };\n",
    );
}

/// `(name = name)` in a tuple value of one entry is written `(name)`.
#[test]
fn a_tuple_of_one_entry_writes_the_variable_of_its_name_bare() {
    refused(
        "a_tuple_of_one_entry_writes_the_variable_of_its_name_bare",
        "LUS2020",
        "body = function (x: u64) -> (got: u64) { got = x; (got = got) };\n",
    );
}

/// A call of an action is no term, so it is bound in front of its statement,
/// left to right (`lang.md` 2.7): as an argument, as the head of a path and
/// as the scrutinee of a `match`. The binding has the text of the call for
/// its name, which no program writes.
#[test]
fn a_call_of_an_action_inside_an_expression_is_bound_in_front() {
    let out = accepted(
        "a_call_of_an_action_inside_an_expression_is_bound_in_front",
        "argument = function (x: u64) -> u64 { spend(x, token = make().token) };\n\
         scrutinee = function (x: u64) -> u64 {\n\
         \x20   match make() { (token = held) { spend(x, token = held) } }\n\
         };\n",
    );
    assert!(
        out.dump.contains("{ make(): (token: Token) = make();"),
        "{}",
        out.dump
    );
}

/// In a cycle of forward declarations, a definition that calls a member
/// whose own body, later, makes it an action binds that call in front of its
/// statement as any call of an action (rule 6 of `lang.md` 1.3).
#[test]
fn a_call_of_an_action_known_only_by_a_later_body_is_bound_in_front() {
    let out = accepted(
        "a_call_of_an_action_known_only_by_a_later_body_is_bound_in_front",
        "id = function (a: u64) -> u64 { a };\n\
         later: function (x: u64) -> u64;\n\
         early = function (x: u64) -> u64 { id(a = later(x)) };\n\
         later = function (x: u64) -> u64 { spend(x, token = make().token) };\n",
    );
    assert!(
        out.dump.contains("{ later(x): u64 = later(x);"),
        "{}",
        out.dump
    );
}

/// A value of class `linear` makes an action as a token does (rule 6 of `lang.md`
/// 1.3): a call that takes or gives one is bound in front of its statement
/// as an argument, as the head of a path and as the scrutinee of a `match`.
/// A call in tail position stands where it is, after what is bound in front
/// of it (`lang.md` 2.14).
#[test]
fn a_call_that_gives_a_value_of_class_one_is_bound_in_front() {
    let out = accepted(
        "a_call_that_gives_a_value_of_class_one_is_bound_in_front",
        "external Handle: linear Type;\n\
         external open: function (x: u64) -> Handle;\n\
         external close: function (h: Handle) -> u64;\n\
         external both: function (x: u64) -> (h: Handle, n: u64);\n\
         argument = function (x: u64) -> u64 { close(h = open(x)) };\n\
         head = function (x: u64) -> u64 { close(h = both(x).h) };\n\
         scrutinee = function (x: u64) -> u64 {\n\
         \x20   match both(x) { (h = held, n = count) { close(h = held) } }\n\
         };\n",
    );
    for bound in [
        "{ open(x): Handle = open(x);",
        "{ both(x): (h: Handle, n: u64) = both(x);",
        "{ open(x): Handle = open(x); close(open(x)); }",
        "close(both(x).h); }",
    ] {
        assert!(out.dump.contains(bound), "{bound}\n{}", out.dump);
    }
}

/// A call through a function value that is not known is no term, and
/// neither is a call that is given one where a code address is held (rule 6
/// of `lang.md` 1.3). Each is bound in front of its statement, left to
/// right, as an argument and as the scrutinee of a `match` (`lang.md` 2.7).
#[test]
fn a_call_through_a_function_value_inside_an_expression_is_bound_in_front() {
    let out = accepted(
        "a_call_through_a_function_value_inside_an_expression_is_bound_in_front",
        "keep = function (a: u64, b: u64) -> u64 { a };\n\
         apply = function (f: function (y: u64) -> u64, v: u64) -> u64 { f(y = v) };\n\
         argument = function (f: function (y: u64) -> u64, v: u64) -> u64 {\n\
         \x20   keep(a = f(y = v), b = f(y = one))\n\
         };\n\
         given = function (f: function (y: u64) -> u64, v: u64) -> u64 {\n\
         \x20   keep(a = apply(f, v), b = v)\n\
         };\n\
         Side = free type { Up, Down };\n\
         scrutinee = function (pick: function (y: u64) -> Side, v: u64) -> u64 {\n\
         \x20   match pick(y = v) { .Up { v } .Down { one } }\n\
         };\n",
    );
    for bound in [
        "{ f(y = v): u64 = f(v); { f(y = one): u64 = f(one);",
        "{ apply(f, v): u64 = apply(f, v);",
        "{ pick(y = v): Side = pick(v);",
    ] {
        assert!(out.dump.contains(bound), "{bound}\n{}", out.dump);
    }
}

/// A `type` is an erased callee whatever the class of its parameters
/// (`lang.md` 2.3): a value parameter of a type used once is held at `ghost` in
/// the type of the former, so the former is no action and stands in a type.
#[test]
fn a_type_former_with_a_parameter_used_once_is_an_erased_callee() {
    let out = accepted(
        "a_type_former_with_a_parameter_used_once_is_an_erased_callee",
        "external Handle: linear Type;\n\
         Kept = ghost type (h: Handle, n: u64) { Kept(same: n == n) };\n\
         keep = function (h: ghost Handle = _, n: u64 = _, kept: Kept(h, n)) -> Kept(h, n) { kept };\n",
    );
    assert!(
        out.dump
            .contains("Kept : function (h: ghost Handle, n: u64) -> Type"),
        "{}",
        out.dump
    );
}

/// A block with no statement only groups (`lang.md` 2.12): a call that is no
/// term in it is bound in front of the statement the block stands in.
#[test]
fn a_call_in_a_block_with_no_statement_is_bound_in_front_of_the_statement() {
    let out = accepted(
        "a_call_in_a_block_with_no_statement_is_bound_in_front_of_the_statement",
        "keep = function (a: u64, b: u64) -> u64 { a };\n\
         grouped = function (f: function (y: u64) -> u64, v: u64) -> u64 {\n\
         \x20   kept = keep(a = v, b = { f(y = v) });\n\
         \x20   kept\n\
         };\n",
    );
    assert!(
        out.dump
            .contains("{ f(y = v): u64 = f(v); { kept: u64 = keep(v, f(y = v));"),
        "{}",
        out.dump
    );
}

/// A call through a function value that is not known, as an argument for a
/// binder held at `ghost`: no binding in front of the statement makes it run
/// (rule 6 of `lang.md` 1.3).
#[test]
fn a_call_through_a_function_value_in_an_erased_argument_is_refused() {
    let out = refused(
        "a_call_through_a_function_value_in_an_erased_argument_is_refused",
        "LUS4021",
        "show = function (x: ghost u64, y: u64) -> u64 { y };\n\
         given = function (f: function (y: u64) -> u64, y: u64) -> u64 {\n\
         \x20   show(y, x = f(y))\n\
         };\n",
    );
    assert!(
        out.text
            .contains("stands in an argument for a binder held at `ghost`"),
        "{}",
        out.text
    );
}

/// A binding with no mark whose value is a call that is no term is a call in
/// code, whatever the class of what it gives (`lang.md` 2.7): `freeze` is
/// tracked and gives a fact, and the binding uses the token.
#[test]
fn a_binding_of_a_tracked_call_that_gives_a_fact_is_a_call_in_code() {
    accepted(
        "a_binding_of_a_tracked_call_that_gives_a_fact_is_a_call_in_code",
        "frozen = function (token: Token, x: u64) -> u64 {\n\
         \x20   pinned = freeze(token = token);\n\
         \x20   x\n\
         };\n",
    );
}

/// `_` in the place of an argument of a parameter's type is a binder with no
/// name, which a call finds by unification, and in a result type it is a
/// field with no name (`lang.md` 2.3).
#[test]
fn an_underscore_in_a_signature_is_a_binder_or_a_field_with_no_name() {
    let out = accepted(
        "an_underscore_in_a_signature_is_a_binder_or_a_field_with_no_name",
        "read = function (at: u64, access: Access(at, _)) -> (got: u64, access) {\n\
         \x20   (got = at, access = access)\n\
         };\n\
         twice = function (at: u64, part: Part, access: Access(at, part))\n\
         \x20   -> (got: u64, access: Access(at, part)) {\n\
         \x20   (got = first, access = back) = read(at, access = access);\n\
         \x20   (got = first, access = back)\n\
         };\n\
         some = function (at: u64, part: Part, access: Access(at, part)) -> (piece: Access(at, _)) {\n\
         \x20   (piece = access)\n\
         };\n",
    );
    assert!(
        out.dump
            .contains("roles read(at named, _ implicit, access found)"),
        "{}",
        out.dump
    );
}

/// A state of a loop is held `tracked` as any binder is (`lang.md` 1.2), and
/// its first value holds its tokens the same way.
#[test]
fn a_state_of_a_loop_is_held_tracked() {
    accepted(
        "a_state_of_a_loop_is_held_tracked",
        "held = function (n: u64, token: Token) -> (token) {\n\
         \x20   loop (left: u64 = n, tokens: tracked List(Token) = .Prepend(token, .Nil)) unbounded {\n\
         \x20       self(left, tokens = tokens)\n\
         \x20   }\n\
         };\n",
    );
}

// ---- the count ------------------------------------------------------------------

/// A token is used exactly once (`lang.md` 1.1): twice is LUS4001.
#[test]
fn a_token_used_twice_is_refused() {
    refused(
        "a_token_used_twice_is_refused",
        "LUS4001",
        "twice = function (token: Token) -> (token) {\n\
         \x20   take(token = token);\n\
         \x20   (token)\n\
         };\n",
    );
}

/// And not at all is LUS4001 too.
#[test]
fn a_token_dropped_is_refused() {
    refused(
        "a_token_dropped_is_refused",
        "LUS4001",
        "dropped = function (token: Token, x: u64) -> u64 { x };\n",
    );
}

// ---- marks and sorts --------------------------------------------------------------

/// `tracked` on a type of class `free` is LUS2018, and the message says to
/// write `ghost` (the table of `lang.md` 1.2).
#[test]
fn tracked_on_a_copyable_type_says_to_write_zero() {
    let out = refused(
        "tracked_on_a_copyable_type_says_to_write_zero",
        "LUS2018",
        "external held: function (x: tracked u64) -> u64;\n",
    );
    assert!(out.text.contains("write `ghost u64`"), "{}", out.text);
}

/// `tracked` on a type of class `tracked` changes nothing: LUS2018.
#[test]
fn tracked_on_a_token_type_says_nothing() {
    refused(
        "tracked_on_a_token_type_says_nothing",
        "LUS2018",
        "external held: function (x: tracked Token) -> u64;\n",
    );
}

/// `free` on a token type is LUS2018: a type is `free` by itself or cannot be.
#[test]
fn many_on_a_token_type_is_refused() {
    refused(
        "many_on_a_token_type_is_refused",
        "LUS2018",
        "external held: function (x: free Token) -> u64;\n",
    );
}

/// `linear` on a token type is LUS2018: the type is not in the program.
#[test]
fn one_on_a_token_type_is_refused() {
    refused(
        "one_on_a_token_type_is_refused",
        "LUS2018",
        "external held: function (x: linear Token) -> u64;\n",
    );
}

/// `tracked` on a state of a loop follows the same table.
#[test]
fn tracked_on_a_copyable_state_is_refused() {
    refused(
        "tracked_on_a_copyable_state_is_refused",
        "LUS2018",
        "spin = function (n: u64) -> u64 {\n\
         \x20   loop (left: tracked u64 = n) unbounded { self(left = left) }\n\
         };\n",
    );
}

/// An argument for a binder of a marked sort has a class the sort holds
/// (rule 2 of `lang.md` 1.3): `u64` is in the program, so it is no `P:
/// tracked Type`, and a token type is.
#[test]
fn an_argument_of_the_wrong_sort_is_refused() {
    refused(
        "an_argument_of_the_wrong_sort_is_refused",
        "LUS2019",
        "Holder = type (P: tracked Type) { Holder(inside: ghost P) };\n\
         external fits: Holder(Token);\n\
         external wrong: Holder(u64);\n",
    );
}

/// A default goes only on a binder a call may leave out by itself: a token
/// is found or written, never defaulted (`lang.md` 2.3).
#[test]
fn a_default_on_a_token_is_refused() {
    refused(
        "a_default_on_a_token_is_refused",
        "LUS2022",
        "external both: function (first: Token, second: Token = first) -> u64;\n",
    );
}

/// A top-level value of a class that is used once would be a resource from
/// nothing at each mention (`lang.md` 2.2).
#[test]
fn a_top_level_token_is_refused() {
    refused(
        "a_top_level_token_is_refused",
        "LUS2031",
        "external spare: Token;\n",
    );
}

// ---- who is written at a call ------------------------------------------------------

/// A token a call leaves out is asked of the tokens in scope (`lang.md` 2.3
/// and 4.6): `pass` writes nothing, and takes the parameter.
#[test]
fn a_token_left_out_is_found() {
    let out = accepted(
        "a_token_left_out_is_found",
        "found = function (token: Token) -> (token) {\n\
         \x20   (token = back) = pass();\n\
         \x20   (token = back)\n\
         };\n",
    );
    assert!(out.dump.contains("pass(token)"), "{}", out.dump);
}

/// A bare name never fills a token (`lang.md` 2.3).
#[test]
fn a_bare_name_never_fills_a_token() {
    refused(
        "a_bare_name_never_fills_a_token",
        "LUS2020",
        "bare = function (token: Token, x: u64) -> u64 { spend(x, token) };\n",
    );
}

/// The named entries come first, and a token after them.
#[test]
fn a_token_is_written_after_the_named_entries() {
    refused(
        "a_token_is_written_after_the_named_entries",
        "LUS2020",
        "order = function (token: Token, x: u64) -> u64 { spend(token = token, x) };\n",
    );
}

// ---- a result names what comes back ---------------------------------------------------

/// A bare entry of a result that names no parameter is LUS2036.
#[test]
fn a_bare_result_entry_that_names_no_parameter_is_refused() {
    refused(
        "a_bare_result_entry_that_names_no_parameter_is_refused",
        "LUS2036",
        "back = function (token: Token) -> (other) { (other = token) };\n",
    );
}

// ---- the class of a call and of a `match` that do not reduce -----------------------------

/// What the tests of this section write over: a former of a marked sort
/// given a type, and a function whose result nothing reduces.
const FORMERS: &str = "Fits = type (P: tracked Type) { Fits(inside: ghost P) };\n\
     Proof = type (P: ghost Type) { Proof(inside: P) };\n\
     external side: function (x: u64) -> Two;\n";

/// One run that has to pass.
fn passes(text: &str) {
    let out = run(&format!("{FORMERS}{text}"));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// One run that gives one error of that code, and its text.
fn fails(code: &str, text: &str) -> String {
    let out = run(&format!("{FORMERS}{text}"));
    assert_eq!(out.codes, vec![code.to_string()], "{}", out.text);
    out.text
}

/// The body of a former that declares its sort is checked branch by branch
/// against the sort, and a call of it that does not reduce has the class of
/// that sort (rule 2 of `lang.md` 1.3): a fact and a token are both members
/// of `tracked Type`, and the call counts as `tracked`.
#[test]
fn a_former_of_a_declared_sort_is_checked_branch_by_branch() {
    passes(
        "TurnOf = function (x: u64) -> tracked Type {\n\
         \x20   match side(x) { .Left { Fact } .Right { Token } }\n\
         };\n\
         external held: function (x: u64) -> Fits(TurnOf(x));\n",
    );
    passes(
        "Is = function (x: u64) -> ghost Type {\n\
         \x20   match side(x) { .Left { Fact } .Right { x == x } }\n\
         };\n\
         external shown: function (x: u64) -> Proof(Is(x));\n",
    );
}

/// A branch whose class the declared sort does not hold is LUS2019, at the
/// branch.
#[test]
fn a_branch_that_the_declared_sort_does_not_hold_is_refused() {
    let text = fails(
        "LUS2019",
        "TurnOf = function (x: u64) -> tracked Type {\n\
         \x20   match side(x) { .Left { Fact } .Right { u64 } }\n\
         };\n",
    );
    assert!(text.contains("`u64` is of class `free`"), "{text}");
    assert!(text.contains("tracked Type"), "{text}");
    let text = fails(
        "LUS2019",
        "Is = function (x: u64) -> ghost Type {\n\
         \x20   match side(x) { .Left { Token } .Right { Fact } }\n\
         };\n",
    );
    assert!(text.contains("Token` is of class `tracked`"), "{text}");
}

/// A `match` written as the argument for a binder of a marked sort is
/// checked the same way.
#[test]
fn a_match_given_for_a_binder_of_a_marked_sort_is_checked_branch_by_branch() {
    passes(
        "external shown: function (x: u64) \
         -> Proof(match side(x) { .Left { Fact } .Right { x == x } });\n",
    );
    let text = fails(
        "LUS2019",
        "external shown: function (x: u64) \
         -> Proof(match side(x) { .Left { Fact } .Right { Token } });\n",
    );
    assert!(text.contains("Token` is of class `tracked`"), "{text}");
}

/// The rule of the call comes before the rule of the `match` it unfolds to:
/// a former declared `-> Type` counts as `linear` whatever its branches are, so
/// it is no member of `ghost Type`.
#[test]
fn a_call_of_a_former_declared_of_bare_type_counts_as_one() {
    let text = fails(
        "LUS2019",
        "Loose = function (x: u64) -> Type {\n\
         \x20   match side(x) { .Left { Fact } .Right { Fact } }\n\
         };\n\
         external shown: function (x: u64) -> Proof(Loose(x));\n",
    );
    assert!(text.contains("`Loose(x)` is of class"), "{text}");
}

/// A `match` that does not reduce has the class its branches share, so a
/// binder of two facts is a fact and nothing counts it; where the branches
/// differ it counts as `linear`, and a binder of it is used once.
#[test]
fn a_binder_whose_type_is_a_match_is_held_at_the_class_the_branches_share() {
    passes(
        "quiet = tracked function (x: u64, \
         seen: match side(x) { .Left { Fact } .Right { x == x } }) {\n\
         };\n",
    );
    let text = fails(
        "LUS4001",
        "loud = tracked function (x: u64, \
         held: tracked match side(x) { .Left { Fact } .Right { Token } }) {\n\
         };\n",
    );
    assert!(text.contains("held"), "{text}");
}

/// A type is known to be used once when a field of it is, though its own
/// class is not known (rule 2 of `lang.md` 1.3): a function that gives `(a:
/// T, token: Token)` is an action (rule 6), and a call of it stands in no
/// type.
#[test]
fn a_result_with_a_token_beside_a_field_of_a_class_not_known_makes_an_action() {
    let text = fails(
        "LUS4021",
        "external both: function (T: Type, a: T) -> (a: T, token: Token);\n\
         Is = type (T: Type = _, x: T) { Is };\n\
         typed = function (y: u64) -> u64 {\n\
         \x20   proof: Is(both(a = y)) = .Is;\n\
         \x20   y\n\
         };\n",
    );
    assert!(text.contains("stands in a type"), "{text}");
}

/// A bare `T` is not known to be used once, so a function that gives one is
/// no action and stands in a type.
#[test]
fn a_result_of_a_class_not_known_makes_no_action() {
    passes(
        "external same: function (T: Type, a: T) -> T;\n\
         Is = type (T: Type = _, x: T) { Is };\n\
         typed = function (y: u64) -> u64 {\n\
         \x20   proof: Is(same(a = y)) = .Is;\n\
         \x20   y\n\
         };\n",
    );
}

// ---- an action is not a term ------------------------------------------------------------

/// A call of an action in a type is LUS4021 (rule 6 of `lang.md` 1.3).
#[test]
fn a_call_of_an_action_in_a_type_is_refused() {
    let out = refused(
        "a_call_of_an_action_in_a_type_is_refused",
        "LUS4021",
        "Is = type (x: u64) { Is };\n\
         typed = function (token: Token, y: u64) -> (token) {\n\
         \x20   proof: Is(spend(x = y, token = token)) = .Is;\n\
         \x20   (token)\n\
         };\n",
    );
    assert!(out.text.contains("stands in a type"), "{}", out.text);
}

/// A record of functions over a state of its own, as an allocator is: `grab`
/// and `spend` take or give a token, and `double` does not.
const KIT: &str = "Kit = free type {\n\
     \x20   Kit(\n\
     \x20       State: tracked Type,\n\
     \x20       grab: function (state: State) -> (state, got: Token),\n\
     \x20       spend: function (token: Token, x: u64) -> u64,\n\
     \x20       double: function (x: u64) -> u64,\n\
     \x20   )\n\
     };\n\
     Is = type (x: u64) { Is };\n";

/// A call through a field of a key whose type takes or gives a token is an
/// action, by the type of its callee (rule 6 of `lang.md` 1.3): it is bound
/// in front of its statement, so what it gives back beside the field that
/// is read is in scope again.
#[test]
fn a_call_through_a_field_of_a_key_that_gives_a_token_is_an_action() {
    let out = run(&format!(
        "{KIT}\
         both = function (K: constant Kit, state: K.State) -> (state, got: Token) {{\n\
         \x20   kept = K.grab().got;\n\
         \x20   (got = kept)\n\
         }};\n"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// Such a call in a type is LUS4021, and a call through a field that takes
/// and gives no token is a term there.
#[test]
fn a_call_through_a_field_of_a_key_is_a_term_by_the_type_of_the_field() {
    let out = run(&format!(
        "{KIT}\
         typed = function (K: constant Kit, token: Token, y: u64) -> (token) {{\n\
         \x20   proof: Is(K.spend(x = y, token = token)) = .Is;\n\
         \x20   (token)\n\
         }};\n"
    ));
    assert_eq!(out.codes, vec!["LUS4021".to_string()], "{}", out.text);
    let out = run(&format!(
        "{KIT}\
         typed = function (K: constant Kit, y: u64) -> u64 {{\n\
         \x20   proof: Is(K.double(x = y)) = .Is;\n\
         \x20   y\n\
         }};\n"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// A record of one function that takes and gives no token, an action that
/// fits it, `burn`, and a function that is none, `calm`. `burned` and
/// `calmed` are records of the two.
const OPS: &str = "Ops = free type { Ops(run: function (x: u64) -> u64) };\n\
     burn = function (x: u64) -> u64 {\n\
     \x20   (token = made) = make();\n\
     \x20   spend(x, token = made)\n\
     };\n\
     calm = function (x: u64) -> u64 { x };\n\
     burned: Ops = .Ops(run = burn);\n\
     calmed: Ops = .Ops(run = calm);\n\
     Is = type (x: u64) { Is };\n";

/// A call is a term only when what it is given for a binder in the program
/// that holds a code address holds no action (rule 6 of `lang.md` 1.3). A
/// key is such a binder: the definition runs what the key holds. And the
/// name of a record stands for the record, so it holds the action the
/// record holds, as the record written out does.
#[test]
fn a_call_given_a_record_that_holds_an_action_is_no_term() {
    for (binder, given) in [
        ("k: constant Ops", "burned"),
        ("k: constant Ops", ".Ops(run = burn)"),
        ("k: Ops", "burned"),
    ] {
        let out = run(&format!(
            "{OPS}\
             apply = function (y: u64, {binder}) -> u64 {{ k.run(x = y) }};\n\
             typed = function (y: u64) -> u64 {{\n\
             \x20   proof: Is(apply(y, k = {given})) = .Is;\n\
             \x20   y\n\
             }};\n"
        ));
        assert_eq!(out.codes, vec!["LUS4021".to_string()], "{}", out.text);
        assert!(out.text.contains("stands in a type"), "{}", out.text);
    }
    // In code the call is bound, and a record of a function that is no
    // action is a term in a type.
    let out = run(&format!(
        "{OPS}\
         apply = function (y: u64, k: constant Ops) -> u64 {{ k.run(x = y) }};\n\
         bound = function (y: u64) -> u64 {{ z = apply(y, k = burned); z }};\n\
         typed = function (y: u64) -> u64 {{\n\
         \x20   proof: Is(apply(y, k = calmed)) = .Is;\n\
         \x20   y\n\
         }};\n"
    ));
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
}

/// A closed argument is read as it computes (rule 6 of `lang.md` 1.3):
/// `pick(a = 1)` is a term, since `pick` is no action, and it gives the
/// name of `burn` in a field, so a call given it holds `burn` and stands in
/// no type. Given a value that computes to `calm`, the call is a term.
#[test]
fn a_closed_argument_holds_the_action_it_computes_to() {
    for (picked, codes) in [("burn", vec!["LUS4021".to_string()]), ("calm", Vec::new())] {
        let out = run(&format!(
            "{OPS}\
             pick = function (a: u64) -> Ops {{ .Ops(run = {picked}) }};\n\
             apply = function (y: u64, k: Ops) -> u64 {{ k.run(x = y) }};\n\
             typed = function (y: u64) -> u64 {{\n\
             \x20   proof: Is(apply(y, k = pick(a = 1))) = .Is;\n\
             \x20   y\n\
             }};\n"
        ));
        assert_eq!(out.codes, codes, "{picked}: {}", out.text);
        let out = run(&format!(
            "{OPS}\
             Maybe = type (T: Type) {{ Nothing, Just(value: T) }};\n\
             Step = function (x: u64) -> u64;\n\
             pick = function (a: u64) -> Maybe(Step) {{ .Just(value = {picked}) }};\n\
             apply_opt = function (f: Maybe(Step), y: u64) -> u64 {{\n\
             \x20   match f {{ .Just(value = g) {{ g(x = y) }} .Nothing {{ y }} }}\n\
             }};\n\
             typed = function (y: u64) -> u64 {{\n\
             \x20   proof: Is(apply_opt(f = pick(a = 1), y)) = .Is;\n\
             \x20   y\n\
             }};\n"
        ));
        assert_eq!(out.codes, codes, "{picked}: {}", out.text);
    }
}

/// A field read off a closed value is the name it holds there (rule 6 of
/// `lang.md` 1.3, read where it reduces): `burned.run` mentions `burn`, so
/// a definition that calls it is an action and a call of it stands in no
/// type. A name held in a field that is not read runs nothing: one that
/// gives `burned` along is no action, and neither is one that calls
/// `calmed.run`.
#[test]
fn a_field_read_off_a_closed_record_mentions_the_name_it_holds() {
    let typed = |body: &str, call: &str| {
        run(&format!(
            "{OPS}\
             give = function (o: Ops, y: u64) -> u64 {{ y }};\n\
             under = function (y: u64) -> u64 {{ {body} }};\n\
             typed = function (y: u64) -> u64 {{\n\
             \x20   proof: Is({call}) = .Is;\n\
             \x20   y\n\
             }};\n"
        ))
    };
    let out = typed("burned.run(x = y)", "under(y)");
    assert_eq!(out.codes, vec!["LUS4021".to_string()], "{}", out.text);
    assert!(
        out.text.contains("`under(y)` stands in a type"),
        "{}",
        out.text
    );
    for body in ["give(o = burned, y)", "calmed.run(x = y)"] {
        let out = typed(body, "under(y)");
        assert_eq!(out.codes, Vec::<String>::new(), "{body}: {}", out.text);
    }
}

/// A call through a parameter whose type is a tracked function type that
/// takes a token counts that token, so it is no term either: it stands in
/// no type.
#[test]
fn a_call_through_a_parameter_whose_type_takes_a_token_is_no_term() {
    let out = run("Shown = type (fact: Fact) { Shown };\n\
         typed = function (step: tracked function (token: Token) -> Fact, token: Token, y: u64) -> u64 {\n\
         \x20   proof: Shown(step(token = token)) = .Shown;\n\
         \x20   y\n\
         };\n");
    assert_eq!(out.codes, vec!["LUS4021".to_string()], "{}", out.text);
}

/// The same in a binding written `ghost`.
#[test]
fn a_call_of_an_action_in_a_binding_written_zero_is_refused() {
    let out = refused(
        "a_call_of_an_action_in_a_binding_written_zero_is_refused",
        "LUS4021",
        "erased = function (token: Token, y: u64) -> u64 {\n\
         \x20   x: ghost u64 = spend(x = y, token = token);\n\
         \x20   y\n\
         };\n",
    );
    assert!(
        out.text.contains("stands in a binding written `ghost`"),
        "{}",
        out.text
    );
}

/// And as an argument for a binder held at `ghost`: no binding in front of the
/// statement makes such a call run.
#[test]
fn a_call_of_an_action_in_an_erased_argument_is_refused() {
    let out = refused(
        "a_call_of_an_action_in_an_erased_argument_is_refused",
        "LUS4021",
        "show = function (x: ghost u64, y: u64) -> u64 { y };\n\
         given = function (token: Token, y: u64) -> u64 {\n\
         \x20   show(y, x = spend(x = y, token = token))\n\
         };\n",
    );
    assert!(
        out.text
            .contains("stands in an argument for a binder held at `ghost`"),
        "{}",
        out.text
    );
}

/// A tracked function emits no code, so it calls no action that runs.
#[test]
fn a_tracked_function_that_calls_an_action_that_runs_is_refused() {
    refused(
        "a_tracked_function_that_calls_an_action_that_runs_is_refused",
        "LUS4021",
        "runs = tracked function (token: Token, y: u64) {\n\
         \x20   z = spend(x = y, token = token);\n\
         };\n",
    );
}

/// A tracked function ends (`lang.md` 2.8): an `unbounded` loop in it is
/// LUS5003.
#[test]
fn a_tracked_function_that_may_not_end_is_refused() {
    refused(
        "a_tracked_function_that_may_not_end_is_refused",
        "LUS5003",
        "spins = tracked function (token: Token) -> (token) {\n\
         \x20   loop (token: Token = token) unbounded { self(token = token) }\n\
         };\n",
    );
}

/// A call that is no term is no closed computation: it is never written
/// `constant`, whatever its arguments are (`lang.md` 2.15).
#[test]
fn a_closed_call_of_an_action_is_written_bare() {
    accepted(
        "a_closed_call_of_an_action_is_written_bare",
        "fresh = function () -> u64 {\n\
         \x20   (token = made) = make();\n\
         \x20   spend(x = one, token = made)\n\
         };\n",
    );
}

// ---- a record only inside a branch ------------------------------------------------

/// A type that is a `match` on a value: a tuple of two tokens on one side
/// and of one on the other.
const PICK: &str = "Pick = function (ok: Two) -> tracked Type {\n\
     \x20   match ok {\n\
     \x20       .Left { (a: Token, b: Token) }\n\
     \x20       .Right { (c: Token) }\n\
     \x20   }\n\
     };\n";

/// A branch gives the scrutinee a constructor, so a type that is a `match`
/// on it is a tuple there and a path goes into the value (`lang.md` 2.6,
/// 2.10). Each branch uses every field its own tuple has, and the value is
/// used once as a whole.
#[test]
fn the_paths_of_a_value_that_is_a_record_only_inside_a_branch_are_counted_there() {
    accepted(
        "the_paths_of_a_value_that_is_a_record_only_inside_a_branch_are_counted_there",
        &format!(
            "{PICK}\
             settle = tracked function (ok: Two, outcome: tracked Pick(ok)) {{\n\
             \x20   match ok {{\n\
             \x20       .Left {{\n\
             \x20           take(token = outcome.a);\n\
             \x20           take(token = outcome.b);\n\
             \x20       }}\n\
             \x20       .Right {{\n\
             \x20           take(token = outcome.c);\n\
             \x20       }}\n\
             \x20   }}\n\
             }};\n"
        ),
    );
}

/// A field of the tuple a branch has that the branch leaves is an error
/// there, by its path.
#[test]
fn a_field_left_inside_the_branch_that_makes_the_record_is_refused() {
    let out = refused(
        "a_field_left_inside_the_branch_that_makes_the_record_is_refused",
        "LUS4001",
        &format!(
            "{PICK}\
             settle = tracked function (ok: Two, outcome: tracked Pick(ok)) {{\n\
             \x20   match ok {{\n\
             \x20       .Left {{\n\
             \x20           take(token = outcome.a);\n\
             \x20       }}\n\
             \x20       .Right {{\n\
             \x20           take(token = outcome.c);\n\
             \x20       }}\n\
             \x20   }}\n\
             }};\n"
        ),
    );
    assert!(
        out.text.contains("`outcome.b` is used 0 times"),
        "{}",
        out.text
    );
}

/// The branches agree on the value as a whole: one that uses every field
/// beside one that uses none is refused.
#[test]
fn a_branch_that_uses_the_record_beside_one_that_leaves_it_is_refused() {
    let out = refused(
        "a_branch_that_uses_the_record_beside_one_that_leaves_it_is_refused",
        "LUS4001",
        &format!(
            "{PICK}\
             settle = tracked function (ok: Two, outcome: tracked Pick(ok)) {{\n\
             \x20   match ok {{\n\
             \x20       .Left {{\n\
             \x20           take(token = outcome.a);\n\
             \x20           take(token = outcome.b);\n\
             \x20       }}\n\
             \x20       .Right {{ }}\n\
             \x20   }}\n\
             }};\n"
        ),
    );
    assert!(
        out.text.contains("`outcome` is used 0 times"),
        "{}",
        out.text
    );
}

// ---- a list of tokens that is built --------------------------------------------

/// The tail of a list of tokens is a list of tokens in its turn (`lang.md`
/// 2.4): a token that the tail takes is counted, one found for a field as
/// one written.
#[test]
fn the_tail_of_a_list_of_tokens_counts_what_it_takes() {
    accepted(
        "the_tail_of_a_list_of_tokens_counts_what_it_takes",
        "push = tracked function (a: Token, b: Token, rest: tracked List(Box))\n\
         \x20   -> (all: tracked List(Box)) {\n\
         \x20   (all = .Prepend(.Box(seal = one, token = a), .Prepend(.Box(seal = one), rest)))\n\
         };\n",
    );
}

/// A token that neither the head nor the tail takes is left.
#[test]
fn a_token_the_tail_does_not_take_is_left() {
    let out = refused(
        "a_token_the_tail_does_not_take_is_left",
        "LUS4001",
        "push = tracked function (a: Token, b: Token, rest: tracked List(Token))\n\
         \x20   -> (all: tracked List(Token)) {\n\
         \x20   (all = .Prepend(a, rest))\n\
         };\n",
    );
    assert!(out.text.contains("`b` is used 0 times"), "{}", out.text);
}

/// A token that the head and the tail both take is used twice.
#[test]
fn a_token_in_the_head_and_in_the_tail_is_used_twice() {
    let out = refused(
        "a_token_in_the_head_and_in_the_tail_is_used_twice",
        "LUS4001",
        "push = tracked function (a: Token, rest: tracked List(Token))\n\
         \x20   -> (all: tracked List(Token)) {\n\
         \x20   (all = .Prepend(a, .Prepend(a, rest)))\n\
         };\n",
    );
    assert!(
        out.text.contains("`a` is used more than once"),
        "{}",
        out.text
    );
}
/// A `tracked` field left out under `as` stays in the value the name holds
/// (`lang.md` 2.6): using the name is one use of it, so a field whose type
/// names another field of the branch leaves the branch in that value.
#[test]
fn a_field_left_out_under_as_leaves_the_branch_in_the_value_of_the_name() {
    accepted(
        "a_field_left_out_under_as_leaves_the_branch_in_the_value_of_the_name",
        "external Counted: function (n: Natural) -> tracked Type;\n\
         Guard = tracked type (state: Natural) {\n\
         \x20   Live(out: Natural, count: Counted(out)),\n\
         \x20   Over(zero: state == .Zero),\n\
         };\n\
         keep = tracked function (state: Natural, guard: Guard(state)) -> (got: Guard(state)) {\n\
         \x20   match guard {\n\
         \x20       .Over as whole { (got = whole) }\n\
         \x20       .Live as whole { (got = whole) }\n\
         \x20   }\n\
         };\n",
    );
}
