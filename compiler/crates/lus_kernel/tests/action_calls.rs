//! A call where it runs through a function value of a type that takes or
//! gives a value used once, a parameter or a field of a key, is a mention of
//! an action, as a call of an action by its name is (rule 6 of `lang.md`
//! 1.3). So a definition whose one action is such a call is an action, and a
//! call of it stands in code only. A call through a function value held at
//! `0` is no such mention, and one through a function value of a type that
//! takes and gives nothing used once stays out: `twice(flip, 1)` reduces in
//! a type.
//!
//! Where the table of actions the elaborator wrote misses such an action,
//! the table is given the one change a checker that was right would make,
//! and the kernel is asked of the program both ways.

use lus_core::ids::GlobalId;
use lus_core::signature::Signature;
use lus_core::store::TermStore;
use lus_elab::{DiskFiles, collect, load};
use lus_kernel::Why;

/// The global of the program with that name.
type Find<'a> = &'a dyn Fn(&str) -> GlobalId;

/// One change to the terms of the program.
type Change<'a> = &'a (dyn Fn(&mut TermStore, &mut Signature, Find) + Sync);

/// What the kernel refuses of the definitions named in `names`, of `text`
/// over the library of the repository, once `change` has rewritten its
/// terms. The elaborator and the passes over the core accept the program as
/// it is written.
fn kernel_says(name: &str, text: &str, names: &[&str], change: Change) -> Vec<(String, Why)> {
    let repo = lus_testkit::repo_root();
    let dir = std::env::temp_dir().join(format!("lus-action-calls-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    if let Err(error) = std::fs::create_dir_all(&dir) {
        panic!("cannot make {}: {error}", dir.display());
    }
    let file = dir.join("main.lus");
    if let Err(error) = std::fs::write(&file, text) {
        panic!("cannot write {}: {error}", file.display());
    }
    let roots = vec![(
        "std".to_string(),
        repo.join("std").to_string_lossy().into_owned(),
    )];
    let inputs = vec![dir.to_string_lossy().into_owned()];
    let answer = lus_testkit::with_big_stack(|| {
        let mut session = load(&DiskFiles, &roots, &inputs);
        collect(&mut session);
        let mut run = lus_elab::elaborate(&session);
        let mut said = session.diagnostics().to_vec();
        said.extend(run.diagnostics().iter().cloned());
        said.extend(lus_elab::passes::run(&mut run));
        let said: Vec<String> = said
            .iter()
            .map(|diag| format!("{}: {}", diag.code, diag.message))
            .collect();
        assert!(said.is_empty(), "{}", said.join("\n"));
        let globals: Vec<GlobalId> = run
            .declared()
            .iter()
            .flat_map(|declared| (declared.globals.0..declared.globals.1).map(GlobalId::new))
            .collect();
        let ctx = run.ctx();
        let cx = ctx.cx();
        let name_of = |id: GlobalId| {
            cx.signature()
                .global(id)
                .map_or_else(String::new, |decl| ctx.text_of(decl.name))
        };
        let find = |wanted: &str| {
            run.definitions()
                .iter()
                .map(|defined| defined.global)
                .find(|id| name_of(*id) == wanted)
                .unwrap_or_else(|| panic!("no `{wanted}` in the program"))
        };
        let mut store = cx.store().clone();
        let mut signature = cx.signature().clone();
        change(&mut store, &mut signature, &find);
        let some_value = |name| ctx.text_of(name) == "self";
        let answer = lus_kernel::check_program(
            &store,
            &signature,
            run.check_info(),
            &globals,
            &some_value,
            &[],
        );
        answer
            .err()
            .unwrap_or_default()
            .iter()
            .map(|refusal| (name_of(refusal.global), refusal.why))
            .filter(|(name, _)| names.contains(&name.as_str()))
            .collect()
    });
    let _ = std::fs::remove_dir_all(&dir);
    answer
}

/// The table of actions with `name` in it, as a checker that reads a call
/// through a function value by the type of its callee writes it.
fn an_action(signature: &mut Signature, find: Find, name: &str) {
    signature
        .set_action(find(name))
        .unwrap_or_else(|_| panic!("the signature does not hold `{name}`"));
}

/// The definitions of [`through_a_key`] before `rest`.
const DEFINED: [&str; 5] = ["make_tok", "take_tok", "table", "written", "via"];

/// A record of two functions over a token, `make`, which gives one, and
/// `take`, which takes one; two instances of it, `table` of two definitions
/// and `written` of two functions written in place; and `via`, whose only
/// calls are through the fields of its key `ops`. Then `rest`.
fn through_a_key(rest: &str) -> String {
    format!(
        "Tok = tracked type {{ Tok }};\n\
         Ops = * type {{\n\
         \x20   Ops(\n\
         \x20       make: function (n: u64) -> (n: u64, tok: Tok),\n\
         \x20       take: function (n: u64, tok: Tok) -> u64,\n\
         \x20   ),\n\
         }};\n\
         make_tok = function (n: u64) -> (n: u64, tok: Tok) {{ (n, tok = .Tok) }};\n\
         take_tok = function (n: u64, tok: Tok) -> u64 {{\n\
         \x20   .Tok = tok;\n\
         \x20   n\n\
         }};\n\
         table: Ops = .Ops(make = make_tok, take = take_tok);\n\
         written: Ops = .Ops(\n\
         \x20   make = function (n: u64) -> (n: u64, tok: Tok) {{ (n, tok = .Tok) }},\n\
         \x20   take = function (n: u64, tok: Tok) -> u64 {{ .Tok = tok; n }},\n\
         );\n\
         via = function (n: u64, ops: const Ops) -> u64 {{\n\
         \x20   (n = m, tok = t) = ops.make(n);\n\
         \x20   ops.take(n = m, tok = t)\n\
         }};\n\
         {rest}"
    )
}

/// The definitions of [`through_a_key`] and `more`.
fn defined_and(more: &str) -> Vec<&str> {
    DEFINED.iter().copied().chain([more]).collect()
}

#[test]
fn a_definition_that_calls_through_a_field_of_a_key_that_takes_a_token_is_an_action() {
    // `lang.md` 1.3, rule 6: `ops.make` and `ops.take` are of types that
    // give and take a value used once, so `via` is an action, as the same
    // body with `make_tok` and `take_tok` in their place is.
    let text = through_a_key("");
    let refused = kernel_says("via", &text, &DEFINED, &|_, signature, find| {
        an_action(signature, find, "via");
    });
    assert_eq!(refused, Vec::new());
}

#[test]
fn a_table_that_holds_no_such_definition_as_an_action_is_wrong() {
    // `lang.md` 1.3, rule 6: a table that reads `via` by the names it
    // mentions alone misses the action its calls through `ops` make.
    let text = through_a_key("");
    let refused = kernel_says("via-missed", &text, &DEFINED, &|_, _, _| {});
    assert!(
        matches!(refused.as_slice(), [(name, Why::Actions(_))] if name == "via"),
        "{refused:?}"
    );
}

#[test]
fn a_definition_that_calls_through_a_parameter_that_gives_a_token_is_an_action() {
    // `lang.md` 1.3, rule 6: the type of the callee says it, whatever its
    // head, so a call through a parameter is read as one through a field of
    // a key is.
    let text = "Tok = tracked type { Tok };\n\
                apply = function (\n\
                \x20   n: u64,\n\
                \x20   make: function (n: u64) -> (n: u64, tok: Tok),\n\
                \x20   take: function (n: u64, tok: Tok) -> u64,\n\
                ) -> u64 {\n\
                \x20   (n = m, tok = t) = make(n);\n\
                \x20   take(n = m, tok = t)\n\
                };\n";
    let refused = kernel_says("parameter", text, &["apply"], &|_, signature, find| {
        an_action(signature, find, "apply");
    });
    assert_eq!(refused, Vec::new());
    let as_written = kernel_says("parameter-written", text, &["apply"], &|_, _, _| {});
    assert!(
        matches!(as_written.as_slice(), [(name, Why::Actions(_))] if name == "apply"),
        "{as_written:?}"
    );
}

#[test]
fn a_call_of_such_an_action_stands_in_no_type() {
    // `lang.md` 1.3, rule 6: a call of an action is no term, so it stands
    // where code does only, never in a type (LUS4021). `written` holds no
    // action by name, so the call is a term only while `via` is no action.
    let text = through_a_key(
        "used = function (n: u64) -> u64 {\n\
         \x20   same: Eq(via(n = 1, ops = written), via(n = 1, ops = written)) = .Refl;\n\
         \x20   n\n\
         };\n",
    );
    let names = defined_and("used");
    let refused = kernel_says("in-a-type", &text, &names, &|_, signature, find| {
        an_action(signature, find, "via");
    });
    assert_eq!(refused, vec![("used".to_string(), Why::Action)]);
    let as_written = kernel_says("in-a-type-written", &text, &names, &|_, _, _| {});
    assert!(
        matches!(as_written.as_slice(), [(name, Why::Actions(_))] if name == "via"),
        "{as_written:?}"
    );
}

#[test]
fn a_call_of_such_an_action_stands_in_no_tracked_function() {
    // `lang.md` 1.3, rule 6: nothing in the body of a tracked function
    // runs, and a call there of an action that runs is LUS4021. A call of a
    // function that runs and is no action is a term there.
    let text = through_a_key(
        "watched = tracked function (n: u64) -> u64 {\n\
         \x20   via(n, ops = written)\n\
         };\n",
    );
    let names = defined_and("watched");
    let refused = kernel_says("in-tracked", &text, &names, &|_, signature, find| {
        an_action(signature, find, "via");
    });
    assert_eq!(refused, vec![("watched".to_string(), Why::Action)]);
    let as_written = kernel_says("in-tracked-written", &text, &names, &|_, _, _| {});
    assert!(
        matches!(as_written.as_slice(), [(name, Why::Actions(_))] if name == "via"),
        "{as_written:?}"
    );
}

#[test]
fn a_call_through_a_parameter_that_takes_and_gives_nothing_used_once_reduces_in_a_type() {
    // `lang.md` 1.3, rule 6: `f` takes and gives no value used once, so
    // `twice` is no action, and `twice(flip, 1)` is `1` in a type.
    let text = "flip = function (x: u64) -> u64 { x ^ 1 };\n\
                twice = function (f: function (x: u64) -> u64, n: u64) -> u64 {\n\
                \x20   f(x = f(x = n))\n\
                };\n\
                used = function (n: u64) -> u64 {\n\
                \x20   same: Eq(twice(f = flip, n = 1), 1) = .Refl;\n\
                \x20   n\n\
                };\n";
    let refused = kernel_says("twice", text, &["flip", "twice", "used"], &|_, _, _| {});
    assert_eq!(refused, Vec::new());
}

#[test]
fn a_call_through_a_function_value_held_at_zero_is_no_mention_of_an_action() {
    // `lang.md` 1.3 rule 6, 2.5: a tracked function type is of class `0`,
    // so `f` is held at `0` and the call through it in `step` runs nothing,
    // though the type of `f` takes and gives a token: `step` is no action.
    let text = "Tok = tracked type { Tok };\n\
                step = tracked function (f: tracked function (tok: Tok) -> (tok: Tok)) -> u64 {\n\
                \x20   (tok = t) = f(tok = .Tok);\n\
                \x20   .Tok = t;\n\
                \x20   0\n\
                };\n";
    let refused = kernel_says("held-at-zero", text, &["step"], &|_, _, _| {});
    assert_eq!(refused, Vec::new());
}

#[test]
fn a_definition_that_calls_a_local_function_that_takes_a_token_is_an_action() {
    // `lang.md` 1.3, rule 6: a function written in the body and bound to a
    // local is a function value as a parameter is, and its type takes a
    // value used once.
    let text = "Tok = tracked type { Tok };\n\
                spend = function (n: u64) -> u64 {\n\
                \x20   take = function (n: u64, tok: Tok) -> u64 { .Tok = tok; n };\n\
                \x20   take(n, tok = .Tok)\n\
                };\n";
    let refused = kernel_says("local", text, &["spend"], &|_, signature, find| {
        an_action(signature, find, "spend");
    });
    assert_eq!(refused, Vec::new());
    let as_written = kernel_says("local-written", text, &["spend"], &|_, _, _| {});
    assert!(
        matches!(as_written.as_slice(), [(name, Why::Actions(_))] if name == "spend"),
        "{as_written:?}"
    );
}
