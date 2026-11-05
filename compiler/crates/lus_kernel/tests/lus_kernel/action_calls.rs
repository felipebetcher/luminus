//! A call where it runs through a function value of a type that takes or
//! gives a value used once, a parameter or a field of a key, is a mention of
//! an action, as a call of an action by its name is (rule 6 of `lang.md`
//! 1.3). So a definition whose one action is such a call is an action. A
//! call through a function value held at `ghost` is no such mention, and one
//! through a function value of a type that takes and gives nothing used once
//! stays out: `twice(flip, 1)` reduces in a type.
//!
//! The checker writes the table of actions so, and the kernel agrees with
//! it. Where the table misses such an action, as a checker that was wrong
//! would write it, the kernel alone refuses the definition.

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

/// The table of actions without `name`, as a checker that reads a
/// definition by the names it mentions alone writes it.
fn no_action(signature: &mut Signature, find: Find, name: &str) {
    signature.unset_action(find(name));
}

/// The definitions of [`through_a_key`].
const DEFINED: [&str; 5] = ["make_tok", "take_tok", "table", "written", "via"];

/// A record of two functions over a token, `make`, which gives one, and
/// `take`, which takes one; two instances of it, `table` of two definitions
/// and `written` of two functions written in place; and `via`, whose only
/// calls are through the fields of its key `ops`.
fn through_a_key() -> String {
    "Tok = tracked type { Tok };\n\
     Ops = free type {\n\
     \x20   Ops(\n\
     \x20       make: function (n: u64) -> (n: u64, tok: Tok),\n\
     \x20       take: function (n: u64, tok: Tok) -> u64,\n\
     \x20   ),\n\
     };\n\
     make_tok = function (n: u64) -> (n: u64, tok: Tok) { (n, tok = .Tok) };\n\
     take_tok = function (n: u64, tok: Tok) -> u64 {\n\
     \x20   .Tok = tok;\n\
     \x20   n\n\
     };\n\
     table: Ops = .Ops(make = make_tok, take = take_tok);\n\
     written: Ops = .Ops(\n\
     \x20   make = function (n: u64) -> (n: u64, tok: Tok) { (n, tok = .Tok) },\n\
     \x20   take = function (n: u64, tok: Tok) -> u64 { .Tok = tok; n },\n\
     );\n\
     via = function (n: u64, ops: constant Ops) -> u64 {\n\
     \x20   (n = m, tok = t) = ops.make(n);\n\
     \x20   ops.take(n = m, tok = t)\n\
     };\n"
        .to_string()
}

/// Asserts that the kernel accepts `name` with the table the checker
/// wrote, and refuses it alone once the table misses it.
#[track_caller]
fn an_action_by_its_calls(test: &str, text: &str, names: &[&str], name: &str) {
    assert_eq!(kernel_says(test, text, names, &|_, _, _| {}), Vec::new());
    let missed = format!("{test}-missed");
    let refused = kernel_says(&missed, text, names, &|_, signature, find| {
        no_action(signature, find, name);
    });
    assert!(
        matches!(refused.as_slice(), [(said, Why::Actions(_))] if said == name),
        "{refused:?}"
    );
}

#[test]
fn a_definition_that_calls_through_a_field_of_a_key_that_takes_a_token_is_an_action() {
    // `lang.md` 1.3, rule 6: `ops.make` and `ops.take` are of types that
    // give and take a value used once, so `via` is an action, as the same
    // body with `make_tok` and `take_tok` in their place is. A table that
    // reads `via` by the names it mentions alone misses it.
    an_action_by_its_calls("via", &through_a_key(), &DEFINED, "via");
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
    an_action_by_its_calls("parameter", text, &["apply"], "apply");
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
    an_action_by_its_calls("local", text, &["spend"], "spend");
}

#[test]
fn a_call_through_a_parameter_that_takes_and_gives_nothing_used_once_reduces_in_a_type() {
    // `lang.md` 1.3, rule 6: `f` takes and gives no value used once, so
    // `twice` is no action, and `twice(flip, 1)` is `linear` in a type.
    let text = "flip = function (x: u64) -> u64 { xor(a = x, b = 1).result };\n\
                twice = function (f: function (x: u64) -> u64, n: u64) -> u64 {\n\
                \x20   f(x = f(x = n))\n\
                };\n\
                used = function (n: u64) -> u64 {\n\
                \x20   same: twice(f = flip, n = 1) == 1 = .Reflexivity;\n\
                \x20   n\n\
                };\n";
    let refused = kernel_says("twice", text, &["flip", "twice", "used"], &|_, _, _| {});
    assert_eq!(refused, Vec::new());
}

#[test]
fn a_call_through_a_function_value_held_at_zero_is_no_mention_of_an_action() {
    // `lang.md` 1.3 rule 6, 2.5: a tracked function type is of class `ghost`,
    // so `f` is held at `ghost` and the call through it in `step` runs nothing,
    // though the type of `f` takes and gives a token: `step` is no action,
    // and a table that says it is one is wrong.
    let text = "Tok = tracked type { Tok };\n\
                step = tracked function (f: tracked function (tok: Tok) -> (tok: Tok)) -> u64 {\n\
                \x20   (tok = t) = f(tok = .Tok);\n\
                \x20   .Tok = t;\n\
                \x20   0\n\
                };\n";
    let refused = kernel_says("held-at-zero", text, &["step"], &|_, _, _| {});
    assert_eq!(refused, Vec::new());
    let wrong = kernel_says(
        "held-at-zero-wrong",
        text,
        &["step"],
        &|_, signature, find| {
            signature
                .set_action(find("step"))
                .unwrap_or_else(|_| panic!("the signature holds `step`"));
        },
    );
    assert!(
        matches!(wrong.as_slice(), [(said, Why::Actions(_))] if said == "step"),
        "{wrong:?}"
    );
}

#[test]
fn a_field_of_an_instance_that_gives_a_type_stands_in_a_type_beside_an_action() {
    // `lang.md` 1.3, rule 6: an instance is a value form, and its projection
    // is the one field. `kinds.Held(n)` is `Tok(n)` in the type of `spend`,
    // though `kinds` also holds `take_tok`, an action.
    let text = "Tok = tracked type (n: u64) { Tok };\n\
                Ops = free type {\n\
                \x20   Ops(\n\
                \x20       Held: function (n: u64) -> tracked Type,\n\
                \x20       take: function (n: u64, tok: Held(n)) -> u64,\n\
                \x20   ),\n\
                };\n\
                take_tok = function (n: u64, tok: Tok(n)) -> u64 {\n\
                \x20   .Tok = tok;\n\
                \x20   n\n\
                };\n\
                kinds: Ops = .Ops(take = take_tok);\n\
                spend = function (n: u64, tok: kinds.Held(n)) -> u64 {\n\
                \x20   kinds.take(n)\n\
                };\n";
    let refused = kernel_says("projection", text, &["kinds", "spend"], &|_, _, _| {});
    assert_eq!(refused, Vec::new());
}
