//! The one limit of steps of a `constant` (`lang.md` 2.15): the checker and the
//! kernel that checks it again count the same steps, and a `constant` cut short
//! at 10,000,000 of them is refused. The kernel refuses it with `Why::Limit`,
//! a limit of the compiler, whatever value form the `constant` carries.
//!
//! The checker refuses such a `constant` first, so the refusal is a program it
//! accepts, with one change made to its terms as a checker that was wrong
//! would give them: the count of turns of a loop, with the value form it
//! carries left as it was. The checker counts the steps of a turn, and the
//! count changed to is one turn past the last that fits. At the last that
//! fits, with its own value form, the kernel computes the `constant` to its end.
//!
//! Each turn of the loop writes a local of a thousand cells whole, so a turn
//! is a thousand steps and the limit is passed in few turns.

use lus_core::ids::{GlobalId, Origin, TermId};
use lus_core::signature::Signature;
use lus_core::store::TermStore;
use lus_core::term::Term;
use lus_elab::{DiskFiles, Elaboration, collect, load};
use lus_kernel::{Why, strict};

/// The global of the program with that name.
type Find<'a> = &'a dyn Fn(&str) -> GlobalId;

/// The name of a global of the program.
type NameOf<'a> = &'a dyn Fn(GlobalId) -> String;

/// One change to the terms of the program.
type Change<'a> = &'a (dyn Fn(&mut TermStore, &mut Signature, Find) + Sync);

/// A loop of `turns` turns, each of which writes a local of a thousand
/// cells whole, and which gives the number of the last turn.
const CHURN: &str = "(Pointer) = std.memory;

big: Array(u64, 1000) = [0; 1000];

churn = function (turns: constant u64) -> constant u64 {
    loop (i: u64 = 0, last: u64 = 0) {
        .Yes = i < turns else {
            .No { last }
        };
        cells: Array(u64, 1000) = big;
        mutable cells[3] = i;
        got = cells[3];
        self(i = i + 1, last = got)
    }
};
";

/// The count of turns of the program as it is written.
const TURNS: u64 = 7;

/// The program with the constants `names`, the first at `TURNS` turns and
/// each next one at one turn more.
fn churned(names: &[&str]) -> String {
    let mut text = CHURN.to_string();
    for (more, name) in (0..).zip(names) {
        text.push_str(&format!("{name} = churn(turns = {});\n", TURNS + more));
    }
    text
}

/// Elaborates the file `main.lus` holding `text` over the library of the
/// repository, with no error, and gives `ask` the elaboration, the globals
/// it declares, a way to find one by its name and the name of each.
fn elaborated<T: Send>(
    name: &str,
    text: &str,
    ask: impl FnOnce(&Elaboration, &[GlobalId], Find, NameOf) -> T + Send,
) -> T {
    let repo = lus_testkit::repo_root();
    let dir =
        std::env::temp_dir().join(format!("lus-constant-steps-{name}-{}", std::process::id()));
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
        ask(&run, &globals, &find, &name_of)
    });
    let _ = std::fs::remove_dir_all(&dir);
    answer
}

/// What the kernel refuses of the definitions named in `names`, of `text`
/// over the library of the repository, once `change` has rewritten its
/// terms. The elaborator and the passes over the core accept the program as
/// it is written.
fn kernel_says(name: &str, text: &str, names: &[&str], change: Change) -> Vec<(String, Why)> {
    elaborated(name, text, |run, globals, find, name_of| {
        let ctx = run.ctx();
        let cx = ctx.cx();
        let mut store = cx.store().clone();
        let mut signature = cx.signature().clone();
        change(&mut store, &mut signature, find);
        let some_value = |name| ctx.text_of(name) == "self";
        let answer = lus_kernel::check_program(
            &store,
            &signature,
            run.check_info(),
            globals,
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
    })
}

/// The term the one `constant` in the body of `name` computes, and the value
/// form it carries.
fn constant(store: &TermStore, signature: &Signature, name: GlobalId) -> (TermId, TermId) {
    let body = signature
        .global(name)
        .and_then(|decl| decl.body)
        .expect("the constant has a body");
    let found = under(store, signature, body, |_, node| match node {
        Term::Const(written, form) => Some((written, form)),
        _ => None,
    });
    let [one] = found.as_slice() else {
        panic!("one `constant` is expected: {found:?}");
    };
    *one
}

/// The one literal under `term` whose value is `value`.
fn literal(store: &TermStore, signature: &Signature, term: TermId, value: u64) -> TermId {
    let found = under(store, signature, term, |at, node| match node {
        Term::Integer(_, bits) if bits == value => Some(at),
        _ => None,
    });
    let [one] = found.as_slice() else {
        panic!("one literal {value} is expected: {found:?}");
    };
    *one
}

/// What `pick` gives of each term under `term`, `term` itself included.
fn under<T>(
    store: &TermStore,
    signature: &Signature,
    term: TermId,
    pick: impl Fn(TermId, Term) -> Option<T>,
) -> Vec<T> {
    let mut found = Vec::new();
    let mut todo = vec![term];
    while let Some(at) = todo.pop() {
        let node = store.term(at).expect("the store holds the term");
        found.extend(pick(at, node));
        let children = lus_core::children::children(store, signature, node).expect("its parts");
        todo.extend(children.into_iter().map(|child| child.term));
    }
    found
}

/// Makes the literal `from` under the term or the value form of the
/// constant `name` the literal `to`, of the same type.
fn relit(
    store: &mut TermStore,
    signature: &Signature,
    name: GlobalId,
    form: bool,
    from: u64,
    to: u64,
) {
    let (written, carried) = constant(store, signature, name);
    let term = if form { carried } else { written };
    let at = literal(store, signature, term, from);
    let Some(Term::Integer(ty, _)) = store.term(at) else {
        unreachable!("the term is a literal");
    };
    assert!(store.overwrite_shared(at, Term::Integer(ty, to), Origin::CHECKER));
}

/// How many steps the checker takes to compute each of the constants
/// `names` of `text`.
fn checker_steps(name: &str, text: &str, names: &[&str]) -> Vec<u64> {
    elaborated(name, text, |run, _, find, _| {
        let cx = run.ctx().cx();
        names
            .iter()
            .map(|wanted| {
                let (written, _) = constant(cx.store(), cx.signature(), find(wanted));
                let never = |_| false;
                let env = lus_core::value::Env::empty();
                let scope = lus_core::strict::Scope {
                    env: &env,
                    types: &[],
                    may_not_end: &never,
                    limit: lus_core::strict::STEP_LIMIT,
                };
                match lus_core::strict::evaluate(cx, &scope, written) {
                    Ok((_, steps)) => steps,
                    Err(stop) => panic!("the checker did not compute `{wanted}`: {stop:?}"),
                }
            })
            .collect()
    })
}

/// The most turns whose run ends within the limit of `lang.md` 2.15, as the
/// checker counts its steps.
fn most_turns() -> u64 {
    let names = ["first", "second", "third"];
    let steps = checker_steps("length_field_counts_items", &churned(&names), &names);
    let [first, second, third] = steps.as_slice() else {
        unreachable!("three constants");
    };
    let turn = second - first;
    assert_eq!(
        third - second,
        turn,
        "each turn is as many steps: {steps:?}"
    );
    let fixed = first - TURNS * turn;
    (lus_core::strict::STEP_LIMIT - fixed) / turn
}

#[test]
fn the_kernel_and_the_checker_have_one_limit_of_steps() {
    // `lang.md` 2.15: the checker and the kernel count the same steps
    // against the same limit.
    assert_eq!(strict::MAX_STRICT_STEPS, lus_core::strict::STEP_LIMIT);
    assert_eq!(strict::MAX_STRICT_STEPS, 10_000_000);
}

#[test]
fn a_const_that_runs_past_the_limit_of_steps_is_refused_at_it() {
    // `lang.md` 2.15: a `constant` cut short at the limit is a limit of the
    // compiler, `Why::Limit`, and not a `constant` that computes to another
    // value than the one it carries.
    let text = churned(&["last"]);
    let names = ["churn", "last"];
    assert_eq!(
        kernel_says("written", &text, &names, &|_, _, _| {}),
        Vec::new()
    );
    let past = most_turns() + 1;
    let refused = kernel_says("past", &text, &names, &|store, signature, find| {
        relit(store, signature, find("last"), false, TURNS, past);
    });
    assert_eq!(refused, vec![("last".to_string(), Why::Limit)]);
}

#[test]
fn a_const_that_ends_within_the_limit_of_steps_is_computed_to_its_end() {
    // `lang.md` 2.15: what the checker computes within the limit, the kernel
    // computes within it too, on the last turn that fits.
    let most = most_turns();
    let names = ["churn", "last"];
    let accepted = kernel_says(
        "within",
        &churned(&["last"]),
        &names,
        &|store, signature, find| {
            relit(store, signature, find("last"), false, TURNS, most);
            relit(store, signature, find("last"), true, TURNS - 1, most - 1);
        },
    );
    assert_eq!(accepted, Vec::new());
}

/// How many steps the kernel takes to compute the `constant` in the body of
/// each of `names` of `text`: the least limit it computes it within.
fn kernel_steps(name: &str, text: &str, names: &[&str]) -> Vec<u64> {
    elaborated(name, text, |run, _, find, _| {
        let cx = run.ctx().cx();
        let (store, signature) = (cx.store(), cx.signature());
        names
            .iter()
            .map(|wanted| {
                let id = find(wanted);
                let (written, _) = constant(store, signature, id);
                let info = run.check_info();
                let mut kernel = lus_kernel::Kernel::new(store, signature, info);
                let ty = signature.global(id).expect("a global").ty;
                let context = lus_kernel::typing::Context::new();
                let env = lus_kernel::value::Env::new();
                let ty = lus_kernel::eval::eval(&mut kernel, &env, ty)
                    .unwrap_or_else(|refusal| panic!("{refusal:?}"));
                (1..10_000)
                    .find(|&limit| {
                        matches!(
                            strict::normalize_within(&mut kernel, &context, written, &ty, limit),
                            Ok(strict::Outcome::Value(_))
                        )
                    })
                    .unwrap_or_else(|| panic!("the kernel did not compute `{wanted}`"))
            })
            .collect()
    })
}

#[test]
fn a_vector_const_takes_as_many_steps_in_the_kernel_as_in_the_checker() {
    // `lang.md` 2.15: a call of `splat` or `insert` that gives a value form
    // is one step, and its field one more. A binding is none.
    let text = "(u32x4, u8x16) = std.simd;

k: u32 = 7;
b: u8 = 9;
first: u32x4 = constant [k, 2, 3, 4];
computed: u32x4 = constant [k, k + 1, 3, k * 2];
wide: u8x16 = constant [b, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, b + 1];
";
    let names = ["first", "computed", "wide"];
    let checker = checker_steps("vector-checker", text, &names);
    let kernel = kernel_steps("vector-kernel", text, &names);
    // `first`: `k` unfolded, then four calls and their fields. `computed`:
    // `k` three times, and `machine_integer_sum` and `machine_integer_product` each a call and a
    // field. `wide`: `b` twice, `machine_integer_sum` and its field, sixteen calls and
    // their fields.
    assert_eq!(kernel, vec![9, 15, 36]);
    assert_eq!(kernel, checker);
}

#[test]
fn a_float_const_takes_as_many_steps_in_the_kernel_as_in_the_checker() {
    // `lang.md` 2.11 and 2.15: a float literal is a value form, made once
    // where it is written, so a step of the checker reads it as it stands.
    let text = "(f64) = std.floats;

x: f64 = 1.5;
summed: f64 = constant { 0.1 + 0.2 };
chained: f64 = constant { x * 2.0 + x };
nested: f64 = constant {
    a = x + 0.25;
    b = x - 0.25;
    a * b / 2.0
};
";
    let names = ["summed", "chained", "nested"];
    let checker = checker_steps("float-checker", text, &names);
    let kernel = kernel_steps("float-kernel", text, &names);
    assert_eq!(kernel, vec![6, 10, 18]);
    assert_eq!(kernel, checker);
}
