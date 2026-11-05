//! What a lambda captures (`lang.md` 2.5): no variable whose type
//! `Objective` refutes or does not decide (3.8), whatever its class. A part
//! the judgment does not decide, a type variable of any sort, needs the fact
//! `Objective` of that part in scope, as a variable or as a field of one.
//!
//! The checker refuses such a program first, so each refusal is a program
//! it accepts, with one change made to its terms as a checker that was
//! wrong would give them: the fact the capture needs is taken away. The
//! judgment on a type that holds a fact in a field is asked directly.
//!
//! What a lambda captures is held at `ghost`, so a token in it is no resource
//! and gives no fact: it counts as objective there, and only there.

use lus_core::ids::{GlobalId, Ix, Origin, TermId};
use lus_core::signature::Signature;
use lus_core::store::TermStore;
use lus_core::term::{Binder, DecidedData, Term};
use lus_elab::{DiskFiles, collect, load};
use lus_kernel::eval::{eval, whnf};
use lus_kernel::typing::Context;
use lus_kernel::value::{Env, Value, ValueKind};
use lus_kernel::{Kernel, Refusal, Why, class, objective};

/// The global of the program with that name.
type Find<'a> = &'a dyn Fn(&str) -> GlobalId;

/// A judgment on a type under locals, with the facts in scope.
type Judge = fn(&mut Kernel, &Context, &Value, &[Value]) -> Result<bool, Refusal>;

/// One change to the terms of the program.
type Change<'a> = &'a (dyn Fn(&mut TermStore, &mut Signature, Find) + Sync);

/// What the kernel refuses of the definitions named in `names`, of `text`
/// over the library of the repository, once `change` has rewritten its
/// terms. The elaborator and the passes over the core accept the program as
/// it is written.
fn kernel_says(name: &str, text: &str, names: &[&str], change: Change) -> Vec<(String, Why)> {
    kernel_says_past(name, text, names, change, &[])
}

/// [`kernel_says`], where the elaborator or the passes over the core may
/// report the codes `past` and still write the core the kernel is asked of.
fn kernel_says_past(
    name: &str,
    text: &str,
    names: &[&str],
    change: Change,
    past: &[&str],
) -> Vec<(String, Why)> {
    let repo = lus_testkit::repo_root();
    let dir = std::env::temp_dir().join(format!("lus-captures-{name}-{}", std::process::id()));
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
            .filter(|diag| !past.contains(&diag.code.to_string().as_str()))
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

/// Makes the binder `number` of the function `name`, in its type and in
/// its body, a value of the first binder, a type: no fact.
fn no_fact(store: &mut TermStore, signature: &Signature, name: GlobalId, number: usize) {
    let decl = signature.global(name).expect("the function is declared");
    let body = decl.body.expect("the function has a body");
    let Some(Term::Pi(typed, _, _)) = store.term(decl.ty) else {
        panic!("the function has a function type");
    };
    let Some(Term::Lam(written, _)) = store.term(body) else {
        panic!("the function is a lambda");
    };
    for telescope in [typed, written] {
        let ty = store.telescope(telescope).expect("the binders")[number].ty;
        let first = u32::try_from(number - 1).expect("a small number");
        assert!(store.overwrite_shared(ty, Term::Var(Ix(first)), Origin::CHECKER));
    }
}

/// A definition `name` over `T` of the sort `sort` that captures `item: 0
/// T` in a lambda in its result type, with `extra` as its third binder.
fn capturing(name: &str, sort: &str, extra: &str) -> String {
    format!(
        "{name} = function (T: {sort}, item: ghost T, {extra})\n\
         \x20   -> {{ function (y: u64) -> T {{ item }} }} == {{ function (y: u64) -> T {{ item }} }} {{\n\
         \x20   .Reflexivity\n\
         }};\n"
    )
}

#[test]
fn a_value_of_a_type_variable_of_any_sort_is_captured_with_its_fact_only() {
    // `lang.md` 2.5: with `T: free Type`, `item: T` may be `(n: u64, seen:
    // In(v))` at a call, and so with `T: linear Type`.
    for sort in ["free Type", "linear Type", "tracked Type", "Type"] {
        let text = format!(
            "Keeps = ghost type (T: Type) {{ public Keeps(plain: Objective(T)) }};\n{}{}",
            capturing("known", sort, "plain: Objective(T)"),
            capturing("field", sort, "keeps: Keeps(T)"),
        );
        let names = ["known", "field"];
        let tag = sort.replace(['*', ' '], "");
        assert_eq!(
            kernel_says(&format!("kept-{tag}"), &text, &names, &|_, _, _| {}),
            Vec::new(),
            "{sort}"
        );
        let refused = kernel_says(
            &format!("taken-{tag}"),
            &text,
            &names,
            &|store, signature, find| {
                no_fact(store, signature, find("known"), 2);
                no_fact(store, signature, find("field"), 2);
            },
        );
        assert_eq!(
            refused,
            vec![
                ("known".to_string(), Why::Subjective),
                ("field".to_string(), Why::Subjective),
            ],
            "{sort}"
        );
    }
}

#[test]
fn a_type_that_holds_a_fact_of_a_thread_in_a_field_is_not_objective() {
    // `lang.md` 2.5, 3.8: the type is read through its fields, whatever its
    // class, so neither a pair with a number nor one with a token is
    // objective, and no fact in scope says otherwise of them.
    let text = "\
(View, In) = std.atomic;
public Tok = linear type { public Tok };
length_field_counts_items = function (v: View) -> Type { (n: u64, seen: In(v)) };
owned = function (v: View) -> Type { (t: Tok, x: In(v)) };
";
    assert_eq!(
        judged(
            text,
            &["length_field_counts_items", "owned"],
            objective::objective
        ),
        vec![false, false]
    );
    assert_eq!(
        judged(
            text,
            &["length_field_counts_items", "owned"],
            objective::captured
        ),
        vec![false, false]
    );
}

#[test]
fn a_declared_token_held_at_zero_counts_as_objective_in_a_capture_only() {
    // `lang.md` 2.5: a `Host` captured is held at `ghost`, no resource and no
    // fact. A hole of `Objective` (3.8) keeps refusing it, and an `In`
    // beside it is a fact all the same.
    let text = "\
(View, In) = std.atomic;
(Host) = std.effects;
length_field_counts_items = function () -> Type { (n: u64, host: Host(.Nil)) };
seen = function (v: View) -> Type { (host: Host(.Nil), seen: In(v)) };
";
    let names = ["length_field_counts_items", "seen"];
    assert_eq!(judged(text, &names, objective::captured), vec![true, false]);
    assert_eq!(
        judged(text, &names, objective::objective),
        vec![false, false]
    );
}

/// `rec`, a record of a number and of a declared token, held at `ghost`, is
/// captured in the type of the binder of a lambda. With `Fact(v)` in the
/// place of the number, the record is `(host: Host(.Nil), seen: Fact(v))`.
const TOKENED: &str = "\
(View, In) = std.atomic;
(Host) = std.effects;
Fact = function (v: View) -> ghost Type { v == v };
Real = function (v: View) -> ghost Type { In(v) };
kept = function (rec: ghost (n: u64, host: Host(.Nil)))
    -> { function (y: rec == rec) -> u64 { 0 } } == { function (y: rec == rec) -> u64 { 0 } } {
    .Reflexivity
};
faced = function (v: View, rec: ghost (host: Host(.Nil), seen: Fact(v)))
    -> { function (y: rec == rec) -> u64 { 0 } } == { function (y: rec == rec) -> u64 { 0 } } {
    .Reflexivity
};
";

/// Makes the body of the definition `from` the body of `to`.
fn same_body(store: &mut TermStore, signature: &Signature, from: GlobalId, to: GlobalId) {
    let body = |id: GlobalId| {
        signature
            .global(id)
            .and_then(|decl| decl.body)
            .expect("the definition has a body")
    };
    let given = store.term(body(to)).expect("the body");
    assert!(store.overwrite_shared(body(from), given, Origin::CHECKER));
}

#[test]
fn a_record_of_a_token_is_captured_and_one_with_a_fact_is_not() {
    // `lang.md` 2.5: the `Host` held at `ghost` counts as objective, and the
    // record is read through its fields: an `In` there is a fact.
    let names = ["kept", "faced"];
    assert_eq!(
        kernel_says("tokened", TOKENED, &names, &|_, _, _| {}),
        Vec::new()
    );
    let faced = kernel_says("faced", TOKENED, &names, &|store, signature, find| {
        same_body(store, signature, find("Fact"), find("Real"));
    });
    assert_eq!(faced, vec![("faced".to_string(), Why::Subjective)]);
}

/// The judgment `judge`, `Objective` or that of a capture, of the type each
/// of the functions `names` of `text` gives, under its binders.
fn judged(text: &str, names: &[&str], judge: Judge) -> Vec<bool> {
    let repo = lus_testkit::repo_root();
    let dir = std::env::temp_dir().join(format!(
        "lus-captures-judged-{}-{}",
        names.join("-"),
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("a directory");
    std::fs::write(dir.join("main.lus"), text).expect("the program");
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
        let ctx = run.ctx();
        let cx = ctx.cx();
        let mut kernel = Kernel::new(cx.store(), cx.signature(), run.check_info());
        names
            .iter()
            .map(|name| {
                let id = run
                    .definitions()
                    .iter()
                    .find(|defined| ctx.text_of(defined.name) == *name)
                    .map(|defined| defined.global)
                    .expect("the function");
                let decl = cx.signature().global(id).copied().expect("declared");
                let body = decl.body.expect("a body");
                let ty = eval(&mut kernel, &Env::new(), decl.ty).expect("a type");
                let ty = whnf(&mut kernel, &ty).expect("a type");
                let ValueKind::Pi(telescope, _, _) = ty.kind() else {
                    panic!("no function");
                };
                let (locals, vars) =
                    class::open_binders(&mut kernel, &Context::new(), telescope).expect("binders");
                let fun = eval(&mut kernel, &Env::new(), body).expect("a value");
                let given = lus_kernel::eval::apply(&mut kernel, &fun, vars, Origin::CHECKER)
                    .expect("applied");
                judge(&mut kernel, &locals, &given, &[]).expect("an answer")
            })
            .collect()
    });
    let _ = std::fs::remove_dir_all(&dir);
    answer
}

/// `seen` is a fact of the thread in scope around the lambda of `holed`,
/// and the hole of its body is decided from `small` alone.
const HOLED: &str = "\
(View, In) = std.atomic;
Below = function (n: u64) -> Type { function (y: u64) -> natural(n) < 5 };
holed = function (v: View, seen: In(v), n: u64, small: natural(n) < 4) -> Below(n) {
    function (y) { _ }
};
";

/// Makes the hole in the body of `holed` a function of `v` and `seen` too,
/// as a checker that abstracts every local of the site would give it, and
/// with `holds`, a hypothesis that names `seen`.
fn widened(store: &mut TermStore, signature: &Signature, holed: GlobalId, holds: bool) {
    let decl = signature.global(holed).expect("`holed` is declared");
    let body = decl.body.expect("`holed` has a body");
    let Some(Term::Lam(outer, _)) = store.term(body) else {
        panic!("`holed` is a lambda");
    };
    let site: Vec<Binder> = store.telescope(outer).expect("its binders")[..2].to_vec();
    let (app, under) = decided_under(store, signature, body, 0).expect("a decided hole");
    let Some(Term::App(head, args)) = store.term(app) else {
        unreachable!("the hole is applied");
    };
    let Some(Term::Decided(id)) = store.term(head) else {
        unreachable!("the head is the hole");
    };
    let data = store.decided(id).expect("the hole");
    let Some(Term::Pi(telescope, result, class)) = store.term(data.goal) else {
        panic!("the goal is a function of the locals");
    };
    // Binders put in front leave the indices of the ones after them as
    // they are.
    let mut binders = site;
    binders.extend_from_slice(store.telescope(telescope).expect("the locals"));
    let count = u32::try_from(binders.len()).expect("a few binders");
    let mut hypotheses = store.terms(data.hypotheses).to_vec();
    if holds {
        hypotheses.push(store.add(Term::Var(Ix(count - 2)), Origin::CHECKER));
    }
    let telescope = store.add_telescope(&binders);
    let goal = store.add(Term::Pi(telescope, result, class), Origin::CHECKER);
    let hypotheses = store.add_terms(&hypotheses);
    let id = store.add_decided(DecidedData {
        goal,
        hypotheses,
        certificate: data.certificate,
    });
    let head = store.add(Term::Decided(id), Origin::CHECKER);
    let mut given = vec![
        store.add(Term::Var(Ix(under - 1)), Origin::CHECKER),
        store.add(Term::Var(Ix(under - 2)), Origin::CHECKER),
    ];
    given.extend_from_slice(store.terms(args));
    let given = store.add_terms(&given);
    assert!(store.overwrite_shared(app, Term::App(head, given), Origin::CHECKER));
}

/// The first application of a decided hole met under `term`, and how many
/// binders of `term` it stands under, `under` counted already.
fn decided_under(
    store: &TermStore,
    signature: &Signature,
    term: TermId,
    under: u32,
) -> Option<(TermId, u32)> {
    let node = store.term(term)?;
    if let Term::App(head, _) = node
        && let Some(Term::Decided(_)) = store.term(head)
    {
        return Some((term, under));
    }
    lus_core::children::children(store, signature, node)
        .ok()?
        .into_iter()
        .find_map(|child| decided_under(store, signature, child.term, under + child.binders))
}

#[test]
fn a_hole_in_a_lambda_mentions_what_its_goal_and_its_hypotheses_mention() {
    // `lang.md` 2.5: a hole decided inside a lambda mentions what its goal
    // and the hypotheses it holds mention, and nothing else of the scope.
    let names = ["holed"];
    let unchanged = kernel_says("holed", HOLED, &names, &|_, _, _| {});
    assert_eq!(unchanged, Vec::new());
    let wide = kernel_says("wide", HOLED, &names, &|store, signature, find| {
        widened(store, signature, find("holed"), false);
    });
    assert_eq!(wide, Vec::new());
    let holding = kernel_says("holding", HOLED, &names, &|store, signature, find| {
        widened(store, signature, find("holed"), true);
    });
    assert_eq!(holding, vec![("holed".to_string(), Why::Subjective)]);
}

#[test]
fn a_hole_in_a_lambda_that_names_a_field_of_a_local_mentions_that_field() {
    // `lang.md` 2.5, 2.10: the goal of the hole names `pair.n`, a number,
    // and not `pair`, which holds an `In`. The checker reads the hole over
    // the whole of `pair` and reports LUS4028; the kernel is asked of the
    // core it wrote all the same.
    let text = "\
(View, In) = std.atomic;
Below = function (n: u64) -> Type { function (y: u64) -> natural(n) < 5 };
fielded = function (v: View, pair: (n: u64, seen: In(v)), small: natural(pair.n) < 4)
    -> Below(pair.n) {
    function (y) { _ }
};
";
    let names = ["fielded"];
    assert_eq!(
        kernel_says_past("fielded", text, &names, &|_, _, _| {}, &["LUS4028"]),
        Vec::new()
    );
}
