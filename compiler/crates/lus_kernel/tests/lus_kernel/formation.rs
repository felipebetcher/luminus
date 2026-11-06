//! The judgments that look at the formation of a type, on programs written
//! as source over the library of the repository: `depth` (`lang.md` 3.6),
//! `Splits` (3.7), `Objective` (3.8), and whether a value holds a code
//! address (2.5, rule 6 of 1.3). A `type` that holds itself at other
//! parameters is read again there, and is `Self` only at all the same
//! parameters.

use lus_core::ids::{Lvl, Origin};
use lus_elab::{DiskFiles, collect, load};
use lus_kernel::class::{holds_code, open_binders};
use lus_kernel::eval::{apply, eval, whnf};
use lus_kernel::typing::Context;
use lus_kernel::value::{Env, Value, ValueKind};
use lus_kernel::{Kernel, Refusal, Why, depth, formation, forms, objective};

/// Elaborates `text` over the library of the repository, which the
/// elaborator and the passes over the core accept, and gives `ask` a kernel
/// over it with the definition `probe` opened: its parameters are the
/// locals, and the type it gives is the type asked about.
fn probing<T>(
    name: &str,
    text: &str,
    ask: impl FnOnce(&mut Kernel, &Context, &Value) -> T + Send,
) -> T
where
    T: Send,
{
    let repo = lus_testkit::repo_root();
    let dir = std::env::temp_dir().join(format!("lus-formation-{name}-{}", std::process::id()));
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
        let ctx = run.ctx();
        let cx = ctx.cx();
        let Some(probe) = run
            .definitions()
            .iter()
            .find(|defined| ctx.text_of(defined.name) == "probe")
            .map(|defined| defined.global)
        else {
            panic!("no `probe` in the program");
        };
        let mut kernel = Kernel::new(cx.store(), cx.signature(), run.check_info());
        let opened = (|| -> Result<(Context, Value), Refusal> {
            let Some(decl) = cx.signature().global(probe).copied() else {
                panic!("`probe` is not declared");
            };
            let Some(body) = decl.body() else {
                panic!("`probe` has no body");
            };
            let ty = eval(&mut kernel, &Env::new(), decl.ty)?;
            let ty = whnf(&mut kernel, &ty)?;
            let ValueKind::Pi(telescope, _, _) = ty.kind() else {
                panic!("`probe` is no function");
            };
            let (locals, vars) = open_binders(&mut kernel, &Context::new(), telescope)?;
            let fun = eval(&mut kernel, &Env::new(), body)?;
            Ok((locals, apply(&mut kernel, &fun, vars, Origin::CHECKER)?))
        })();
        let (locals, ty) = opened.unwrap_or_else(|refusal| panic!("{refusal:?}"));
        ask(&mut kernel, &locals, &ty)
    });
    let _ = std::fs::remove_dir_all(&dir);
    answer
}

/// The answer of `Objective` on the type `probe` gives in `text`.
fn objective(name: &str, text: &str) -> Result<bool, Why> {
    probing(name, text, |kernel, cx, ty| {
        objective::objective(kernel, cx, ty, &[]).map_err(|refusal| refusal.why)
    })
}

/// The answer of `Splits` on the type `probe` gives in `text`.
fn splits(name: &str, text: &str) -> Result<bool, Why> {
    probing(name, text, |kernel, cx, ty| {
        forms::splits(kernel, cx, ty, &[]).map_err(|refusal| refusal.why)
    })
}

/// The answer of `Splits` on the type `probe` gives in `text`, with the
/// types of its parameters as the facts the hole reads.
fn splits_by_facts(name: &str, text: &str) -> Result<bool, Why> {
    probing(name, text, |kernel, cx, ty| {
        let facts: Vec<Value> = (0..cx.depth().0)
            .filter_map(|lvl| cx.at_level(Lvl(lvl)).map(|local| local.ty.clone()))
            .collect();
        forms::splits(kernel, cx, ty, &facts).map_err(|refusal| refusal.why)
    })
}

/// The answer of `NoMask` on the type `probe` gives in `text`.
fn no_mask(name: &str, text: &str) -> Result<bool, Why> {
    probing(name, text, |kernel, cx, ty| {
        formation::no_mask(kernel, cx, ty, &[]).map_err(|refusal| refusal.why)
    })
}

/// Whether a value of the type `probe` gives in `text` holds a code
/// address.
fn code(name: &str, text: &str) -> Result<bool, Why> {
    probing(name, text, |kernel, cx, ty| {
        holds_code(kernel, cx, ty).map_err(|refusal| refusal.why)
    })
}

/// The bounds of a `Mask` the type `probe` gives in `text` reaches, each a
/// number, in order.
fn reached(name: &str, text: &str) -> Result<Vec<u64>, Why> {
    let bounds = reached_or_atoms(name, text)?;
    Ok(bounds
        .into_iter()
        .map(|bound| bound.unwrap_or_else(|| panic!("a bound that is no number")))
        .collect())
}

/// The bounds the type `probe` gives in `text` reaches, in order: a number,
/// or `None` for an atom of 3.1.
fn reached_or_atoms(name: &str, text: &str) -> Result<Vec<Option<u64>>, Why> {
    probing(name, text, |kernel, cx, ty| {
        let bounds = depth::reaches(kernel, cx, ty, &[]).map_err(|refusal| refusal.why)?;
        let mut numbers = Vec::new();
        for (_, bound) in bounds {
            let bound = whnf(kernel, &bound).map_err(|refusal| refusal.why)?;
            numbers.push(match bound.kind() {
                ValueKind::Nat(number) => Some(u64::try_from(number).unwrap_or(u64::MAX)),
                _ => None,
            });
        }
        Ok(numbers)
    })
}

#[test]
fn objective_reads_a_type_that_holds_itself_at_other_parameters_there() {
    // `Loop(.No)` holds `Loop(.Yes)`, which holds a `Host`: it is no
    // `Self` (`lang.md` 3.7, 3.8).
    let text = &lus_testkit::program!(
        "objective_reads_a_type_that_holds_itself_at_other_parameters_there"
    );
    assert_eq!(objective("objective-host", text), Ok(false));
    // With a `Unit` there, `Loop(.Yes)` holds `Loop(.No)` again: that one
    // is `Self`, and adds nothing.
    let text = &lus_testkit::program!(
        "objective_reads_a_type_that_holds_itself_at_other_parameters_there_2"
    );
    assert_eq!(objective("objective-unit", text), Ok(true));
}

#[test]
fn splits_reads_a_type_that_holds_itself_at_other_parameters_there() {
    let text =
        &lus_testkit::program!("splits_reads_a_type_that_holds_itself_at_other_parameters_there");
    assert_eq!(splits("splits-host", text), Ok(false));
    let text =
        &lus_testkit::program!("splits_reads_a_type_that_holds_itself_at_other_parameters_there_2");
    assert_eq!(splits("splits-unit", text), Ok(true));
}

#[test]
fn a_type_holds_a_code_address_through_itself_at_other_parameters() {
    // `Loop(.No)` holds a `Unit`, and through `Loop(.Yes)` a function that
    // runs: a code address (`lang.md` 2.5, rule 6 of 1.3).
    let text =
        &lus_testkit::program!("a_type_holds_a_code_address_through_itself_at_other_parameters");
    assert_eq!(code("code-function", text), Ok(true));
    let text =
        &lus_testkit::program!("a_type_holds_a_code_address_through_itself_at_other_parameters_2");
    assert_eq!(code("code-unit", text), Ok(false));
}

#[test]
fn a_match_met_again_is_read_again_at_what_it_takes_apart() {
    // `Swap(.Successor(.Zero), Unit)` is `Host`. The `match` of `Swap(n, Unit)`
    // meets itself again at `Swap(k, Host)`, which is no `Self`.
    let text = &lus_testkit::program!("a_match_met_again_is_read_again_at_what_it_takes_apart");
    assert_eq!(objective("match-again", text), Ok(false));
    assert_eq!(splits("match-again-splits", text), Ok(false));
}

#[test]
fn a_match_that_does_not_reduce_splits_when_each_branch_does() {
    // `lang.md` 3.7.
    let text = &lus_testkit::program!("a_match_that_does_not_reduce_splits_when_each_branch_does");
    assert_eq!(splits("match-units", text), Ok(true));
    let text =
        &lus_testkit::program!("a_match_that_does_not_reduce_splits_when_each_branch_does_2");
    assert_eq!(splits("match-host", text), Ok(false));
}

#[test]
fn a_stake_a_device_and_a_seen_have_a_part_and_split() {
    // `lang.md` 3.7: each has a part, and a `Host` has none.
    let parted = &lus_testkit::program!("a_stake_a_device_and_a_seen_have_a_part_and_split");
    assert_eq!(splits("parted", parted), Ok(true));
    let host = &lus_testkit::program!("a_stake_a_device_and_a_seen_have_a_part_and_split_2");
    assert_eq!(splits("parted-host", host), Ok(false));
}

#[test]
fn a_device_is_objective_and_a_host_is_not() {
    // `lang.md` 3.8: a `Device` is a `type` with no field, and a `Host` is a
    // declared type of class `tracked`.
    let device = &lus_testkit::program!("a_device_is_objective_and_a_host_is_not");
    assert_eq!(objective("device", device), Ok(true));
    let host = &lus_testkit::program!("a_device_is_objective_and_a_host_is_not_2");
    assert_eq!(objective("device-host", host), Ok(false));
}

#[test]
fn depth_reads_a_mask_at_a_level_as_the_level_and_one_at_the_top_as_an_atom() {
    // `lang.md` 3.6: `.At(b)` reaches `b`. `.Top` is above every level and
    // no number is, so the `Mask` reaches `depth` of itself, and so does one
    // whose bound is not computed.
    let text = &lus_testkit::program!(
        "depth_reads_a_mask_at_a_level_as_the_level_and_one_at_the_top_as_an_atom"
    );
    assert_eq!(
        reached_or_atoms("depth-top", text),
        Ok(vec![Some(3), None, Some(3), None])
    );
    let text = &lus_testkit::program!(
        "depth_reads_a_mask_at_a_level_as_the_level_and_one_at_the_top_as_an_atom_2"
    );
    assert_eq!(reached_or_atoms("depth-bound", text), Ok(vec![None, None]));
}

#[test]
fn depth_reads_a_type_that_holds_itself_at_other_parameters_there() {
    // `lang.md` 3.6: `Far(3)` reaches 3 and then 9, and `Far(9)` met
    // again is `Self`.
    assert_eq!(
        reached(
            "far",
            &lus_testkit::program!(
                "depth_reads_a_type_that_holds_itself_at_other_parameters_there"
            )
        ),
        Ok(vec![3, 9])
    );
}

#[test]
fn a_reach_that_does_not_end_stops_at_the_limit_of_the_kernel() {
    // `Far(3)` holds `Far(4)`, which holds `Far(5)`, and no two are the
    // same: the walk is refused, never taken as done (`lang.md` 3.6).
    assert_eq!(
        reached(
            "far-on",
            &lus_testkit::program!("a_reach_that_does_not_end_stops_at_the_limit_of_the_kernel")
        ),
        Err(Why::Limit)
    );
}

#[test]
fn a_type_whose_arguments_grow_at_each_level_is_never_found_clear() {
    // `lang.md` 3.6, 3.7, 3.8, 4.8: a reach that does not end stops at a
    // limit of the compiler, and the hole is not decided (LUS9002). Each
    // judgment that reads the fields refuses, and none says yes.
    // `Grow(n)` holds a `Grow` at `.Successor(n)`, and `Wide(T)` a `Wide` at
    // a pair of `T`: each holds itself at a bigger argument at each level, so
    // no instance met again is `Self`. Every other field is clear. `probe`
    // is `Grow(n)` in the program `_grow`, and `Wide(Unit)` in `_wide`.
    for tag in ["grow", "wide"] {
        let text = lus_testkit::program!(&format!(
            "a_type_whose_arguments_grow_at_each_level_is_never_found_clear_{tag}"
        ));
        assert_eq!(
            objective(&format!("{tag}-objective"), &text),
            Err(Why::Limit),
            "{tag}"
        );
        assert_eq!(
            splits(&format!("{tag}-splits"), &text),
            Err(Why::Limit),
            "{tag}"
        );
        assert_eq!(
            no_mask(&format!("{tag}-mask"), &text),
            Err(Why::Limit),
            "{tag}"
        );
        assert_eq!(
            reached(&format!("{tag}-depth"), &text),
            Err(Why::Limit),
            "{tag}"
        );
    }
    // A value of `Data` is in the program, so whether it holds a code
    // address reads its fields.
    let text =
        &lus_testkit::program!("a_type_whose_arguments_grow_at_each_level_is_never_found_clear");
    assert_eq!(code("data-code", text), Err(Why::Limit));
    // Nor has it a layout, so it is never found to have no size (3.3,
    // section 5: a record that holds itself has none).
    let sized = probing("data-size", text, |kernel, cx, ty| {
        lus_kernel::size::no_byte(kernel, cx, ty).map_err(|refusal| refusal.why)
    });
    assert_eq!(sized, Ok(false));
}

#[test]
fn no_mask_meets_a_mask_and_an_opened_at_any_depth() {
    // `lang.md` 4.8: the walk of 3.6, every field read, erased ones too.
    for name in ["mask", "top", "opened", "array"] {
        assert_eq!(
            no_mask(
                name,
                &lus_testkit::program!(&format!(
                    "no_mask_meets_a_mask_and_an_opened_at_any_depth_{name}"
                ))
            ),
            Ok(false),
            "{name}"
        );
    }
}

#[test]
fn no_mask_reads_no_function_type_no_side_of_a_trade_and_no_invariant() {
    for name in ["plain", "function", "trade", "invariant"] {
        assert_eq!(
            no_mask(
                name,
                &lus_testkit::program!(&format!(
                    "no_mask_reads_no_function_type_no_side_of_a_trade_and_no_invariant_{name}"
                ))
            ),
            Ok(true),
            "{name}"
        );
    }
}

#[test]
fn a_family_of_facts_says_its_judgment_only_of_its_own_instances() {
    // `lang.md` 3: the result of `each` matched against the part finds `n`.
    let found = splits_by_facts(
        "family-own",
        &lus_testkit::program!("a_family_of_facts_says_its_judgment_only_of_its_own_instances"),
    );
    assert_eq!(found, Ok(true));
    let found = splits_by_facts(
        "family-other",
        &lus_testkit::program!("a_family_of_facts_says_its_judgment_only_of_its_own_instances_2"),
    );
    assert_eq!(found, Ok(false));
}
