//! A list given where an erased `Array(T, n)` is expected owes its length
//! (`lang.md` 2.10): the checker decides `Equal(length(list), n)` by 3.1 and
//! keeps the proof with the list, and the kernel reads no length off a list.
//! It checks the proof the list carries, and the pair is typed as the array
//! of the length that proof states. A list given bare is of length `n` only
//! when its length converts with `n` or a fact in scope states it.
//!
//! The checker refuses a list of another length first, so each refusal here
//! is a program it accepts, elaborated over a small library, with one change
//! made to its terms as a checker that was wrong would give them: the array
//! asks another length, the list carries the proof of the length of another
//! list, or it carries no proof. The kernel alone refuses `f`.

use lus_core::ids::{GlobalId, Ix, Origin, TermId};
use lus_core::library::Known;
use lus_core::signature::Signature;
use lus_core::store::TermStore;
use lus_core::term::{Form, Term};
use lus_elab::files::{Files, ReadError};
use lus_elab::{collect, load};
use lus_kernel::Why;
use lus_testkit::memory_files::{self, MemoryFiles};

/// The global of the program with that name.
pub(super) type Find<'a> = &'a dyn Fn(&str) -> GlobalId;

/// One change to the terms of the program.
pub(super) type Change<'a> = &'a (dyn Fn(&mut TermStore, &mut Signature, Find) + Sync);

/// The files of a test, in memory.
struct Memory {
    map: MemoryFiles,
}

impl Files for Memory {
    fn read(&self, path: &str) -> Result<String, ReadError> {
        match self.map.get(path) {
            Some(text) => Ok(text.to_string()),
            None => Err(ReadError::NotFound),
        }
    }

    fn identity(&self, path: &str) -> Option<String> {
        self.map.get(path)?;
        Some(memory_files::plain(path))
    }

    fn list(&self, dir: &str) -> Option<Vec<String>> {
        let dir = memory_files::plain(dir);
        let prefix = if dir.is_empty() {
            String::new()
        } else {
            format!("{dir}/")
        };
        let below: Vec<&str> = self
            .map
            .paths()
            .filter_map(|path| path.strip_prefix(prefix.as_str()))
            .collect();
        if below.is_empty() {
            return None;
        }
        let mut found: Vec<String> = below
            .into_iter()
            .filter(|rest| rest.ends_with(".lus"))
            .map(str::to_string)
            .collect();
        found.sort();
        Some(found)
    }
}

/// What the kernel refuses of `main.lus` holding `text` over the library
/// whose prelude is `prelude`, once `change` has rewritten its terms: each
/// definition by its name, with the reason. The elaborator and the passes
/// over the core accept the program as it is written.
fn kernel_says_over(files: &[(String, String)], change: Change) -> Vec<(String, Why)> {
    let map = MemoryFiles::with(files);
    let roots = lus_testkit::programs::memory_roots(files.iter().map(|(path, _)| path.as_str()));
    let inputs = vec!["main.lus".to_string()];
    lus_testkit::with_big_stack(|| {
        let mut session = load(&Memory { map }, &roots, &inputs);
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
        // The library is the one of the repository, so a node that `change`
        // rewrites may be one the library shares: only the definitions of
        // `main.lus` are asked.
        let main = session.module_by_name("main");
        let globals: Vec<GlobalId> = run
            .declared()
            .iter()
            .filter(|declared| Some(declared.module) == main)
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
            globals
                .iter()
                .copied()
                .find(|id| name_of(*id) == wanted)
                .unwrap_or_else(|| panic!("no `{wanted}` in the program"))
        };
        let mut store = cx.store().clone();
        let mut signature = cx.signature().clone();
        change(&mut store, &mut signature, &find);
        // `self` is the name of the value of a some-type (`lang.md` 2.3).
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
            .collect()
    })
}

/// [`kernel_says_over`] the prelude.
pub(super) fn kernel_says(text: &str, change: Change) -> Vec<(String, Why)> {
    kernel_says_over(
        &lus_testkit::programs::over(&lus_testkit::suite_dir!(), text),
        change,
    )
}

/// The nodes of the type and of the body of `f` that `wanted` picks, each
/// with the number of binders it stands under.
fn nodes_of_f(
    store: &TermStore,
    signature: &Signature,
    find: Find,
    wanted: fn(&TermStore, Term) -> bool,
) -> Vec<(TermId, u32)> {
    let decl = signature.global(find("f")).expect("`f` is declared");
    let mut found = Vec::new();
    let mut walk = vec![(decl.ty, 0u32)];
    walk.extend(decl.body().map(|body| (body, 0)));
    while let Some((term, depth)) = walk.pop() {
        let Some(node) = store.term(term) else {
            continue;
        };
        if wanted(store, node) {
            found.push((term, depth));
        }
        let children = lus_core::children::children(store, signature, node).unwrap_or_default();
        walk.extend(
            children
                .into_iter()
                .map(|child| (child.term, depth + child.binders)),
        );
    }
    found
}

/// The form of a list given for an array with the proof of its length.
fn sized(store: &TermStore, node: Term) -> Option<(TermId, TermId)> {
    match node {
        Term::Form(id) => match store.form(id)? {
            Form::Sized(list, proof) => Some((list, proof)),
            _ => None,
        },
        _ => None,
    }
}

/// Each array type `Array(T, n)` in the type and the body of `f` asks
/// `.Successor(n)` cells: one more than the list it is given holds.
fn one_more(store: &mut TermStore, signature: &mut Signature, find: Find) {
    let arrays = nodes_of_f(store, signature, find, |_, node| {
        matches!(node, Term::Array(..))
    });
    assert!(!arrays.is_empty(), "`f` names an array");
    let succ = signature
        .builtins()
        .ctor(Known::PreludeNaturalSuccessor)
        .expect("the prelude has `Natural`");
    for (array, _) in arrays {
        let Some(Term::Array(elem, length)) = store.term(array) else {
            unreachable!("an array");
        };
        let head = store.add(Term::own_ctor(succ), Origin::CHECKER);
        let args = store.add_terms(&[length]);
        let more = store.add(Term::App(head, args), Origin::CHECKER);
        assert!(store.overwrite_shared(array, Term::Array(elem, more), Origin::CHECKER));
    }
}

/// Each array type `Array(T, .Successor(n))` in the type and the body of `f`
/// asks `n` cells.
fn one_less(store: &mut TermStore, signature: &mut Signature, find: Find) {
    let arrays = nodes_of_f(store, signature, find, |_, node| {
        matches!(node, Term::Array(..))
    });
    assert!(!arrays.is_empty(), "`f` names an array");
    // Two places that hold an equal array the checker made hold one node,
    // which is made one less once.
    let mut done: Vec<TermId> = Vec::new();
    for (array, _) in arrays {
        if done.contains(&array) {
            continue;
        }
        done.push(array);
        let Some(Term::Array(elem, length)) = store.term(array) else {
            unreachable!("an array");
        };
        let Some(Term::App(_, args)) = store.term(length) else {
            panic!("the length is a `.Successor`");
        };
        let [less] = store.terms(args) else {
            panic!("`.Successor` takes one argument");
        };
        let less = *less;
        assert!(store.overwrite_shared(array, Term::Array(elem, less), Origin::CHECKER));
    }
}

/// Each list `f` gives for an array carries the binder of `f` at `level`
/// for the proof of its length, in place of the proof the checker decided.
fn proof_swapped(store: &mut TermStore, signature: &Signature, find: Find, level: u32) {
    let given = nodes_of_f(store, signature, find, |store, node| {
        sized(store, node).is_some()
    });
    assert!(!given.is_empty(), "`f` gives a list for an array");
    for (term, depth) in given {
        let Some((list, _)) = store.term(term).and_then(|node| sized(store, node)) else {
            unreachable!("a list with its proof");
        };
        let other = store.add(Term::Var(Ix(depth - 1 - level)), Origin::CHECKER);
        let form = store.add_form(Form::Sized(list, other));
        assert!(store.overwrite_shared(term, Term::Form(form), Origin::CHECKER));
    }
}

/// Each list `f` gives for an array is given bare, with no proof of its
/// length.
fn given_bare(store: &mut TermStore, signature: &Signature, find: Find) {
    let given = nodes_of_f(store, signature, find, |store, node| {
        sized(store, node).is_some()
    });
    assert!(!given.is_empty(), "`f` gives a list for an array");
    for (term, _) in given {
        let Some((list, _)) = store.term(term).and_then(|node| sized(store, node)) else {
            unreachable!("a list with its proof");
        };
        let node = store.term(list).expect("the list");
        assert!(store.overwrite_shared(term, node, Origin::CHECKER));
    }
}

/// The level of `whole: length(cells) == n` among the binders of `f`.
const WHOLE: u32 = 3;

/// What the kernel says of the list given bare, with no proof of its length.
#[derive(Clone, Copy)]
enum Bare {
    /// The length converts with the one asked, or a fact in scope states
    /// it: the bare list is the array.
    Kept,
    /// The length is read by an equation of the prelude: the kernel reads
    /// no length off a list, so the bare list is no value of the array.
    Refused,
}

/// The kernel accepts the program over `prelude` as the checker wrote it.
/// It refuses `f` once the array asks one cell more than the list holds,
/// and once the list carries `whole`, the proof of the length of `cells`,
/// another list. Given bare, the list is as `bare` says.
#[track_caller]
fn owes_its_length_over(files: &[(String, String)], bare: Bare) {
    assert_eq!(kernel_says_over(files, &|_, _, _| {}), Vec::new());
    let refused = vec![("f".to_string(), Why::Mismatch)];
    assert_eq!(kernel_says_over(files, &one_more), refused);
    let swapped = kernel_says_over(files, &|store, signature, find| {
        proof_swapped(store, signature, find, WHOLE);
    });
    assert_eq!(swapped, refused);
    let given = kernel_says_over(files, &|store, signature, find| {
        given_bare(store, signature, find);
    });
    match bare {
        Bare::Kept => assert_eq!(given, Vec::new()),
        Bare::Refused => assert_eq!(given, refused),
    }
}

/// [`owes_its_length_over`] the prelude.
#[track_caller]
fn owes_its_length(text: &str, bare: Bare) {
    owes_its_length_over(
        &lus_testkit::programs::over(&lus_testkit::suite_dir!(), text),
        bare,
    );
}

#[test]
fn an_empty_list_carries_the_proof_of_its_own_length_and_of_no_other_equation() {
    // `lang.md` 2.10: `.Nil` given for `a: ghost Array(T, n)` carries a proof
    // of `Equal(length(.Nil), n)`. `zero` proves `Equal(n, 0)`, the same fact
    // with its sides swapped, and it is no proof of that length. Bare,
    // `.Nil` is `0` long by computation, and `zero` decides it `n`.
    let text = &lus_testkit::program!(
        "an_empty_list_carries_the_proof_of_its_own_length_and_of_no_other_equation"
    );
    assert_eq!(kernel_says(text, &|_, _, _| {}), Vec::new());
    let swapped = kernel_says(text, &|store, signature, find| {
        proof_swapped(store, signature, find, 2);
    });
    assert_eq!(swapped, vec![("f".to_string(), Why::Mismatch)]);
    let given = kernel_says(text, &|store, signature, find| {
        given_bare(store, signature, find);
    });
    assert_eq!(given, Vec::new());
}

#[test]
fn a_list_written_out_onto_a_list_is_one_longer_for_each_item() {
    // `lang.md` 2.10: `length` computes through `.Prepend`, so the bare list is
    // `.Successor(.Successor(length(cells)))` long, and `whole` decides it.
    let text = &lus_testkit::program!("a_list_written_out_onto_a_list_is_one_longer_for_each_item");
    owes_its_length(text, Bare::Kept);
}

#[test]
fn an_append_is_as_long_as_its_two_lists() {
    // `lang.md` 2.10: the sum of the two lengths, by `length_of_append_is_sum_of_lengths`.
    owes_its_length(
        &lus_testkit::program!("an_append_is_as_long_as_its_two_lists"),
        Bare::Refused,
    );
}

#[test]
fn a_repeat_is_as_long_as_its_count() {
    // `lang.md` 2.10: `[e; k]` is `k` long, by `length_of_replicate_is_count`.
    owes_its_length(
        &lus_testkit::program!("a_repeat_is_as_long_as_its_count"),
        Bare::Refused,
    );
}

#[test]
fn a_take_that_fits_is_as_long_as_its_count() {
    // `lang.md` 2.10: a `take` whose count is at most the length it takes
    // from is as long as its count.
    owes_its_length(
        &lus_testkit::program!("a_take_that_fits_is_as_long_as_its_count"),
        Bare::Refused,
    );
}

#[test]
fn a_drop_is_as_long_as_what_is_left_and_truncates() {
    // `lang.md` 2.10: `drop(k, c)` is `truncated_difference(length(c), k)` long, and with
    // `k` at most `n`, what is left and `k` make `n`.
    owes_its_length(
        &lus_testkit::program!("a_drop_is_as_long_as_what_is_left_and_truncates"),
        Bare::Refused,
    );
    owes_its_length(
        &lus_testkit::program!("a_drop_is_as_long_as_what_is_left_and_truncates_2"),
        Bare::Refused,
    );
}

#[test]
fn an_update_is_as_long_as_the_list_it_changes() {
    // `lang.md` 2.10: by `update_keeps_length`.
    owes_its_length(
        &lus_testkit::program!("an_update_is_as_long_as_the_list_it_changes"),
        Bare::Refused,
    );
}

#[test]
fn the_contents_of_a_list_with_one_item_set_are_as_long_as_the_list() {
    // `lang.md` 2.10: by `contents_keep_length`, and `set_nth` keeps the length.
    // `whole` states the length of `items` here.
    owes_its_length(
        &lus_testkit::program!("the_contents_of_a_list_with_one_item_set_are_as_long_as_the_list"),
        Bare::Refused,
    );
}

#[test]
fn a_range_of_an_array_is_a_take_of_a_drop() {
    // `lang.md` 2.10: what is left after `from` holds `count` cells, by the
    // order.
    owes_its_length(
        &lus_testkit::program!("a_range_of_an_array_is_a_take_of_a_drop"),
        Bare::Refused,
    );
}

#[test]
fn an_array_mended_with_a_range_changed_keeps_its_length() {
    // `lang.md` 2.10: `from`, `count` and what is left make `n`.
    owes_its_length(
        &lus_testkit::program!("an_array_mended_with_a_range_changed_keeps_its_length"),
        Bare::Refused,
    );
}

#[test]
fn a_list_a_function_the_checker_does_not_know_gives_has_no_length_but_by_a_fact() {
    // `lang.md` 2.10: `shuffle(cells)` is an atom, and `same` states its
    // length. Bare, the list is as long as that fact says.
    let text = &lus_testkit::program!(
        "a_list_a_function_the_checker_does_not_know_gives_has_no_length_but_by_a_fact"
    );
    owes_its_length(text, Bare::Kept);
}

#[test]
fn a_length_is_read_by_an_equation_only_by_the_checker() {
    // `lang.md` 2.10, 3.1: the checker reads the length of an `append` by
    // `length_of_append_is_sum_of_lengths` and keeps the proof with the list. Who checks it
    // reads no length off a list: given bare, the list is refused, though
    // the prelude states that equation.
    owes_its_length(
        &lus_testkit::program!("a_length_is_read_by_an_equation_only_by_the_checker"),
        Bare::Refused,
    );
}

#[test]
fn a_declared_equation_of_a_length_is_trusted_alike_by_both_checkers() {
    // `update_keeps_length` here says that an update is one longer than its list.
    // It is declared, so it is an assumption (`lang.md` 3): the kernel
    // checks the proof the list carries against that statement (2.10), and
    // not against the body of `update`.
    let files = lus_testkit::program_files!(
        "a_declared_equation_of_a_length_is_trusted_alike_by_both_checkers"
    );
    owes_its_length_over(&files, Bare::Refused);
    // By that equation the update is not as long as its list.
    assert_eq!(
        kernel_says_over(&files, &one_less),
        vec![("f".to_string(), Why::Mismatch)]
    );
}
