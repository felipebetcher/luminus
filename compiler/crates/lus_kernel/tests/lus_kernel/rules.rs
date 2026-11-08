//! Rules of computation (`lang.md` 1.5). A rule computes only in a
//! definition declared after its lemma, and a lemma that reaches a global
//! declared after it states no rule: through such a global its proof could
//! rest on the rule it proves.
//!
//! The checker refuses such a lemma first, so the program here is one it
//! accepts, with the proof of the lemma changed in its terms as a checker
//! that was wrong would give it.

use lus_term::signature::Signature;
use lus_term::store::TermStore;
use lus_term::term::Term;

use super::lengths_given::{Find, kernel_says};

/// `l` proves the rule `e(n)` to `0` by `given`, an external; `m` is proved
/// by the rule, and `d` by `m`.
const PROGRAM: &str = "
external e: function (n: Natural) -> Natural;
external given: function (n: Natural) -> e(n) == 0;
l = function (n: Natural) -> Computes(e(n), 0) { given(n) };
m = function (n: Natural) -> e(n) == 0 { .Reflexivity };
d = function (n: Natural) -> e(n) == 0 { m(n) };
";

/// The proof of `l` calls `d` in place of `given`.
fn proved_by_d(store: &mut TermStore, signature: &mut Signature, find: Find) {
    let (l, given, d) = (find("l"), find("given"), find("d"));
    let body = signature
        .global(l)
        .and_then(|decl| decl.body())
        .expect("`l` has a body");
    let mut walk = vec![body];
    let mut changed = false;
    while let Some(term) = walk.pop() {
        let Some(node) = store.term(term) else {
            continue;
        };
        if let Term::Global(id, written) = node
            && id == given
        {
            let origin = store.origin(term).expect("a node has a place");
            assert!(store.overwrite_shared(term, Term::Global(d, written), origin));
            changed = true;
        }
        let children = lus_term::children::children(store, signature, node).unwrap_or_default();
        walk.extend(children.into_iter().map(|child| child.term));
    }
    assert!(changed, "`l` calls `given`");
}

#[test]
fn a_lemma_whose_proof_reaches_a_later_global_states_no_rule() {
    // As written, `l` is a rule and `m` holds by it.
    assert_eq!(kernel_says(PROGRAM, &|_, _, _| {}), Vec::new());
    // Proved by `d`, which rests on `m`, which rests on the rule, `l` would
    // prove `e(n) == 0` from itself. It states no rule, so `m` is refused.
    let said = kernel_says(PROGRAM, &proved_by_d);
    assert!(
        said.iter().any(|(name, _)| name == "m"),
        "the kernel should refuse `m`, and said {said:?}"
    );
}
