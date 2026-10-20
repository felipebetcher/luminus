//! Core terms the kernel must refuse, one for each rule it checks.
//!
//! Each test builds one program by hand that breaks exactly one rule, fills
//! the answers of the checker by hand, and asks the kernel. Next to it stands
//! the same program with the rule kept, which the kernel accepts, so that the
//! refusal is known to come from the one difference. The term that breaks the
//! rule stands at `HERE`, and the refusal has to name it.
//!
//! A wrong core never comes out of the elaborator on purpose, so these terms
//! are the only place the refusals are seen.

mod actions;
mod atomic;
mod cells;
mod constant;
mod ending;
#[allow(dead_code)]
mod fixture;
#[allow(dead_code)]
mod forms;
mod integers;
mod lengths;
mod levels;
mod marks;
mod matching;
mod memory;
mod operations;
mod positivity;
mod repeats;
mod root;
#[allow(dead_code)]
mod tokens;
mod typing;

use lus_core::check::CheckInfo;
use lus_core::signature::Signature;
use lus_core::store::TermStore;

#[test]
fn the_empty_program_passes() {
    let store = TermStore::new();
    let signature = Signature::new();
    let info = CheckInfo::default();
    let answer = lus_kernel::check_program(&store, &signature, &info, &[], &|_| false, &[]);
    assert_eq!(answer, Ok(()));
}

#[test]
fn the_fixture_alone_passes() {
    let fx = fixture::Fx::new();
    let info = fx.info();
    assert_eq!(fx.run(&info), Ok(()));
}
