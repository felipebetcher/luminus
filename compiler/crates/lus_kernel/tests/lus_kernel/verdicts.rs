//! Verdicts kept from one check and taken by another: a program checked
//! once gives what it accepted, and the same program checked again with
//! those verdicts offered takes every one of them, gives the same answer at
//! the end, and checks nothing again.

use lus_core::ids::{
    CtorId, DecidedId, FixId, GlobalId, LetId, LevelId, MatchId, Relocate, TelescopeId, TermId,
    TypeConId,
};
use lus_elab::{DiskFiles, collect, load};
use lus_kernel::{Offered, check_program_offered};

/// A program of its own over the library of the repository: a type, a
/// function that takes it apart, and one that calls it.
const BIT: &str = "\
pub Bit = * type { pub off, pub on };
pub flip = function (b: Bit) -> Bit {
    match b {
        .off { .on }
        .on { .off }
    }
};
pub one = function (b: Bit) -> Bit { flip(b) };
";

/// The map of the same run: each id stands for itself.
struct Same;

impl Relocate for Same {
    fn global(&mut self, id: GlobalId) -> Option<GlobalId> {
        Some(id)
    }
    fn type_con(&mut self, id: TypeConId) -> Option<TypeConId> {
        Some(id)
    }
    fn ctor(&mut self, id: CtorId) -> Option<CtorId> {
        Some(id)
    }
    fn level(&mut self, id: LevelId) -> Option<LevelId> {
        Some(id)
    }
    fn term(&mut self, id: TermId) -> Option<TermId> {
        Some(id)
    }
    fn telescope(&mut self, id: TelescopeId) -> Option<TelescopeId> {
        Some(id)
    }
    fn let_id(&mut self, id: LetId) -> Option<LetId> {
        Some(id)
    }
    fn match_id(&mut self, id: MatchId) -> Option<MatchId> {
        Some(id)
    }
    fn fix(&mut self, id: FixId) -> Option<FixId> {
        Some(id)
    }
    fn decided(&mut self, id: DecidedId) -> Option<DecidedId> {
        Some(id)
    }
}

/// A map that moves no global: no verdict can be written through it.
struct Nowhere;

impl Relocate for Nowhere {
    fn global(&mut self, _: GlobalId) -> Option<GlobalId> {
        None
    }
    fn type_con(&mut self, id: TypeConId) -> Option<TypeConId> {
        Some(id)
    }
    fn ctor(&mut self, id: CtorId) -> Option<CtorId> {
        Some(id)
    }
    fn level(&mut self, id: LevelId) -> Option<LevelId> {
        Some(id)
    }
    fn term(&mut self, id: TermId) -> Option<TermId> {
        Some(id)
    }
    fn telescope(&mut self, id: TelescopeId) -> Option<TelescopeId> {
        Some(id)
    }
    fn let_id(&mut self, id: LetId) -> Option<LetId> {
        Some(id)
    }
    fn match_id(&mut self, id: MatchId) -> Option<MatchId> {
        Some(id)
    }
    fn fix(&mut self, id: FixId) -> Option<FixId> {
        Some(id)
    }
    fn decided(&mut self, id: DecidedId) -> Option<DecidedId> {
        Some(id)
    }
}

#[test]
fn verdicts_kept_and_offered_back_are_all_taken_with_the_same_answer() {
    let repo = lus_testkit::repo_root();
    let dir = std::env::temp_dir().join(format!("lus-verdicts-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    if let Err(error) = std::fs::create_dir_all(&dir) {
        panic!("cannot make {}: {error}", dir.display());
    }
    let file = dir.join("main.lus");
    if let Err(error) = std::fs::write(&file, BIT) {
        panic!("cannot write {}: {error}", file.display());
    }
    let roots = vec![(
        "std".to_string(),
        repo.join("std").to_string_lossy().into_owned(),
    )];
    let inputs = vec![dir.to_string_lossy().into_owned()];
    lus_testkit::with_big_stack(|| {
        let mut session = load(&DiskFiles, &roots, &inputs);
        collect(&mut session);
        let mut run = lus_elab::elaborate(&session);
        let mut said = session.diagnostics().to_vec();
        said.extend(run.diagnostics().iter().cloned());
        said.extend(lus_elab::passes::run(&mut run));
        assert!(said.is_empty(), "{said:?}");
        let globals: Vec<GlobalId> = run
            .declared()
            .iter()
            .flat_map(|declared| (declared.globals.0..declared.globals.1).map(GlobalId::new))
            .collect();
        let ctx = run.ctx();
        let cx = ctx.cx();
        let some_value = |name| ctx.text_of(name) == "self";
        let check = |offered: Vec<Offered>| {
            check_program_offered(
                cx.store(),
                cx.signature(),
                run.check_info(),
                &globals,
                &some_value,
                &[],
                offered,
            )
        };
        let (first, accepted) = check(Vec::new());
        assert_eq!(first, Ok(()));
        let plain = lus_kernel::check_program(
            cx.store(),
            cx.signature(),
            run.check_info(),
            &globals,
            &some_value,
            &[],
        );
        assert_eq!(first, plain);
        assert!(!accepted.is_empty());
        // Every global is in one verdict at most.
        let mut covered: Vec<GlobalId> = accepted
            .iter()
            .flat_map(|accepted| accepted.globals.iter().copied())
            .collect();
        let count = covered.len();
        covered.sort();
        covered.dedup();
        assert_eq!(covered.len(), count);
        // A verdict notes what it read: each reads its own declaration.
        for verdict in &accepted {
            for id in &verdict.globals {
                assert!(
                    verdict
                        .reads
                        .contains(&lus_core::read_set::Read::Decl(*id)),
                    "{id:?}"
                );
            }
        }
        let kept = accepted.len();
        let offered: Vec<Offered> = accepted
            .into_iter()
            .filter_map(|accepted| {
                let payload = (accepted.payload)(&mut Same as &mut dyn Relocate)?;
                Some(Offered {
                    globals: accepted.globals,
                    payload,
                    relocate: Box::new(Same),
                })
            })
            .collect();
        // Every verdict is written through the map of the same run.
        assert_eq!(offered.len(), kept);
        let (again, left) = check(offered);
        assert_eq!(again, first);
        // Each verdict was taken, so nothing was checked again.
        assert!(left.is_empty(), "{} checked again", left.len());
    });
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_verdict_that_names_a_global_that_does_not_move_is_not_written() {
    let repo = lus_testkit::repo_root();
    let dir = std::env::temp_dir().join(format!("lus-verdicts-nowhere-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    if let Err(error) = std::fs::create_dir_all(&dir) {
        panic!("cannot make {}: {error}", dir.display());
    }
    let file = dir.join("main.lus");
    if let Err(error) = std::fs::write(&file, BIT) {
        panic!("cannot write {}: {error}", file.display());
    }
    let roots = vec![(
        "std".to_string(),
        repo.join("std").to_string_lossy().into_owned(),
    )];
    let inputs = vec![dir.to_string_lossy().into_owned()];
    lus_testkit::with_big_stack(|| {
        let mut session = load(&DiskFiles, &roots, &inputs);
        collect(&mut session);
        let mut run = lus_elab::elaborate(&session);
        let _ = lus_elab::passes::run(&mut run);
        let globals: Vec<GlobalId> = run
            .declared()
            .iter()
            .flat_map(|declared| (declared.globals.0..declared.globals.1).map(GlobalId::new))
            .collect();
        let ctx = run.ctx();
        let cx = ctx.cx();
        let some_value = |name| ctx.text_of(name) == "self";
        let (_, accepted) = check_program_offered(
            cx.store(),
            cx.signature(),
            run.check_info(),
            &globals,
            &some_value,
            &[],
            Vec::new(),
        );
        for verdict in accepted {
            assert_eq!((verdict.payload)(&mut Nowhere as &mut dyn Relocate), None);
        }
    });
    let _ = std::fs::remove_dir_all(&dir);
}
