//! The answers a right checker writes that a test building core terms by
//! hand does not: the positions each recursion decreases on (`compiler.md`
//! 3.4), found by the checker's own pass, `lus_core::check::recursion`.

use lus_core::level::LevelGraph;
use lus_core::meta::MetaStore;
use lus_core::region::Region;
use lus_kernel::Kernel;
use lus_kernel::ending::Cycles;
use lus_term::check::CheckInfo;
use lus_term::ids::{GlobalId, TypeConId};
use lus_term::signature::Signature;
use lus_term::store::TermStore;

/// Writes into `info` the lists of decreasing positions the checker finds
/// for `globals`, each cycle of them as one group, and for the local
/// functions and loops of every type former. A list the test gave already
/// stays as it is.
pub fn with_decreasing(
    store: &TermStore,
    signature: &Signature,
    info: &mut CheckInfo,
    globals: &[GlobalId],
) {
    let given = info.clone();
    let mut found = CheckInfo::default();
    let kernel = Kernel::new(store, signature, &given);
    let Ok(cycles) = Cycles::of(&kernel, globals) else {
        return;
    };
    let region = Region::new();
    let mut cx =
        lus_core::eval::Cx::new(&region, store.clone(), signature.clone(), MetaStore::new());
    let mut levels = LevelGraph::new();
    let mut done: Vec<GlobalId> = Vec::new();
    for id in globals {
        if done.contains(id) {
            continue;
        }
        let group: Vec<GlobalId> = match cycles.cycle(*id) {
            [] => vec![*id],
            members => members.to_vec(),
        };
        done.extend(&group);
        let _ = lus_core::check::recursion::check_globals(&mut cx, &mut levels, &mut found, &group);
    }
    for index in 0..signature.type_con_count() {
        let _ = lus_core::check::recursion::check_former(
            &mut cx,
            &mut levels,
            &mut found,
            TypeConId::new(index),
        );
    }
    for (at, certificates) in found.certificates.iter().enumerate() {
        let id = GlobalId::new(at as u32);
        if info.of_global(id).decreasing.is_empty() {
            info.of_global_mut(id).decreasing = certificates.decreasing.clone();
        }
    }
    for (at, certificates) in found.fix_certificates.iter().enumerate() {
        let id = lus_term::ids::FixId::new(at as u32);
        if info.of_fix(id).decreasing.is_empty() {
            info.of_fix_mut(id).decreasing = certificates.decreasing.clone();
        }
    }
}
