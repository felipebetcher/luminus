//! What the optimizer may be told of the binders of each function
//! (`lang.md` 5), written for the kernel to check (`compiler.md` 3.4).
//!
//! The walk of a body is the kernel's, [`lus_kernel::alias::faithful`]; this
//! module asks it of each binder of the functions of one group, callees
//! first, and ranks the answers. A call of a function of the group whose
//! answer is still being found reads nothing, so a cycle of calls says
//! nothing of the binders it goes through, and every answer rests only on
//! answers found before it.

use lus_term::check::{Alias, CheckInfo, Faithful};
use lus_term::ids::{GlobalId, IdMap};
use lus_term::signature::Signature;
use lus_term::store::TermStore;

/// Where the answer of one binder stands while a group is filled.
#[derive(Clone)]
enum State {
    /// Being found: a call of it reads nothing.
    Busy,
    /// Found, with its rank.
    Done(Option<Faithful>, u32),
}

/// The fill of one group.
struct Fill<'a> {
    store: &'a TermStore,
    signature: &'a Signature,
    info: &'a CheckInfo,
    group: &'a [GlobalId],
    found: IdMap<(GlobalId, u32), State>,
    next: u32,
}

impl Fill<'_> {
    /// The answer of the binder `binder` of `global`: read off the table for
    /// a function of an earlier group, found here for one of this group.
    fn answer(&mut self, global: GlobalId, binder: u32) -> Option<Faithful> {
        if !self.group.contains(&global) {
            return self
                .info
                .certificates
                .get(global.index() as usize)?
                .alias
                .get(binder as usize)?
                .faithful
                .clone();
        }
        match self.found.get(&(global, binder)) {
            Some(State::Busy) => return None,
            Some(State::Done(found, _)) => return found.clone(),
            None => {}
        }
        self.found.insert((global, binder), State::Busy);
        let (store, signature) = (self.store, self.signature);
        let found = lus_kernel::alias::faithful(store, signature, global, binder, &mut |id, at| {
            self.answer(id, at)
        });
        self.next = self.next.saturating_add(1);
        self.found
            .insert((global, binder), State::Done(found.clone(), self.next));
        found
    }
}

/// Writes what the optimizer may be told of each binder of each function of
/// `group`, a cycle of forward declarations or one definition, after the
/// groups it calls.
///
/// # Cost
///
/// One walk of the body of a function for each of its binders of type
/// `Pointer`, and one read for each call such a walk meets.
///
/// # Mirrors
///
/// `lus_kernel::alias::check_alias` checks this again.
///
/// # Called by
///
/// `crate::passes::passes_of`, and the tests of the backend that build
/// terms by hand.
pub fn fill_alias(
    store: &TermStore,
    signature: &Signature,
    info: &mut CheckInfo,
    group: &[GlobalId],
) {
    let mut fill = Fill {
        store,
        signature,
        info,
        group,
        found: IdMap::default(),
        next: 0,
    };
    let mut answers: Vec<(GlobalId, Vec<Alias>)> = Vec::with_capacity(group.len());
    for &global in group {
        let binders = lus_kernel::alias::binders_of(store, signature, global);
        for binder in 0..binders {
            fill.answer(global, binder);
        }
        let list = (0..binders)
            .map(|binder| match fill.found.get(&(global, binder)) {
                Some(State::Done(faithful, rank)) => Alias {
                    faithful: faithful.clone(),
                    rank: *rank,
                },
                _ => Alias::default(),
            })
            .collect();
        answers.push((global, list));
    }
    for (global, list) in answers {
        info.of_global_mut(global).alias = list;
    }
}
