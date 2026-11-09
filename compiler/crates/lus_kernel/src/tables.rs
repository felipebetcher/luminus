//! The tables the checker writes and the kernel checks (`compiler.md` 3.4).
//! A table says yes or no of each node, and the kernel checks each entry
//! once, against the entries its rule reads, with no fixpoint.
//!
//! - **A least table** (what may not end, the records that hold it, the
//!   actions) is the least one closed under its rule: an entry says yes when
//!   the node has a reason of its own, or rests on an entry that says yes.
//!   The kernel checks it is closed (a reason that holds needs a yes) and
//!   that every yes has a witness: a reason of its own, or an entry it rests
//!   on that says yes and stands in another cycle or has a lower rank. The
//!   checker gives each yes its rank. So no yes rests on itself through a
//!   cycle, and the table is the least.
//! - **A greatest table** (the polarity of a definition that calls itself)
//!   is checked as a post-fixpoint: each yes holds with the whole table
//!   assumed. A no is always allowed: it only refuses more.

use lus_term::check::CheckInfo;
use lus_term::ids::{GlobalId, Origin};
use lus_term::store::Terms;

use crate::Kernel;
use crate::ending::Cycles;

/// A least table of the checker, by global.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Table {
    /// What may not end (`lang.md` 2.8).
    MayNotEnd,
    /// The records that hold what may not end, every field counted.
    HoldsAll,
    /// The same, the fields only code that runs calls left out.
    HoldsEnding,
    /// The actions (rule 6 of `lang.md` 1.3).
    Action,
}

/// One reason the rule of a table gives an entry: a reason of the node's own,
/// or an entry of a table it rests on, with the place that gives it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Reason {
    /// The entry the reason rests on; `None` for a reason of its own.
    pub(crate) through: Option<(Table, GlobalId)>,
    /// Where the body gives the reason.
    pub(crate) origin: Origin,
}

impl Reason {
    /// A reason of the node's own, at `origin`.
    ///
    /// # Cost
    ///
    /// Constant time.
    pub(crate) fn own(origin: Origin) -> Reason {
        Reason {
            through: None,
            origin,
        }
    }

    /// A reason that holds when the entry of `id` in `table` says yes.
    ///
    /// # Cost
    ///
    /// Constant time.
    pub(crate) fn through(table: Table, id: GlobalId, origin: Origin) -> Reason {
        Reason {
            through: Some((table, id)),
            origin,
        }
    }
}

/// Why an entry of a least table is wrong.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Broken {
    /// It says no, and the reason at this place holds.
    Unclosed(Origin),
    /// It says yes, and no reason witnesses it.
    Unwitnessed,
}

/// The entry of `id` in `table`, as the checker wrote it.
///
/// # Cost
///
/// One read of the table, noted as one of the checker's answers.
pub(crate) fn entry<S: Terms>(kernel: &Kernel<'_, S>, table: Table, id: GlobalId) -> bool {
    let info = kernel.info;
    match table {
        Table::MayNotEnd => crate::listed_endless(info, id),
        Table::HoldsAll => holds_bits(info, id) & lus_term::check::HOLDS_ALL != 0,
        Table::HoldsEnding => holds_bits(info, id) & lus_term::check::HOLDS_ENDING != 0,
        Table::Action => kernel.is_action(id),
    }
}

/// The rank the checker gave the entry of `id` in `table`.
fn rank(info: &CheckInfo, table: Table, id: GlobalId) -> u32 {
    crate::note_info(id);
    let ranks = info
        .certificates
        .get(id.index() as usize)
        .map(|given| given.ranks)
        .unwrap_or_default();
    match table {
        Table::MayNotEnd => ranks.may_not_end,
        Table::HoldsAll => ranks.holds_all,
        Table::HoldsEnding => ranks.holds_ending,
        Table::Action => ranks.action,
    }
}

/// The bits of `id` in the table of the records that hold what may not end.
fn holds_bits(info: &CheckInfo, id: GlobalId) -> u8 {
    crate::note_info(id);
    info.holds_endless
        .get(id.index() as usize)
        .copied()
        .unwrap_or(0)
}

/// Checks the entry of `id` in the least table `table` against the reasons
/// its rule gives, `reasons`: closed, and a yes witnessed by a reason of its
/// own or by an entry that says yes in another cycle or with a lower rank.
///
/// # Cost
///
/// One read of the entry and its rank, then for each reason one read of the
/// entry it rests on and, inside the cycle, of its rank. It stops at the
/// first reason that settles the answer.
///
/// # Called by
///
/// `crate::ending::check_entry`, `crate::ending::check_holds`,
/// `crate::action::check_action`.
pub(crate) fn check_least<S: Terms>(
    kernel: &Kernel<'_, S>,
    cycles: &Cycles,
    table: Table,
    id: GlobalId,
    reasons: &[Reason],
) -> Result<(), Broken> {
    let given = entry(kernel, table, id);
    let mine = rank(kernel.info, table, id);
    let cycle = cycles.cycle(id);
    for reason in reasons {
        let holds = match reason.through {
            None => true,
            Some((other_table, other)) => entry(kernel, other_table, other),
        };
        if !holds {
            continue;
        }
        if !given {
            return Err(Broken::Unclosed(reason.origin));
        }
        let witnesses = match reason.through {
            None => true,
            Some((other_table, other)) => {
                !cycle.contains(&other) || rank(kernel.info, other_table, other) < mine
            }
        };
        if witnesses {
            return Ok(());
        }
    }
    if given {
        return Err(Broken::Unwitnessed);
    }
    Ok(())
}

/// Checks a greatest table, given as one flag for each place: each place that
/// says yes passes `holds`, which reads the whole table as assumed.
///
/// # Cost
///
/// One `holds` for each place that says yes, and nothing for one that says
/// no.
///
/// # Called by
///
/// `crate::positivity::check_polarity`.
pub(crate) fn check_greatest<E>(
    table: &[bool],
    mut holds: impl FnMut(usize) -> Result<bool, E>,
) -> Result<Option<usize>, E> {
    for (place, _) in table.iter().enumerate().filter(|(_, says)| **says) {
        if !holds(place)? {
            return Ok(Some(place));
        }
    }
    Ok(None)
}
