//! The passes over the core: typing of terms, positivity, recursion,
//! what may not end, actions, usage, erased definitions, the built-in forms
//! of memory, and what stands while an atomic invariant is open.
//!
//! A pass reads core terms and nothing else, and never changes one. What it
//! infers goes into [`lus_term::check::CheckInfo`]. What it refuses is a [`CheckError`], which
//! is data: `lus_elab` knows spans and names and makes the diagnostic.

pub mod action;
pub mod alias;
mod chosen;
pub use chosen::is_chosen;
pub mod closed;
pub mod count;
pub mod ends;
pub mod erased;
pub mod expansion;
mod function_type;
pub mod held;
pub mod nosize;
pub mod order;
pub mod positivity;
pub mod recursion;
pub mod tokens;
pub mod typing;
pub mod written;

/// The least table over one group of globals, a cycle of forward
/// declarations or one definition, for a fact that a member has when what
/// its body mentions has it: what may not end (`lang.md` 2.8), an action
/// (rule 6 of `lang.md` 1.3), an erased definition (`lang.md` 1.2), what
/// never reduces (`lang.md` 2.15). A mention of a member that gains the fact
/// may make another gain it, so each member that has not got it is read
/// again, with the table as it stands, until a round changes nothing.
///
/// `settled` says of a member, by its place in the group, that it has the
/// fact or never gets it, so it is not read again; `grows` reads one and
/// says whether its answer grew. An answer only grows, so a round that
/// changes something grows one answer at least, and the rounds end.
///
/// # Cost
///
/// Each round calls `settled` once per member and `grows` once per member that
/// is not settled, so a round reads each unsettled body once. A round that
/// changes nothing ends it. Every other round makes an answer grow, and an
/// answer only grows, so a boolean fact per member ends in at most `members +
/// 1` rounds: a group of `n` members may read `n` bodies `n` times, quadratic
/// in the group in the worst case. The group is one definition or one cycle of
/// forward declarations, so it is small where no mutual recursion is written.
///
/// # Invariants
///
/// `grows` must only add to the table, never take away, or the loop may not
/// end. The table is not copied between rounds.
///
/// # Called by
///
/// [`crate::check::action::fill_actions`],
/// [`crate::check::ends::fill_may_not_end`],
/// [`crate::check::closed::Table::facts`].
pub(crate) fn close_over_group<T, E>(
    table: &mut T,
    members: usize,
    settled: impl Fn(&T, usize) -> bool,
    mut grows: impl FnMut(&mut T, usize) -> Result<bool, E>,
) -> Result<(), E> {
    loop {
        let mut changed = false;
        for at in 0..members {
            if settled(table, at) {
                continue;
            }
            changed = grows(table, at)? || changed;
        }
        if !changed {
            return Ok(());
        }
    }
}
pub use lus_term::check::{CheckCode, CheckError, Datum};

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_code_has_the_number_of_its_row() {
        assert_eq!(CheckCode::MarkMissing.number(), 2018);
        assert_eq!(CheckCode::ChosenOnNoDefinition.number(), 2018);
        assert_eq!(CheckCode::Usage.number(), 4001);
        assert_eq!(CheckCode::CapturesARuntimeVariable.number(), 4004);
        assert_eq!(CheckCode::NoPlace.number(), 2038);
        assert_eq!(CheckCode::ContentDiffers.number(), 3002);
        assert_eq!(CheckCode::AccessNotWhole.number(), 4019);
        assert_eq!(CheckCode::ActionNotInCode.number(), 4021);
        assert_eq!(CheckCode::OrderNotAdmitted.number(), 4026);
        assert_eq!(CheckCode::NotStrictlyPositive.number(), 5004);
        assert_eq!(CheckCode::HandlesAValueWithASize.number(), 6001);
    }
}
