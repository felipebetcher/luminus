//! Which definitions only work erased (`lang.md` 1.2 and 1.3).
//!
//! A lemma carries no mark and is never meant to run: the usage pass finds
//! only errors of an erased kind in it, and the definition is erased instead
//! of refused. A function written to run keeps every error. This file is the
//! decision; for now it makes none: every global is counted as it is and
//! kept as not erased, so that the driver that runs the passes can be built
//! and the decision put in behind it.

use super::usage::check_body;
use super::{CheckError, CheckInfo};
use crate::error::CoreError;
use crate::eval::Cx;
use crate::ids::GlobalId;
use crate::level::LevelGraph;
use crate::value::Value;

/// Whether a type has no size (`lang.md` 3.3). The driver answers it, and
/// the pass never looks inside a type for it.
pub type NoSize<'a> = dyn Fn(&Cx, &Value) -> bool + 'a;

/// Counts the uses in every global of a group (a cycle of forward
/// declarations, or one definition) and decides for each whether it only
/// works erased. The answer is, in the order of the group, the errors to
/// report for each global: none for one that is not erased with no error, or
/// for one that turned out erased.
pub fn check_group(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    info: &mut CheckInfo,
    group: &[GlobalId],
    no_size: &NoSize<'_>,
) -> Result<Vec<(GlobalId, Vec<CheckError>)>, CoreError> {
    let _ = no_size;
    let mut reported = Vec::with_capacity(group.len());
    for &id in group {
        let at = id.index() as usize;
        if info.erased.len() <= at {
            info.erased.resize(at.saturating_add(1), false);
        }
        let body = cx.signature().global(id).ok_or(CoreError::BadId)?.body;
        let errors = match body {
            // An `extern` and an `axiom` have no body to count.
            None => Vec::new(),
            Some(body) => check_body(cx, levels, info, body)?
                .into_iter()
                .map(|found| found.error)
                .collect(),
        };
        reported.push((id, errors));
    }
    Ok(reported)
}
