//! The trace of index unification for a constructor at an instance
//! (`lang.md` 2.6 and 2.15). The checker wrote a trace for each branch
//! where a key or a `Type` binder was a variable. At an instance each is
//! its value, so a step that solved one no longer holds, and a constructor
//! that fitted may now clash. The kernel searches nothing, so the trace is
//! written here, and the kernel replays it before it rules a branch out or
//! opens one.
//!
//! The rules are tried in the order `lus_core::index_unify` tries them, one
//! equation at a time, and each step is kept only where the kernel's replay
//! holds it. The equations an `Inject` gives are taken before the ones
//! after. An equation no rule fits stays open, and the unification goes on
//! past it. A trace that solves less leaves the branch more open
//! equations, which the replay accepts, so the branch is entered: the safe
//! direction.

use lus_kernel::matching;
use lus_term::ids::CtorId;
use lus_term::term::{Side, Step};

use super::judge::{Context, Judge, Value};

/// How many steps a trace may try before what is left stays open.
const MAX_TRIES: usize = 4096;

/// The trace of `ctor` against a scrutinee of type `ty` in `cx`, in weak
/// head normal form. It ends in a `Clash` or a `Cycle` where the
/// constructor does not fit.
///
/// # Errors
///
/// A refusal of the kernel where the empty trace does not replay: `ty` is
/// no type former applied, or `ctor` is not one of its constructors.
///
/// # Cost
///
/// One replay of the trace so far for each rule tried, at most eight for
/// each equation: quadratic in the length of the trace.
pub(crate) fn written(
    judge: &mut Judge<'_>,
    cx: &Context,
    ty: &Value,
    ctor: CtorId,
) -> Result<Vec<Step>, lus_kernel::Refusal> {
    let Some(mut listed) = matching::listed(judge, cx, ty, ctor, &[])? else {
        return Ok(Vec::new());
    };
    let mut trace = Vec::new();
    // The next equation is on top.
    let mut work: Vec<u32> = (0..count(listed)).rev().collect();
    let mut tries = 0;
    while let Some(number) = work.pop() {
        let rules = [
            Step::Delete(number),
            Step::Irrelevant(number),
            Step::Solve(number, Side::Right),
            Step::Solve(number, Side::Left),
            Step::Inject(number),
            Step::Clash(number),
            Step::Cycle(number, Side::Right),
            Step::Cycle(number, Side::Left),
        ];
        for step in rules {
            tries += 1;
            if tries > MAX_TRIES {
                return Ok(trace);
            }
            trace.push(step);
            match matching::listed(judge, cx, ty, ctor, &trace) {
                Ok(None) => return Ok(trace),
                Ok(Some(now)) => {
                    // The fields of an `Inject` come next, in order.
                    work.extend((count(listed)..count(now)).rev());
                    listed = now;
                    break;
                }
                Err(_) => {
                    trace.pop();
                }
            }
        }
    }
    Ok(trace)
}

fn count(n: usize) -> u32 {
    u32::try_from(n).unwrap_or(u32::MAX)
}
