//! The lambdas that only forward, dropped from the lowered program.
//!
//! The checker writes a lambda around a function whose type differs from
//! the one asked only in erased fields: `puts`, or a function of the
//! program, where a function whose trace is found is asked (`lang.md` 4.2).
//! Erased, such a lambda calls the other function with its own parameters,
//! in order, and gives back what that call gives. Its address is as good as
//! the other's, so every use of it takes the other's, and it goes, as GHC
//! drops an eta-expansion and LLVM's `mergefunc` turns a function into an
//! alias of its twin.
//!
//! The callee must be called as a lambda is: a function of a recursion
//! cycle takes another convention (`lang.md` 5), and a C symbol is no
//! function of the program, so a lambda around either stays.

use std::collections::{BTreeMap, BTreeSet};

use crate::lower::facts::Sized;
use crate::rir::{Datum, End, FuncId, Op, Program};

/// Drops every lambda of `lambdas` that only forwards, and points each use
/// of it at the function it calls. The functions after a dropped one move
/// down, and `sized` follows them.
///
/// # Cost
///
/// One look at the body of each lambda, then, when one is dropped, one walk
/// of every instruction, datum and export of the program.
pub fn drop_forwards(program: &mut Program, lambdas: &BTreeSet<FuncId>, sized: &mut Vec<Sized>) {
    let mut to: BTreeMap<FuncId, FuncId> = lambdas
        .iter()
        .filter_map(|lambda| Some((*lambda, forward_of(program, *lambda)?)))
        .collect();
    // A lambda may forward to another one that forwards: each goes to the
    // end of the chain. A chain is no longer than the lambdas.
    let ends: Vec<(FuncId, FuncId)> = to
        .keys()
        .map(|lambda| {
            let mut end = *lambda;
            for _ in 0..=to.len() {
                match to.get(&end) {
                    Some(next) => end = *next,
                    None => break,
                }
            }
            (*lambda, end)
        })
        .collect();
    // A ring of lambdas that forward to each other has no end to go to.
    for (lambda, end) in ends {
        match to.contains_key(&end) {
            true => to.remove(&lambda),
            false => to.insert(lambda, end),
        };
    }
    if to.is_empty() {
        return;
    }
    let gone = |id: FuncId| to.get(&id).copied().unwrap_or(id);
    renumber(program, &gone);
    // What is left moves down past each function dropped.
    let dropped: Vec<u32> = to.keys().map(|id| id.index()).collect();
    let moved = |id: FuncId| {
        let below = dropped.partition_point(|at| *at < id.index());
        FuncId::new(id.index() - u32::try_from(below).unwrap_or(u32::MAX))
    };
    let mut index = 0;
    program.functions.retain(|_| {
        let keep = dropped.binary_search(&index).is_err();
        index += 1;
        keep
    });
    renumber(program, &moved);
    sized.retain(|one| !to.contains_key(&one.func));
    for one in sized.iter_mut() {
        one.func = moved(one.func);
    }
}

/// The function a lambda only forwards to: its one block calls a function
/// of no cycle with the block's parameters, in order, and returns what the
/// call gives, in order. The verifier holds the call's arguments to the
/// callee's parameters, and the return to the lambda's results, so the two
/// take and give the same leaves.
fn forward_of(program: &Program, lambda: FuncId) -> Option<FuncId> {
    let function = program.function(lambda)?;
    let [block] = function.blocks.as_slice() else {
        return None;
    };
    let [inst] = block.insts.as_slice() else {
        return None;
    };
    let Op::Call { func, args } = &inst.op else {
        return None;
    };
    let params: Vec<_> = block.params.iter().map(|(value, _)| *value).collect();
    let End::Return(given) = &block.end else {
        return None;
    };
    let callee = program.function(*func)?;
    let plain = function.cycle.is_none() && callee.cycle.is_none();
    let same = *args == params && *given == inst.results && callee.results == function.results;
    (plain && same && *func != lambda).then_some(*func)
}

/// Every function the program names, written again through `to`.
fn renumber(program: &mut Program, to: &dyn Fn(FuncId) -> FuncId) {
    for function in &mut program.functions {
        for block in &mut function.blocks {
            for inst in &mut block.insts {
                match &mut inst.op {
                    Op::Call { func, .. } | Op::ConstCode(func) => *func = to(*func),
                    Op::ThreadCreate { entry, .. } => *entry = to(*entry),
                    _ => {}
                }
            }
            if let End::TailCall { func, .. } = &mut block.end {
                *func = to(*func);
            }
        }
    }
    for data in &mut program.data {
        for leaf in &mut data.leaves {
            if let Datum::Code(func) = leaf {
                *func = to(*func);
            }
        }
    }
    for export in &mut program.exports {
        export.func = to(export.func);
    }
    program.main = program.main.map(to);
}
