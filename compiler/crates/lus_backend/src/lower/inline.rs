//! A `match` on what a small function returns, with the function put in
//! its place and each of its returns jumping to the arm of what it gives
//! (`lang.md` 5).
//!
//! A `match` on a call is a jump on the tag the call returns. Where each
//! return of the callee gives a constructor it makes itself, the tag is
//! known on each path: put in place, the callee's return of `.C(x)` is a
//! jump to the arm of `C` with `x`, and the tag is never made. This is
//! GHC's case of a known constructor, after inlining, and rustc's MIR
//! inliner then `JumpThreading`. LLVM does not do it here: it simplifies the
//! caller before it inlines the call, turns the returns of the callee into
//! `select`s, and keeps the `switch` on their result.
//!
//! The order of a fixed integer is such a function, so a `match` on
//! `decide` runs its comparisons as `decide` writes them, and nothing more.
//! An order built from others has `decide` match on theirs: the passes
//! repeat, so each is put in place in turn.
//!
//! A callee is put in place when it is small, of no recursion cycle, not
//! `noinline`, holds no cell of the frame, and each of its returns gives one
//! value that a `make` of its block made. The call is the last instruction
//! of its block, which ends in a `switch` on its result and nothing else
//! reads it.

use crate::lower::elide::{end_operands, operands, operands_mut};
use crate::rir::{Block, BlockId, End, FuncId, Function, Inlining, Op, Program, ValueId};

/// The most instructions a callee put in place holds. It bounds the code a
/// `match` grows by, as LLVM's threshold does for its inliner.
const MOST_INSTRUCTIONS: usize = 32;

/// How many times the program is walked: an order built from others is put
/// in place one level each time.
const MOST_PASSES: usize = 8;

/// Puts in place every call that a `match` takes apart and whose callee
/// gives a known constructor on each return.
///
/// # Cost
///
/// Each pass reads every block once and copies each callee it puts in place.
/// At most [`MOST_PASSES`] passes run.
pub fn inline_matched_calls(program: &mut Program) {
    for _ in 0..MOST_PASSES {
        let mut changed = false;
        for index in 0..program.functions.len() {
            let Some(function) = program.functions.get(index) else {
                continue;
            };
            let mut function = function.clone();
            // From the last block to the first, so that the blocks put in
            // after one move none still to be read.
            let mut here = false;
            for block in (0..function.blocks.len()).rev() {
                here |= inline_at(program, &mut function, block);
            }
            if here {
                drop_unreachable(&mut function);
                changed = true;
            }
            if let Some(slot) = program.functions.get_mut(index) {
                *slot = function;
            }
        }
        if !changed {
            return;
        }
    }
}

/// Whether `function` may be put in place: what [`inline_matched_calls`]
/// asks of a callee.
fn inlinable(function: &Function) -> bool {
    let insts = function
        .blocks
        .iter()
        .map(|block| block.insts.len())
        .sum::<usize>();
    let frame = |op: &Op| matches!(op, Op::Slot(_) | Op::Alloca { .. });
    function.cycle.is_none()
        && function.facts.inline != Inlining::Never
        && function.results.len() == 1
        && insts <= MOST_INSTRUCTIONS
        && function.blocks.iter().all(|block| {
            !block.insts.iter().any(|inst| frame(&inst.op))
                && match &block.end {
                    End::Return(values) => made(block, values).is_some(),
                    End::TailCall { .. } => false,
                    End::Jump { .. } | End::Switch { .. } | End::Unreachable => true,
                }
        })
}

/// The `make` of `block` that defines the one value it returns, if one does.
fn made<'b>(block: &'b Block, values: &[ValueId]) -> Option<(usize, u32, &'b [ValueId])> {
    let [value] = values else {
        return None;
    };
    block.insts.iter().enumerate().find_map(|(at, inst)| {
        match (&inst.op, inst.results.as_slice()) {
            (Op::Make { ctor, fields, .. }, [result]) if result == value => {
                Some((at, *ctor, fields.as_slice()))
            }
            _ => None,
        }
    })
}

/// Puts in place the call that ends block `index` of `function`, when it
/// may be. True when it did.
fn inline_at(program: &Program, function: &mut Function, index: usize) -> bool {
    let Some(block) = function.blocks.get(index) else {
        return false;
    };
    let End::Switch { on, arms } = &block.end else {
        return false;
    };
    let Some(call) = block.insts.last() else {
        return false;
    };
    if call.results.as_slice() != [*on] {
        return false;
    }
    let (callee, args) = match &call.op {
        Op::Call { func, args } => (*func, args.clone()),
        Op::CallCode { code, args, .. } => match code_of(function, *code) {
            Some(func) => (func, args.clone()),
            None => return false,
        },
        _ => return false,
    };
    let read = function
        .blocks
        .iter()
        .flat_map(|block| {
            let insts = block.insts.iter().flat_map(|inst| operands(&inst.op));
            insts.chain(end_operands(&block.end))
        })
        .filter(|value| value == on)
        .count();
    let Some(body) = program.function(callee) else {
        return false;
    };
    if read != 1 || !inlinable(body) {
        return false;
    }
    let arms = arms.clone();

    // The callee's blocks go right after this one, its values after the
    // caller's.
    let count = body.blocks.len();
    let shift = |to: BlockId| match to.index() as usize > index {
        true => BlockId::new(to.index().saturating_add(count_u32(count))),
        false => to,
    };
    let base = next_value(function);
    let value = |old: ValueId| ValueId::new(base.saturating_add(old.index()));
    let block_of = |old: BlockId| {
        BlockId::new(
            count_u32(index)
                .saturating_add(1)
                .saturating_add(old.index()),
        )
    };
    let arm = |ctor: u32| {
        arms.iter()
            .find(|(number, _)| *number == ctor)
            .map(|(_, to)| shift(*to))
    };

    for block in &mut function.blocks {
        retarget(&mut block.end, shift);
    }
    let mut copies = Vec::with_capacity(count);
    for block in &body.blocks {
        let mut copy = block.clone();
        for (param, _) in &mut copy.params {
            *param = value(*param);
        }
        // A return of `.C(x)` jumps to the arm of `C` with `x`, and the
        // `make` goes.
        let returned = match &block.end {
            End::Return(values) => {
                made(block, values).map(|(at, ctor, fields)| (at, ctor, fields.to_vec()))
            }
            _ => None,
        };
        let returns = returned.is_some();
        if let Some((at, ctor, fields)) = returned {
            copy.insts.remove(at);
            copy.end = match arm(ctor) {
                Some(to) => End::Jump { to, args: fields },
                None => End::Unreachable,
            };
        }
        for inst in &mut copy.insts {
            for result in &mut inst.results {
                *result = value(*result);
            }
            for operand in operands_mut(&mut inst.op) {
                *operand = value(*operand);
            }
        }
        if !returns {
            retarget(&mut copy.end, block_of);
        }
        rename(&mut copy.end, value);
        copies.push(copy);
    }
    let Some(caller) = function.blocks.get_mut(index) else {
        return false;
    };
    caller.insts.pop();
    caller.end = End::Jump {
        to: block_of(BlockId::new(0)),
        args,
    };
    let at = index.saturating_add(1);
    function.blocks.splice(at..at, copies);
    true
}

/// The function a code address names, when a `code` of `function` made it.
fn code_of(function: &Function, code: ValueId) -> Option<FuncId> {
    function
        .blocks
        .iter()
        .flat_map(|block| &block.insts)
        .find_map(|inst| match (&inst.op, inst.results.as_slice()) {
            (Op::ConstCode(func), [result]) if *result == code => Some(*func),
            _ => None,
        })
}

/// The first number no value of `function` has.
fn next_value(function: &Function) -> u32 {
    function
        .blocks
        .iter()
        .flat_map(|block| {
            let params = block.params.iter().map(|(value, _)| *value);
            params.chain(
                block
                    .insts
                    .iter()
                    .flat_map(|inst| inst.results.iter().copied()),
            )
        })
        .map(|value| value.index().saturating_add(1))
        .max()
        .unwrap_or(0)
}

/// The blocks an end goes to, each passed through `to`.
fn retarget(end: &mut End, mut to: impl FnMut(BlockId) -> BlockId) {
    match end {
        End::Jump { to: target, .. } => *target = to(*target),
        End::Switch { arms, .. } => {
            for (_, target) in arms {
                *target = to(*target);
            }
        }
        End::Return(_) | End::TailCall { .. } | End::Unreachable => {}
    }
}

/// The values an end uses, each passed through `to`. Only a copy of a
/// callee is renamed, and it has no tail call.
fn rename(end: &mut End, to: impl Fn(ValueId) -> ValueId) {
    match end {
        End::Jump { args, .. } | End::TailCall { args, .. } | End::Return(args) => {
            for arg in args {
                *arg = to(*arg);
            }
        }
        End::Switch { on, .. } => *on = to(*on),
        End::Unreachable => {}
    }
}

/// Drops the blocks no path from the entry reaches: the arm of a
/// constructor the callee never gives, once each return jumps to its own.
fn drop_unreachable(function: &mut Function) {
    let mut reached = vec![false; function.blocks.len()];
    let mut stack = vec![0usize];
    while let Some(at) = stack.pop() {
        match reached.get_mut(at) {
            Some(seen) if !*seen => *seen = true,
            _ => continue,
        }
        if let Some(block) = function.blocks.get(at) {
            let mut end = block.end.clone();
            retarget(&mut end, |to| {
                stack.push(to.index() as usize);
                to
            });
        }
    }
    let mut number = Vec::with_capacity(reached.len());
    let mut kept = 0u32;
    for seen in &reached {
        number.push(kept);
        kept = kept.saturating_add(u32::from(*seen));
    }
    let blocks = std::mem::take(&mut function.blocks);
    for (mut block, seen) in blocks.into_iter().zip(reached) {
        if seen {
            retarget(&mut block.end, |to| {
                BlockId::new(number.get(to.index() as usize).copied().unwrap_or(u32::MAX))
            });
            function.blocks.push(block);
        }
    }
}

/// A count of blocks as the number of a block id.
fn count_u32(count: usize) -> u32 {
    u32::try_from(count).unwrap_or(u32::MAX)
}
