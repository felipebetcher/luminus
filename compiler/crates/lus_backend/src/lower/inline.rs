//! A `match` on what a small function returns, with the function put in
//! its place and each of its returns jumping to the arm of what it gives
//! (`lang.md` 5, the inline pass).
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
//! An order built from others has `decide` match on theirs. The functions
//! are visited callees first, as LLVM's inliner walks the call graph bottom
//! up, so a callee has its own calls put in place before its callers read
//! it, and one walk puts in place an order built from orders at any depth.
//!
//! A callee is put in place when it is small, of no recursion cycle, neither
//! `noinline` nor `cold`, holds no cell of the frame, and each of its returns
//! gives one value that a `make` of its block made. The call is the last
//! instruction of its block, which ends in a `switch` on its result and
//! nothing else reads it.
//!
//! The facts of the callee's parameters hold of the arguments, so the copy of
//! its entry begins with an `assume` of each fact of a value: `nonnull`,
//! `deref` and `pow2`. `noalias` and `readonly` say what a call does, which
//! the code put in place shows.

use std::collections::BTreeMap;

use crate::lower::elide::{end_operands, operands, operands_mut};
use crate::rir::{
    Block, BlockId, End, FuncId, Function, Inlining, Inst, Op, ParamFacts, Program, ValueId,
};

/// The most instructions a callee put in place holds. It bounds the code a
/// `match` grows by, as LLVM's threshold does for its inliner.
const MOST_INSTRUCTIONS: usize = 32;

/// Puts in place every call that a `match` takes apart and whose callee
/// gives a known constructor on each return.
///
/// # Cost
///
/// One walk of the call graph, then each function once: its blocks are read
/// once to count the readers of each value, once more from the last to the
/// first, and each callee put in place is copied.
pub fn inline_matched_calls(program: &mut Program) {
    for index in callees_first(program) {
        let Some(function) = program.functions.get_mut(index) else {
            continue;
        };
        // The blocks are taken out while the callees are read from the
        // program: a callee put in place is of no cycle, so it is never the
        // function whose blocks are out.
        let mut blocks = std::mem::take(&mut function.blocks);
        let reads = readers(&blocks);
        // From the last block to the first, so that the blocks put in after
        // one move none still to be read.
        let mut changed = false;
        for block in (0..blocks.len()).rev() {
            changed |= inline_at(program, index, &mut blocks, &reads, block);
        }
        if changed {
            drop_unreachable(&mut blocks);
        }
        if let Some(function) = program.functions.get_mut(index) {
            function.blocks = blocks;
        }
    }
}

/// The index of each function, every callee before its callers. A cycle
/// is cut where the walk meets it again; its functions are never put in
/// place, so their order does not matter.
fn callees_first(program: &Program) -> Vec<usize> {
    let count = program.functions.len();
    let mut seen = vec![false; count];
    let mut order = Vec::with_capacity(count);
    for root in 0..count {
        if seen.get(root).copied().unwrap_or(true) {
            continue;
        }
        if let Some(slot) = seen.get_mut(root) {
            *slot = true;
        }
        // Each entry holds a function and the callees still to visit.
        let mut stack = vec![(root, callees(program, root))];
        while let Some((at, next)) = stack.last_mut() {
            match next.pop() {
                Some(callee) => {
                    if let Some(slot) = seen.get_mut(callee)
                        && !*slot
                    {
                        *slot = true;
                        let inner = callees(program, callee);
                        stack.push((callee, inner));
                    }
                }
                None => {
                    order.push(*at);
                    stack.pop();
                }
            }
        }
    }
    order
}

/// The functions `index` calls or takes the code of.
fn callees(program: &Program, index: usize) -> Vec<usize> {
    let Some(function) = program.functions.get(index) else {
        return Vec::new();
    };
    function
        .blocks
        .iter()
        .flat_map(|block| {
            let insts = block.insts.iter().filter_map(|inst| match &inst.op {
                Op::Call { func, .. } | Op::ConstCode(func) => Some(*func),
                _ => None,
            });
            let tail = match &block.end {
                End::TailCall { func, .. } => Some(*func),
                _ => None,
            };
            insts.chain(tail)
        })
        .map(|func| func.index() as usize)
        .collect()
}

/// How many times each value is read, by an instruction or an end.
fn readers(blocks: &[Block]) -> BTreeMap<ValueId, usize> {
    let mut reads = BTreeMap::new();
    for block in blocks {
        let insts = block.insts.iter().flat_map(|inst| operands(&inst.op));
        for value in insts.chain(end_operands(&block.end)) {
            *reads.entry(value).or_insert(0usize) += 1;
        }
    }
    reads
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
        && !function.facts.cold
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

/// Puts in place the call that ends block `index` of function `own`, when
/// it may be. True when it did. `reads` counts the readers of each value of
/// the blocks before the copies put in.
fn inline_at(
    program: &Program,
    own: usize,
    blocks: &mut Vec<Block>,
    reads: &BTreeMap<ValueId, usize>,
    index: usize,
) -> bool {
    let Some(block) = blocks.get(index) else {
        return false;
    };
    let End::Switch { on, arms } = &block.end else {
        return false;
    };
    let Some(call) = block.insts.last() else {
        return false;
    };
    if call.results.as_slice() != [*on] || reads.get(on) != Some(&1) {
        return false;
    }
    let (callee, args) = match &call.op {
        Op::Call { func, args } => (*func, args.clone()),
        Op::CallCode { code, args, .. } => match code_of(blocks, *code) {
            Some(func) => (func, args.clone()),
            None => return false,
        },
        _ => return false,
    };
    let Some(body) = program.function(callee) else {
        return false;
    };
    if callee.index() as usize == own || !inlinable(body) {
        return false;
    }
    let arms = arms.clone();
    let inner = readers(&body.blocks);

    // The callee's blocks go right after this one, its values after the
    // caller's.
    let count = count_u32(body.blocks.len());
    let shift = |to: BlockId| match to.index() as usize > index {
        true => BlockId::new(to.index().saturating_add(count)),
        false => to,
    };
    let base = next_value(blocks);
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

    for block in blocks.iter_mut() {
        retarget(&mut block.end, shift);
    }
    let mut copies = Vec::with_capacity(body.blocks.len());
    for (number, block) in body.blocks.iter().enumerate() {
        let mut copy = block.clone();
        for (param, _) in &mut copy.params {
            *param = value(*param);
        }
        // A return of `.C(x)` jumps to the arm of `C` with `x`. The `make`
        // goes when the return is all that reads it.
        let returned = match &block.end {
            End::Return(values) => made(block, values).map(|(at, ctor, fields)| {
                let alone = values.iter().all(|value| inner.get(value) == Some(&1));
                (alone.then_some(at), ctor, fields.to_vec())
            }),
            _ => None,
        };
        let returns = returned.is_some();
        if let Some((at, ctor, fields)) = returned {
            if let Some(at) = at {
                copy.insts.remove(at);
            }
            copy.end = match arm(ctor) {
                Some(to) => End::Jump { to, args: fields },
                None => End::Unreachable,
            };
        }
        // The facts of the callee's parameters hold of the arguments: the
        // entry of the copy states them, as LLVM's inliner keeps those of a
        // call it puts in place. Its values are renamed with the rest.
        if number == 0 {
            let stated = stated_facts(body, &block.params);
            copy.insts.splice(0..0, stated);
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
    let Some(caller) = blocks.get_mut(index) else {
        return false;
    };
    caller.insts.pop();
    caller.end = End::Jump {
        to: block_of(BlockId::new(0)),
        args,
    };
    let at = index.saturating_add(1);
    blocks.splice(at..at, copies);
    true
}

/// An `assume` for each parameter of `callee` that carries a fact of its
/// value, on the parameters of its entry, `params`. `noalias` and
/// `readonly` say what a call does: the code put in place shows that, so they
/// are left.
fn stated_facts(callee: &Function, params: &[(ValueId, crate::rir::Ty)]) -> Vec<Inst> {
    callee
        .facts
        .params
        .iter()
        .zip(params)
        .filter_map(|(facts, (value, _))| {
            let facts = ParamFacts {
                noalias: false,
                readonly: false,
                ..*facts
            };
            (facts != ParamFacts::default()).then_some(Inst {
                results: Vec::new(),
                op: Op::Assume {
                    value: *value,
                    facts,
                },
            })
        })
        .collect()
}

/// The function a code address names, when a `code` of these blocks made it.
fn code_of(blocks: &[Block], code: ValueId) -> Option<FuncId> {
    blocks
        .iter()
        .flat_map(|block| &block.insts)
        .find_map(|inst| match (&inst.op, inst.results.as_slice()) {
            (Op::ConstCode(func), [result]) if *result == code => Some(*func),
            _ => None,
        })
}

/// The first number no value of these blocks has.
fn next_value(blocks: &[Block]) -> u32 {
    blocks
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
fn retarget(end: &mut End, to: impl Fn(BlockId) -> BlockId) {
    for target in end.targets_mut() {
        *target = to(*target);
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
fn drop_unreachable(blocks: &mut Vec<Block>) {
    let mut reached = vec![false; blocks.len()];
    let mut stack = vec![0usize];
    while let Some(at) = stack.pop() {
        match reached.get_mut(at) {
            Some(seen) if !*seen => *seen = true,
            _ => continue,
        }
        if let Some(block) = blocks.get(at) {
            stack.extend(block.end.targets().map(|to| to.index() as usize));
        }
    }
    let mut number = Vec::with_capacity(reached.len());
    let mut kept = 0u32;
    for seen in &reached {
        number.push(kept);
        kept = kept.saturating_add(u32::from(*seen));
    }
    let all = std::mem::take(blocks);
    for (mut block, seen) in all.into_iter().zip(reached) {
        if seen {
            retarget(&mut block.end, |to| {
                BlockId::new(number.get(to.index() as usize).copied().unwrap_or(u32::MAX))
            });
            blocks.push(block);
        }
    }
}

/// A count of blocks as the number of a block id.
fn count_u32(count: usize) -> u32 {
    u32::try_from(count).unwrap_or(u32::MAX)
}
