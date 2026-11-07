//! A `match` on the order of two integers, lowered to the comparisons that
//! tell its outcomes apart (`lang.md` 5).
//!
//! The order of a fixed integer is decided by a function of the program: it
//! compares its two integers and gives back a constructor that holds no
//! field, `Less`, `Equal` or `Greater`. A `match` on what it gives is a call
//! and a jump on the tag the call returns. LLVM inlines the call, but it
//! simplifies the caller before: knowing only that the tag is 0, 1 or 2, it
//! rewrites each test of the tag into a test against 0. Inlined, the tag is
//! built by `select` from the two comparisons and tested again, or the last
//! test reads `a < b` where `b < a` was asked, and the code is longer than
//! that of two comparisons. `llvm.ucmp` with a `switch` on it is no better:
//! code generation makes the tag of `ucmp` in a register and compares it.
//!
//! So the lowering writes the comparisons. A function whose whole body
//! compares its two integer parameters and gives back a constructor with no
//! field is read once for each outcome of the order: the first is below the
//! second, the two are equal, or the first is above. A call of it whose
//! result only the `switch` that ends the call's block reads is replaced by
//! comparisons of the two arguments, which jump to the arm of each outcome:
//!
//! - one arm for all three outcomes is a jump;
//! - two arms are one comparison, of the outcome that has an arm to itself;
//! - three arms are `a == b`, then `b < a`, and what is left is `a < b`.
//!
//! The core keeps the branches of a `match` in the order of the
//! constructors, so the order the source writes them in is not known here.
//! Equality goes first: it is one instruction for signed and unsigned
//! numbers alike, and once it fails one `<` tells the other two apart. Which
//! of the two that `<` asks costs the same; `Greater` is asked.
//!
//! The call goes: the function only compares, so it writes nothing, and it
//! returns on every input. A function marked `noinline` keeps its calls.

use std::collections::BTreeMap;

use crate::lower::elide::{end_operands, operands};
use crate::rir::{
    Block, BlockId, Compare, End, FuncId, Function, Inlining, Inst, Op, Program, Ty, ValueId,
    VariantId,
};

/// Replaces each `match` on a call of a function that decides the order of
/// two integers with the comparisons it stands for.
///
/// # Cost
///
/// One walk of each function of the program to find those that decide an
/// order, three walks of each of those, and one walk of every block.
pub fn branch_on_orders(program: &mut Program) {
    let orders: BTreeMap<FuncId, Decides> = program
        .functions
        .iter()
        .enumerate()
        .filter_map(|(index, function)| {
            let id = FuncId::new(u32::try_from(index).ok()?);
            Some((id, decides(function)?))
        })
        .collect();
    if orders.is_empty() {
        return;
    }
    for function in &mut program.functions {
        branch_in(function, &orders);
    }
}

/// One outcome of the order of `a` and `b`, the two parameters.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Outcome {
    /// `a < b`.
    Below,
    /// `a == b`.
    Same,
    /// `b < a`.
    Above,
}

impl Outcome {
    /// Every outcome, in the order of the constructors of `Comparison`.
    const ALL: [Outcome; 3] = [Outcome::Below, Outcome::Same, Outcome::Above];

    /// The outcome with the two integers swapped.
    fn swapped(self) -> Outcome {
        match self {
            Outcome::Below => Outcome::Above,
            Outcome::Same => Outcome::Same,
            Outcome::Above => Outcome::Below,
        }
    }

    /// Whether `op` holds of two integers in this order.
    fn holds(self, op: Compare) -> bool {
        match op {
            Compare::LessUnsigned | Compare::LessSigned => self == Outcome::Below,
            Compare::LessEqualUnsigned | Compare::LessEqualSigned => self != Outcome::Above,
            Compare::Equal => self == Outcome::Same,
            Compare::NotEqual => self != Outcome::Same,
        }
    }
}

/// What a function that decides an order gives back.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Decides {
    /// The constructor it gives for each outcome, in the order of
    /// [`Outcome::ALL`]. `None` is an outcome its body cannot reach.
    ctors: [Option<u32>; 3],
    /// The integer type of the two parameters.
    ty: Ty,
    /// Whether its comparisons read the integers as signed numbers, when one
    /// of them reads a sign at all.
    signed: Option<bool>,
    /// The variant its comparisons give, which the new ones give too.
    dec: Option<VariantId>,
}

/// What a function decides, when its body only compares its two integer
/// parameters and gives back a constructor that holds no field.
fn decides(function: &Function) -> Option<Decides> {
    if function.cycle.is_some() || function.facts.inline == Inlining::Never {
        return None;
    }
    let [(a, ty), (b, other)] = function.params() else {
        return None;
    };
    if ty != other || !ty.is_integer() {
        return None;
    }
    let [Ty::Variant(variant)] = function.results.as_slice() else {
        return None;
    };
    let mut signed = None;
    let mut dec = None;
    for inst in function.blocks.iter().flat_map(|block| &block.insts) {
        if let Op::IntCompare { op, dec: made, .. } = &inst.op {
            let sign = match op {
                Compare::LessUnsigned | Compare::LessEqualUnsigned => Some(false),
                Compare::LessSigned | Compare::LessEqualSigned => Some(true),
                Compare::Equal | Compare::NotEqual => None,
            };
            if let Some(sign) = sign
                && signed.replace(sign).is_some_and(|before| before != sign)
            {
                return None;
            }
            dec = Some(*made);
        }
    }
    let mut ctors = [None; 3];
    for (slot, outcome) in ctors.iter_mut().zip(Outcome::ALL) {
        *slot = run(function, (*a, *b), *ty, *variant, outcome)?;
    }
    Some(Decides {
        ctors,
        ty: *ty,
        signed,
        dec,
    })
}

/// The constructor the function gives back when its parameters are in the
/// order `outcome`: `Some(None)` where that path is unreachable, and `None`
/// where the body does something other than compare and give back.
fn run(
    function: &Function,
    (a, b): (ValueId, ValueId),
    ty: Ty,
    variant: VariantId,
    outcome: Outcome,
) -> Option<Option<u32>> {
    // The order of two of the parameters under `outcome`.
    let order = |x: ValueId, y: ValueId| match (x == a, y == b, x == b, y == a) {
        _ if x == y && (x == a || x == b) => Some(Outcome::Same),
        (true, true, _, _) => Some(outcome),
        (_, _, true, true) => Some(outcome.swapped()),
        _ => None,
    };
    let mut held: BTreeMap<ValueId, bool> = BTreeMap::new();
    let mut made: BTreeMap<ValueId, u32> = BTreeMap::new();
    let mut at = function.entry()?;
    // Each step goes to another block, so a path is never longer than the
    // blocks, and a walk that is longer went around a loop.
    for _ in 0..=function.blocks.len() {
        for inst in &at.insts {
            match (&inst.op, inst.results.as_slice()) {
                (
                    Op::IntCompare {
                        op,
                        ty: of,
                        a: x,
                        b: y,
                        ..
                    },
                    [result],
                ) if *of == ty => {
                    held.insert(*result, order(*x, *y)?.holds(*op));
                }
                (
                    Op::Make {
                        variant: of,
                        ctor,
                        fields,
                    },
                    [result],
                ) if *of == variant && fields.is_empty() => {
                    made.insert(*result, *ctor);
                }
                _ => return None,
            }
        }
        let next = match &at.end {
            End::Return(values) => {
                let [value] = values.as_slice() else {
                    return None;
                };
                return made.get(value).map(|ctor| Some(*ctor));
            }
            End::Unreachable => return Some(None),
            End::Jump { to, args } if args.is_empty() => *to,
            // Constructor 0 of a comparison is the one it holds for.
            End::Switch { on, arms } => {
                let ctor = u32::from(!*held.get(on)?);
                match arms.iter().find(|(number, _)| *number == ctor) {
                    Some((_, to)) => *to,
                    None => return Some(None),
                }
            }
            End::Jump { .. } | End::TailCall { .. } => return None,
        };
        at = function.block(next)?;
        if !at.params.is_empty() {
            return None;
        }
    }
    None
}

/// Rewrites the calls in `function` of the functions of `orders` whose result
/// only a `switch` reads.
fn branch_in(function: &mut Function, orders: &BTreeMap<FuncId, Decides>) {
    let mut uses: BTreeMap<ValueId, usize> = BTreeMap::new();
    for block in &function.blocks {
        for inst in &block.insts {
            for value in operands(&inst.op) {
                *uses.entry(value).or_default() += 1;
            }
        }
        for value in end_operands(&block.end) {
            *uses.entry(value).or_default() += 1;
        }
    }
    let codes: BTreeMap<ValueId, FuncId> = function
        .blocks
        .iter()
        .flat_map(|block| &block.insts)
        .filter_map(|inst| match (&inst.op, inst.results.as_slice()) {
            (Op::ConstCode(func), [value]) => Some((*value, *func)),
            _ => None,
        })
        .collect();
    let mut next_value = function
        .blocks
        .iter()
        .flat_map(|block| {
            let params = block.params.iter().map(|(value, _)| *value);
            let results = block
                .insts
                .iter()
                .flat_map(|inst| inst.results.iter().copied());
            params.chain(results)
        })
        .map(|value| value.index() + 1)
        .max()
        .unwrap_or(0);
    // From the last block to the first, so that a block put in after the
    // one being read moves none still to be read.
    for index in (0..function.blocks.len()).rev() {
        let Some(block) = function.blocks.get(index) else {
            continue;
        };
        let End::Switch { on, arms } = &block.end else {
            continue;
        };
        if uses.get(on) != Some(&1) {
            continue;
        }
        let Some((at, inst)) = block
            .insts
            .iter()
            .enumerate()
            .find(|(_, inst)| inst.results.as_slice() == [*on])
        else {
            continue;
        };
        let (callee, args, code) = match &inst.op {
            Op::Call { func, args } => (*func, args.clone(), None),
            Op::CallCode { code, args, .. } => match codes.get(code) {
                Some(func) => (*func, args.clone(), Some(*code)),
                None => continue,
            },
            _ => continue,
        };
        let (Some(decided), [a, b]) = (orders.get(&callee), args.as_slice()) else {
            continue;
        };
        // Where each outcome goes: the arm of its constructor.
        let mut targets: [Option<BlockId>; 3] = [None; 3];
        for (target, ctor) in targets.iter_mut().zip(decided.ctors) {
            *target = ctor.and_then(|ctor| {
                arms.iter()
                    .find(|(number, _)| *number == ctor)
                    .map(|(_, to)| *to)
            });
        }
        // Three arms take a second comparison, in a block put in right after
        // this one, where a `match` nested in an arm would have its own.
        let spare = index.saturating_add(1);
        let shift = |to: BlockId| match to.index() as usize >= spare {
            true => BlockId::new(to.index().saturating_add(1)),
            false => to,
        };
        let second = filled(targets)
            .is_some_and(|[below, same, above]| below != same && same != above && below != above);
        if second {
            targets = targets.map(|target| target.map(shift));
        }
        let spare = BlockId::new(u32::try_from(spare).unwrap_or(u32::MAX));
        let Some(tests) = tests(decided, (*a, *b), targets, spare, &mut next_value) else {
            continue;
        };
        if let Some(code) = code
            && let Some(count) = uses.get_mut(&code)
        {
            *count = count.saturating_sub(1);
        }
        if let Some((inst, end)) = tests.second {
            for block in &mut function.blocks {
                match &mut block.end {
                    End::Jump { to, .. } => *to = shift(*to),
                    End::Switch { arms, .. } => {
                        for (_, to) in arms {
                            *to = shift(*to);
                        }
                    }
                    End::Return(_) | End::TailCall { .. } | End::Unreachable => {}
                }
            }
            function.blocks.insert(
                spare.index() as usize,
                Block {
                    params: Vec::new(),
                    insts: vec![inst],
                    end,
                },
            );
        }
        let Some(block) = function.blocks.get_mut(index) else {
            continue;
        };
        block.insts.remove(at);
        block.insts.extend(tests.insts);
        block.end = tests.end;
    }
    // A code address that only the call took goes with it.
    for block in &mut function.blocks {
        block
            .insts
            .retain(|inst| match (&inst.op, inst.results.as_slice()) {
                (Op::ConstCode(_), [value]) => uses.get(value).is_none_or(|count| *count > 0),
                _ => true,
            });
    }
}

/// The target of each outcome. An outcome with no arm never happens, so it
/// goes where another does. `None` where no outcome has an arm.
fn filled(targets: [Option<BlockId>; 3]) -> Option<[BlockId; 3]> {
    let any = targets.iter().flatten().next().copied()?;
    Some(targets.map(|target| target.unwrap_or(any)))
}

/// The comparisons a `match` on an order is.
struct Tests {
    /// The comparison that ends the block of the call, if one does.
    insts: Vec<Inst>,
    /// The new end of that block.
    end: End,
    /// A second comparison, in a block of its own, and its switch.
    second: Option<(Inst, End)>,
}

/// The comparisons that send each outcome to its target. The second, when
/// there is one, is in the block `spare`. `None` where a comparison is
/// needed and the function made none to take its variant from.
fn tests(
    decided: &Decides,
    (a, b): (ValueId, ValueId),
    targets: [Option<BlockId>; 3],
    spare: BlockId,
    next_value: &mut u32,
) -> Option<Tests> {
    let Some([below, same, above]) = filled(targets) else {
        return Some(Tests {
            insts: Vec::new(),
            end: End::Unreachable,
            second: None,
        });
    };
    let mut test = |outcome: Outcome, yes: BlockId, no: BlockId| -> Option<(Inst, End)> {
        let less = match decided.signed {
            Some(true) => Some(Compare::LessSigned),
            Some(false) => Some(Compare::LessUnsigned),
            None => None,
        };
        let (op, x, y) = match outcome {
            Outcome::Same => (Compare::Equal, a, b),
            Outcome::Below => (less?, a, b),
            Outcome::Above => (less?, b, a),
        };
        let result = ValueId::new(*next_value);
        *next_value = next_value.saturating_add(1);
        let inst = Inst {
            results: vec![result],
            op: Op::IntCompare {
                op,
                ty: decided.ty,
                a: x,
                b: y,
                dec: decided.dec?,
            },
        };
        // Constructor 0 of a comparison is the one it holds for.
        let end = End::Switch {
            on: result,
            arms: vec![(0, yes), (1, no)],
        };
        Some((inst, end))
    };
    let one = |(inst, end): (Inst, End)| Tests {
        insts: vec![inst],
        end,
        second: None,
    };
    if below == same && same == above {
        return Some(Tests {
            insts: Vec::new(),
            end: End::Jump {
                to: below,
                args: Vec::new(),
            },
            second: None,
        });
    }
    if below == above {
        return test(Outcome::Same, same, below).map(one);
    }
    if same == above {
        return test(Outcome::Below, below, same).map(one);
    }
    if below == same {
        return test(Outcome::Above, above, below).map(one);
    }
    let (inst, end) = test(Outcome::Same, same, spare)?;
    let second = test(Outcome::Above, above, below)?;
    Some(Tests {
        insts: vec![inst],
        end,
        second: Some(second),
    })
}
