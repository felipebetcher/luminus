//! The facts of a function, read from the types of its instance alone: that
//! it returns, and what each address it takes is.
//!
//! **`total`.** A definition ends unless it may not end (`lang.md` 2.8): it
//! has an `unbounded` loop in it, or mentions a definition that may not end.
//! The checker answers that for every global, and a lambda or a local
//! function takes the answer of the definition it is written in. That is
//! where `total` starts, and it is not enough: 2.8 counts a loop against the
//! caller that mentions it, so `apply(f, x) { f(x) }` ends for the checker
//! and still never returns when `f` does not. Nor does a call of `exit`
//! return. So [`settle`] reads the whole program once every function is
//! built: a function stays total only when everything it calls is a total
//! function or a symbol that returns, and it calls nothing through a code
//! address.
//!
//! **An address** has what its own type says (`lang.md` 2.10). A `Pointer` is
//! never null, wherever it sits among the leaves of a parameter, and a
//! result that is one `Pointer` is never null either. No
//! signature says what may be done through it, since the right to use it is
//! a token (`lang.md` 5). The body says it: where every use of the cells
//! behind a binder that is a `Pointer` goes through that binder, it is
//! `noalias`; where nothing writes through it, `readonly` too; and where
//! the function holds an access to its own cell from entry to exit, it is
//! `dereferenceable` for the size of that cell. The walk of the core that
//! finds this is the table `lus_elab::alias` writes and `lus_kernel::alias`
//! checks, and nothing is written where it
//! is silent. The cell of a binder given back in place is there for the
//! whole call, so its address is `dereferenceable` for the size of what it
//! holds. A size is the target's, so it is settled with the layouts.
//!
//! **A power of two.** A word whose value a proof beside it says is
//! `power_of_two(k)` has one bit set: a parameter of the function, or a field of a
//! record it takes, next to a binder or a field of type `Equal(natural(x), power_of_two(k))`.
//! The proof is erased and the word is not, so LLVM is told at the entry
//! (`llvm::facts`), where it turns a remainder by the word into a mask.

use lus_core::eval::Cx;
use lus_core::value::{Elim, Head, UnfoldHead, Value};
use lus_term::check::CheckInfo;
use lus_term::ids::{GlobalId, Lvl};
use lus_term::library::Known;
use lus_term::signature::{self, Compile};

use crate::layout::{Layouts, Target};
use crate::rir::{
    End, FuncId, Function, FunctionFacts, Inlining, Lay, Op, ParamFacts, Program, Ty,
};

/// What the type of one leaf of a parameter says of it.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum LeafFact {
    /// No address, or one nothing is known of.
    None,
    /// A `Pointer`: never null, and nothing is known of the cell behind it, since
    /// the right to use it is a token (`lang.md` 5).
    Address,
    /// The cell of a binder given back in place: never null, and a cell of
    /// this layout behind it for the whole call.
    Cell(Lay),
    /// An unsigned integer that a proof beside it says is a power of two.
    PowerOfTwo,
    /// A `Pointer` whose cells the function reaches through it alone
    /// (`lang.md` 5): never null, and `noalias`.
    Alone {
        /// Nothing writes through it.
        readonly: bool,
        /// The layout of its own cell, when the function holds an access to
        /// it from entry to exit and the cell has a size that is known.
        cell: Option<Lay>,
    },
}

/// The instance whose facts are asked, as the lowering of its body has it.
#[derive(Clone, Copy)]
pub struct FactsOf<'a> {
    /// What the checker inferred of the program.
    pub info: &'a CheckInfo,
    /// The definition the instance is of.
    pub global: GlobalId,
    /// The leaves of each binder of the signature, empty for one that has
    /// none, in order. Their concatenation is the parameters of the function.
    pub params: &'a [Vec<Ty>],
    /// What each of those leaves is, in the same order.
    pub kinds: &'a [Vec<LeafFact>],
    /// The leaves the function gives back.
    pub results: &'a [Ty],
    /// What each of those is, in the same order, or nothing.
    pub result_kinds: &'a [LeafFact],
    /// How the definition is compiled, as its attributes ask (`lang.md`
    /// 2.2): every instance of it is.
    pub compile: Compile,
}

/// A `dereferenceable` fact that waits for the layouts of the target: the
/// function, the parameter, and what its cell holds.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Sized {
    /// The function.
    pub func: FuncId,
    /// The number of the parameter among the function's.
    pub param: usize,
    /// What the cell behind it holds.
    pub lay: Lay,
}

/// Whether the checker says a definition ends (`lang.md` 2.8), which is
/// where `total` starts before [`settle`] reads what it calls. A global the
/// table does not reach is not known to end.
pub fn total(info: &CheckInfo, global: GlobalId) -> bool {
    info.may_not_end.get(global.index() as usize) == Some(&false)
}

/// The facts of the function of one instance: where `total` starts,
/// `nonnull` on each address its types give, and `noalias` and `readonly`
/// on each the body reaches its cells through alone; with the sizes of the cells
/// behind them that wait for the target, by the number of the parameter. What
/// the attributes of the definition ask is carried along.
pub fn facts_of(of: &FactsOf<'_>) -> (FunctionFacts, Vec<(usize, Lay)>) {
    let width: usize = of.params.iter().map(Vec::len).sum();
    let mut params = vec![ParamFacts::default(); width];
    let mut sized = Vec::new();
    let mut at = 0usize;
    for (tys, kinds) in of.params.iter().zip(of.kinds.iter()) {
        // A binder whose kinds do not match its leaves gets no fact, which
        // is always sound.
        if tys.len() == kinds.len() {
            for (place, (ty, kind)) in tys.iter().zip(kinds.iter()).enumerate() {
                let index = at.saturating_add(place);
                let (lay, alone, readonly) = match kind {
                    LeafFact::None => continue,
                    LeafFact::PowerOfTwo => {
                        if Ty::INTEGERS.contains(ty)
                            && let Some(param) = params.get_mut(index)
                        {
                            param.power_of_two = true;
                        }
                        continue;
                    }
                    LeafFact::Address => (None, false, false),
                    LeafFact::Cell(lay) => (Some(lay), false, false),
                    LeafFact::Alone { readonly, cell } => (cell.as_ref(), true, *readonly),
                };
                if *ty != Ty::Ptr {
                    continue;
                }
                if let Some(param) = params.get_mut(index) {
                    param.nonnull = true;
                    param.noalias = alone;
                    param.readonly = readonly;
                }
                if let Some(lay) = lay {
                    sized.push((index, lay.clone()));
                }
            }
        }
        at = at.saturating_add(tys.len());
    }
    // A `Pointer` is never null, and so neither is a result that is one
    // (`lang.md` 5). A result of several leaves is a struct, which carries
    // no attribute.
    let nonnull_result = of.results == [Ty::Ptr] && of.result_kinds == [LeafFact::Address];
    let facts = FunctionFacts {
        total: total(of.info, of.global),
        params,
        nonnull_result,
        inline: match of.compile.inline {
            signature::Inlining::Default => Inlining::Default,
            signature::Inlining::Always => Inlining::Always,
            signature::Inlining::Never => Inlining::Never,
        },
        cold: of.compile.cold,
    };
    (facts, sized)
}

/// The variable a type says is a power of two: `Equal(natural(x), power_of_two(k))`, either
/// way round, with `x` a variable. `nat` is the value of an unsigned integer
/// (`fixed_integers.lus`), so `x` has one bit set.
pub fn power_of_two<'r>(cx: &Cx<'r>, ty: &Value<'r>) -> Option<Lvl> {
    let builtins = cx.signature().builtins();
    let Value::TypeCon(former, args, ..) = ty else {
        return None;
    };
    if builtins.type_con(Known::PreludeEqual) != Some(*former) {
        return None;
    }
    let [_, left, right] = args.as_ref() else {
        return None;
    };
    let nat = builtins.global(Known::FixedIntegersNatural)?;
    let pow2 = builtins.global(Known::PreludePowerOfTwo)?;
    let value_of = |side: &Value<'r>| match applied(side) {
        Some((id, [_, x])) if id == nat => match x {
            Value::Rigid(Head::Var(level), spine) if spine.as_slice().is_empty() => Some(*level),
            _ => None,
        },
        _ => None,
    };
    let is_power = |side: &Value<'r>| matches!(applied(side), Some((id, [_])) if id == pow2);
    if is_power(right) {
        value_of(left)
    } else if is_power(left) {
        value_of(right)
    } else {
        None
    }
}

/// A global and what it is applied to, whether it unfolds or not.
fn applied<'a, 'r>(value: &'a Value<'r>) -> Option<(GlobalId, &'a [Value<'r>])> {
    let (id, spine) = match value {
        Value::Rigid(Head::Global(id, ..), spine)
        | Value::Unfold(UnfoldHead::Global(id, ..), spine, _) => (*id, spine),
        _ => return None,
    };
    match spine.as_slice() {
        [Elim::App(args)] => Some((id, args.as_ref())),
        _ => None,
    }
}

// ---- the whole program -------------------------------------------------------

/// The C symbols that return to their caller. `exit` does not.
const RETURNS: [&str; 8] = [
    "puts", "putchar", "malloc", "realloc", "free", "memmove", "memcpy", "memset",
];

/// What the blocks of one function call.
struct Calls {
    /// The functions called by `call` or `tailcall`, by index.
    funcs: Vec<usize>,
    /// The names of the C symbols called.
    symbols: Vec<String>,
    /// A call through a code address: it may go to any function.
    code: bool,
}

/// Settles the facts that depend on the functions a function calls, and on
/// the target, once every function of the program is built.
///
/// `total` is kept only where it holds of every callee: the greatest set of
/// functions that the checker says end, that call only functions of the set
/// and symbols that return, and that call nothing through a code address.
/// Each of `sized` becomes `dereferenceable` for the size of its cell on
/// `target`.
pub fn settle(program: &mut Program, sized: &[Sized], target: Target) {
    let calls: Vec<Calls> = program
        .functions
        .iter()
        .map(|function| calls_of(program, function))
        .collect();
    let mut total: Vec<bool> = program
        .functions
        .iter()
        .map(|function| function.facts.total)
        .collect();
    // Each turn drops at least one function or ends, so this ends.
    loop {
        let mut dropped = false;
        for (index, called) in calls.iter().enumerate() {
            if !total.get(index).copied().unwrap_or(false) {
                continue;
            }
            let holds = !called.code
                && called
                    .symbols
                    .iter()
                    .all(|name| RETURNS.contains(&name.as_str()))
                && called
                    .funcs
                    .iter()
                    .all(|callee| total.get(*callee).copied().unwrap_or(false));
            if !holds && let Some(slot) = total.get_mut(index) {
                *slot = false;
                dropped = true;
            }
        }
        if !dropped {
            break;
        }
    }
    // A program with no layout on the target is refused after this, so it
    // needs no size.
    let layouts = Layouts::new(program, target).ok();
    for one in sized {
        let index = one.func.index() as usize;
        let Some(size) = layouts
            .as_ref()
            .and_then(|layouts| layouts.of_lay(&one.lay))
            .map(|found| found.size)
        else {
            continue;
        };
        if let Some(param) = program
            .functions
            .get_mut(index)
            .and_then(|function| function.facts.params.get_mut(one.param))
        {
            param.dereferenceable = size;
        }
    }
    for (index, function) in program.functions.iter_mut().enumerate() {
        function.facts.total = total.get(index).copied().unwrap_or(false);
        // Facts that say nothing come out empty, so a program has one form.
        if function
            .facts
            .params
            .iter()
            .all(|param| *param == ParamFacts::default())
        {
            function.facts.params.clear();
        }
    }
}

/// What the blocks of a function call.
fn calls_of(program: &Program, function: &Function) -> Calls {
    let mut calls = Calls {
        funcs: Vec::new(),
        symbols: Vec::new(),
        code: false,
    };
    for block in &function.blocks {
        for inst in &block.insts {
            match &inst.op {
                Op::Call { func, .. } => calls.funcs.push(func.index() as usize),
                Op::CallCode { .. } => calls.code = true,
                // What another thread does, and whether it ends, is as
                // little known here as what a code address names.
                Op::ThreadCreate { .. } | Op::ThreadJoin { .. } => calls.code = true,
                Op::CallSymbol { symbol, .. } => {
                    let name = program
                        .symbols
                        .get(symbol.index() as usize)
                        .map(|symbol| symbol.name.clone())
                        // A symbol the program does not hold is one nothing
                        // is known of.
                        .unwrap_or_default();
                    calls.symbols.push(name);
                }
                _ => {}
            }
        }
        if let End::TailCall { func, .. } = &block.end {
            calls.funcs.push(func.index() as usize);
        }
    }
    calls
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_address_reached_alone_is_noalias_and_its_cell_is_sized() {
        let info = CheckInfo {
            may_not_end: vec![false],
            ..CheckInfo::default()
        };
        let lay = Lay::Leaf(Ty::I64);
        let kinds = vec![
            vec![LeafFact::Address],
            vec![LeafFact::None],
            vec![LeafFact::Alone {
                readonly: true,
                cell: None,
            }],
            vec![LeafFact::Alone {
                readonly: false,
                cell: Some(lay.clone()),
            }],
        ];
        let params = vec![vec![Ty::Ptr], vec![Ty::I64], vec![Ty::Ptr], vec![Ty::Ptr]];
        let (facts, sized) = facts_of(&FactsOf {
            info: &info,
            global: GlobalId::new(0),
            params: &params,
            kinds: &kinds,
            results: &[],
            result_kinds: &[],
            compile: Compile::default(),
        });
        let plain = ParamFacts {
            nonnull: true,
            ..ParamFacts::default()
        };
        assert_eq!(
            facts.params,
            vec![
                plain,
                ParamFacts::default(),
                ParamFacts {
                    noalias: true,
                    readonly: true,
                    ..plain
                },
                ParamFacts {
                    noalias: true,
                    ..plain
                },
            ]
        );
        assert_eq!(sized, vec![(3, lay)]);
    }

    #[test]
    fn a_result_that_is_one_ref_is_never_null() {
        let info = CheckInfo::default();
        let said = |results: &[Ty], result_kinds: &[LeafFact]| {
            facts_of(&FactsOf {
                info: &info,
                global: GlobalId::new(0),
                params: &[],
                kinds: &[],
                results,
                result_kinds,
                compile: Compile::default(),
            })
            .0
            .nonnull_result
        };
        assert!(said(&[Ty::Ptr], &[LeafFact::Address]));
        // An address nothing is known of, and a struct of two leaves.
        assert!(!said(&[Ty::Ptr], &[LeafFact::None]));
        assert!(!said(&[Ty::Ptr], &[]));
        assert!(!said(
            &[Ty::Ptr, Ty::I64],
            &[LeafFact::Address, LeafFact::None]
        ));
    }

    #[test]
    fn a_definition_the_table_does_not_reach_is_not_total() {
        let info = CheckInfo {
            may_not_end: vec![false, true],
            ..CheckInfo::default()
        };
        assert!(total(&info, GlobalId::new(0)));
        assert!(!total(&info, GlobalId::new(1)));
        assert!(!total(&info, GlobalId::new(2)));
    }
}
