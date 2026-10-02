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
//! **An address** has what its own type says (`lang.md` 2.10 and 4.6). A
//! `Ref`, a `Ptr`, a `ref` and a `mut` are never null, wherever they sit among
//! the leaves of a parameter. Nothing else is written of a `Ref`: no
//! signature says what may be done through it (`lang.md` 5). The cell of a `ref` or a `mut` is there for the
//! whole call, so it is `dereferenceable` for the size of what it holds when
//! that has a closed layout. The cell of an owned `Ptr` is there too, until
//! something frees it: it is `dereferenceable` only in a function that may
//! free nothing, which [`settle`] finds. The size is the target's, so it is
//! settled with the layouts. `noalias` and `readonly` are never written: a
//! `ref` may stand beside another `ref` of the same cell, and a reader may
//! reach a cell another parameter writes through.

use lus_core::check::CheckInfo;
use lus_core::ids::GlobalId;

use crate::layout::{Layouts, Target};
use crate::rir::{End, FuncId, Function, FunctionFacts, Lay, Op, ParamFacts, Program, Ty};

/// What the type of one leaf of a parameter says of it.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum LeafFact {
    /// No address, or one nothing is known of.
    None,
    /// An owned `Ptr`: never null, and a cell of this layout behind it when
    /// what it points to has a closed one.
    Owned(Option<Lay>),
    /// A `Ref`: never null, and nothing is known of the cell behind it, since
    /// the right to use it is a token (`lang.md` 5).
    Address,
    /// A `ref` or a `mut`: never null, and a cell of this layout behind it
    /// for the whole call when what it lends has a closed one.
    Lent(Option<Lay>),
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
}

/// A `dereferenceable` fact that waits for the layouts of the target: the
/// function, the parameter, what its cell holds, and whether the cell is
/// owned, so that a function that may free loses it.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Sized {
    /// The function.
    pub func: FuncId,
    /// The number of the parameter among the function's.
    pub param: usize,
    /// What the cell behind it holds.
    pub lay: Lay,
    /// The address is an owned `Ptr`, not a lend.
    pub owned: bool,
}

/// Whether the checker says a definition ends (`lang.md` 2.8), which is
/// where `total` starts before [`settle`] reads what it calls. A global the
/// table does not reach is not known to end.
pub fn total(info: &CheckInfo, global: GlobalId) -> bool {
    info.may_not_end.get(global.index() as usize) == Some(&false)
}

/// The facts of the function of one instance: where `total` starts, and
/// `nonnull` on each address its types give; with the sizes of the cells
/// behind them that wait for the target, by the number of the parameter.
pub fn facts_of(of: &FactsOf<'_>) -> (FunctionFacts, Vec<(usize, Lay, bool)>) {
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
                let (lay, owned) = match kind {
                    LeafFact::None => continue,
                    LeafFact::Address => (&None, false),
                    LeafFact::Owned(lay) => (lay, true),
                    LeafFact::Lent(lay) => (lay, false),
                };
                if *ty != Ty::Ptr {
                    continue;
                }
                if let Some(param) = params.get_mut(index) {
                    param.nonnull = true;
                }
                if let Some(lay) = lay {
                    sized.push((index, lay.clone(), owned));
                }
            }
        }
        at = at.saturating_add(tys.len());
    }
    let facts = FunctionFacts {
        total: total(of.info, of.global),
        params,
    };
    (facts, sized)
}

// ---- the whole program -------------------------------------------------------

/// The C symbols that return to their caller. `exit` does not.
const RETURNS: [&str; 7] = [
    "puts", "putchar", "malloc", "realloc", "free", "memmove", "memcpy",
];

/// The C symbols that free nothing. Any other may, since a symbol a program
/// declares is C code the lowering cannot look into.
const FREES_NOTHING: [&str; 6] = ["puts", "putchar", "malloc", "memmove", "memcpy", "exit"];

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
/// "May free" is the least set of functions that call `free` or `realloc`,
/// call through a code address, or call a function of the set. Each of
/// `sized` becomes `dereferenceable` for the size of its cell on `target`,
/// except an owned `Ptr` of a function that may free: LLVM reads that fact
/// for the whole call.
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
    let mut frees = vec![false; calls.len()];
    // Each turn adds at least one function or ends, so this ends.
    loop {
        let mut added = false;
        for (index, called) in calls.iter().enumerate() {
            if frees.get(index).copied().unwrap_or(true) {
                continue;
            }
            let may = called.code
                || called
                    .symbols
                    .iter()
                    .any(|name| !FREES_NOTHING.contains(&name.as_str()))
                || called
                    .funcs
                    .iter()
                    .any(|callee| frees.get(*callee).copied().unwrap_or(true));
            if may && let Some(slot) = frees.get_mut(index) {
                *slot = true;
                added = true;
            }
        }
        if !added {
            break;
        }
    }
    // A program with no layout on the target is refused after this, so it
    // needs no size.
    let layouts = Layouts::new(program, target).ok();
    for one in sized {
        let index = one.func.index() as usize;
        if one.owned && frees.get(index).copied().unwrap_or(true) {
            continue;
        }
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
