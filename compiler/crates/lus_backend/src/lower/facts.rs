//! The facts of a function, read from the types of its instance alone: that
//! it returns.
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
//! **An address** gets no fact. Nothing in the types of a parameter says how
//! many bytes are there to read, or that the address is not null, so every
//! fact about an address is off, which is always sound. The runtime IR
//! refuses a fact on a parameter that is not an address, and none is given.

use lus_core::check::CheckInfo;
use lus_core::ids::GlobalId;

use crate::rir::{End, Function, FunctionFacts, Op, ParamFacts, Program, Ty};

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
}

/// Whether the checker says a definition ends (`lang.md` 2.8), which is
/// where `total` starts before [`settle`] reads what it calls. A global the
/// table does not reach is not known to end.
pub fn total(info: &CheckInfo, global: GlobalId) -> bool {
    info.may_not_end.get(global.index() as usize) == Some(&false)
}

/// The facts of the function of one instance: where `total` starts, and no
/// fact on any parameter.
pub fn facts_of(of: &FactsOf<'_>) -> FunctionFacts {
    let width: usize = of.params.iter().map(Vec::len).sum();
    FunctionFacts {
        total: total(of.info, of.global),
        params: vec![ParamFacts::default(); width],
    }
}

// ---- the whole program -------------------------------------------------------

/// The C symbols that return to their caller. `exit` does not.
const RETURNS: [&str; 5] = ["puts", "putchar", "malloc", "free", "memmove"];

/// The C symbols that free nothing. Any other may, since a symbol a program
/// declares is C code the lowering cannot look into.
const FREES_NOTHING: [&str; 5] = ["puts", "putchar", "malloc", "memmove", "exit"];

/// What the blocks of one function call.
struct Calls {
    /// The functions called by `call` or `tailcall`, by index.
    funcs: Vec<usize>,
    /// The names of the C symbols called.
    symbols: Vec<String>,
    /// A call through a code address: it may go to any function.
    code: bool,
}

/// Settles the facts that depend on the functions a function calls, once
/// every function of the program is built.
///
/// `total` is kept only where it holds of every callee: the greatest set of
/// functions that the checker says end, that call only functions of the set
/// and symbols that return, and that call nothing through a code address.
/// "May free" is the least set of functions that call `free`, call through a
/// code address, or call a function of the set, and a function of it loses
/// every `dereferenceable`: LLVM reads that fact for the whole call.
pub fn settle(program: &mut Program) {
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
    for (index, function) in program.functions.iter_mut().enumerate() {
        function.facts.total = total.get(index).copied().unwrap_or(false);
        if frees.get(index).copied().unwrap_or(true) {
            for param in &mut function.facts.params {
                param.dereferenceable = 0;
            }
        }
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
