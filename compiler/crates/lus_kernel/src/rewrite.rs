//! Rules of computation (`lang.md` 1.5). A definition with a body whose type
//! is a function to `Computes(T, lhs, rhs)` of the prelude, with `lhs` a
//! call of a global, is a rule: where two values are found different and
//! one of them matches `lhs`, it is read as `rhs` at the values the match
//! binds, and the two are compared again. A parameter of the lemma met once
//! in `lhs` binds what stands there; met again, it matches where the two
//! values convert. A constructor, a literal and a call of a global match
//! what is written with them. Only a rule whose lemma the kernel checked
//! before the definition it checks now is read. The lemma proves each
//! rule, so each reading is a true equation.

use std::cell::RefCell;

use lus_core::ids::{GlobalId, IdMap, Ix, Lvl, TermId};
use lus_core::library::Known;
use lus_core::signature::GlobalKind;
use lus_core::store::Terms;
use lus_core::term::Term;

use crate::conv::Answer;
use crate::eval::eval;
use crate::value::{Elim, Env, Value, ValueKind};
use crate::{Kernel, Refusal};

/// A rule, as its lemma states it.
#[derive(Clone, Copy)]
struct Rule {
    lemma: GlobalId,
    binders: u32,
    lhs: TermId,
    rhs: TermId,
}

thread_local! {
    /// The rules of the signature last read, by the head of their left
    /// side, with the address of that signature and how many of its globals
    /// were read.
    static RULES: RefCell<(usize, u32, IdMap<GlobalId, Vec<Rule>>)> =
        RefCell::new((0, 0, IdMap::default()));
}

/// The rule the global `id` states, if any.
fn rule_of<S: Terms>(kernel: &Kernel<'_, S>, id: GlobalId) -> Option<(GlobalId, Rule)> {
    let computes = kernel.signature.builtins().global(Known::PreludeComputes)?;
    let decl = kernel.signature.global(id)?;
    if decl.kind != GlobalKind::Def || decl.body().is_none() || id == computes {
        return None;
    }
    let store = kernel.store;
    let (binders, result) = match store.term(decl.ty)? {
        Term::Pi(telescope, result, _) => (store.telescope_len(telescope), result),
        _ => (0, decl.ty),
    };
    let Term::App(callee, args) = store.term(result)? else {
        return None;
    };
    if !matches!(store.term(callee)?, Term::Global(id, _) if id == computes) {
        return None;
    }
    let [_, lhs, rhs] = store.terms(args) else {
        return None;
    };
    let Term::App(head, _) = store.term(*lhs)? else {
        return None;
    };
    let Term::Global(head, ..) = store.term(head)? else {
        return None;
    };
    Some((
        head,
        Rule {
            lemma: id,
            binders,
            lhs: *lhs,
            rhs: *rhs,
        },
    ))
}

/// The rules at `head` whose lemmas come before the definition checked now.
fn rules_at<S: Terms>(kernel: &Kernel<'_, S>, head: GlobalId) -> Vec<Rule> {
    let address = kernel.signature as *const _ as usize;
    let count = kernel.signature.global_count();
    RULES.with(|table| {
        let mut table = table.borrow_mut();
        // Every global below the one checked now was checked before it, with
        // its body, so a global read once is read for good.
        let now = kernel.global.index().min(count);
        if table.0 != address || count < table.1 {
            *table = (address, 0, IdMap::default());
        }
        for index in table.1..now {
            if let Some((at, rule)) = rule_of(kernel, GlobalId::new(index)) {
                table.2.entry(at).or_default().push(rule);
            }
        }
        table.1 = table.1.max(now);
        table
            .2
            .get(&head)
            .map(|rules| {
                rules
                    .iter()
                    .filter(|rule| rule.lemma.index() < now)
                    .copied()
                    .collect()
            })
            .unwrap_or_default()
    })
}

/// The callee and the arguments of a call of a global.
fn call(value: &Value) -> Option<(GlobalId, &[Value])> {
    match value.kind() {
        ValueKind::Global(id, spine, ..) => match spine.as_slice() {
            [Elim::App(args)] => Some((*id, args.as_slice())),
            _ => None,
        },
        _ => None,
    }
}

/// `value` read once by a rule it matches, or `None`. `same` compares two
/// values met at one parameter.
///
/// # Called by
///
/// `crate::conv::compare_values`.
pub(crate) fn read<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    value: &Value,
    same: fn(&mut Kernel<'_, S>, Lvl, &Value, &Value) -> Result<Answer, Refusal>,
) -> Result<Option<Value>, Refusal> {
    let Some((head, _)) = call(value) else {
        return Ok(None);
    };
    for rule in rules_at(kernel, head) {
        let mut bound: Vec<Option<Value>> = vec![None; rule.binders as usize];
        if !matches(kernel, depth, &rule, rule.lhs, value, &mut bound, same)? {
            continue;
        }
        let Some(values) = bound.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        return eval(kernel, &Env::new().extend(&values), rule.rhs).map(Some);
    }
    Ok(None)
}

fn matches<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    rule: &Rule,
    pattern: TermId,
    value: &Value,
    bound: &mut Vec<Option<Value>>,
    same: fn(&mut Kernel<'_, S>, Lvl, &Value, &Value) -> Result<Answer, Refusal>,
) -> Result<bool, Refusal> {
    let Some(node) = kernel.store.term(pattern) else {
        return Ok(false);
    };
    match node {
        Term::Var(Ix(ix)) => {
            let place = rule.binders.saturating_sub(1).saturating_sub(ix) as usize;
            match bound.get(place).cloned() {
                Some(None) => {
                    bound[place] = Some(value.clone());
                    Ok(true)
                }
                Some(Some(earlier)) => Ok(same(kernel, depth, &earlier, value)? == Answer::Equal),
                None => Ok(false),
            }
        }
        Term::Nat(_) => {
            let literal = eval(kernel, &Env::new(), pattern)?;
            Ok(same(kernel, depth, &literal, value)? == Answer::Equal)
        }
        Term::Ctor(ctor) => Ok(matches!(value.kind(), ValueKind::Ctor(found, _) if *found == ctor)),
        Term::App(callee, args) => {
            let found: Vec<Value> = match (kernel.store.term(callee), value.kind()) {
                (Some(Term::Ctor(ctor)), ValueKind::Ctor(found, held)) if *found == ctor => {
                    held.as_slice().to_vec()
                }
                (Some(Term::Global(id, ..)), _) => match call(value) {
                    Some((found, held)) if found == id => held.to_vec(),
                    _ => return Ok(false),
                },
                _ => return Ok(false),
            };
            let args = kernel.store.terms(args).to_vec();
            if args.len() != found.len() {
                return Ok(false);
            }
            for (arg, held) in args.iter().zip(&found) {
                if !matches(kernel, depth, rule, *arg, held, bound, same)? {
                    return Ok(false);
                }
            }
            Ok(true)
        }
        _ => Ok(false),
    }
}
