//! Rules of computation (`lang.md` 1.5). A definition with a body whose type
//! is a function to `Computes(T, lhs, rhs)` of the prelude, with `lhs` a
//! call of a global, is a rule: where two values are found different and
//! one of them matches `lhs`, it is read as `rhs` at the values the match
//! binds, and the two are compared again. A parameter of the lemma met once
//! in `lhs` binds what stands there; met again, it matches where the two
//! values convert. A constructor, a literal and a call of a global match
//! what is written with them. Only a rule whose lemma is declared before
//! the definition checked now is read, and only one whose lemma reaches
//! nothing declared after it: so no proof rests on the rule it proves. The
//! lemma proves each rule, so each reading is a true equation.

use lus_term::ids::{CtorId, GlobalId, IdMap, Ix, Lvl, TermId};
use lus_term::library::Known;
use lus_term::signature::GlobalKind;
use lus_term::store::Terms;
use lus_term::term::Term;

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

/// The rules of the signature by the head of their left side: those of the
/// globals below `scanned`. The kernel checks the globals in order, each
/// with its body, so a global read once is read for good.
#[derive(Default)]
pub(crate) struct Rules {
    scanned: u32,
    at: IdMap<GlobalId, Vec<Rule>>,
}

/// The rule the global `id` states, if any. A lemma that reaches a global
/// declared after it states none (`lang.md` 1.5).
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
    if reaches_after(kernel, id) {
        return None;
    }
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

/// Whether the lemma `id` reaches a global declared after it: through its
/// type and its body, the types and bodies of the globals they name, and
/// the type formers they name, each read once. A rule computes only in a
/// definition declared after its lemma, so a lemma that reaches none could
/// rest on its own rule only through one that does (`lang.md` 1.5).
///
/// # Cost
///
/// One [`crate::mentions`] of each global and one
/// [`crate::former_mentions`] of each type former it reaches: linear in the
/// terms they hold. Each lemma is asked once, when the table of rules
/// reaches it.
///
/// # Mirrors
///
/// `lus_core::rewrite::reached_after`, the same reach (`lang.md` 1.5).
fn reaches_after<S: Terms>(kernel: &Kernel<'_, S>, id: GlobalId) -> bool {
    use std::collections::BTreeSet;
    let (store, signature) = (kernel.store, kernel.signature);
    let mut globals = BTreeSet::from([id]);
    let mut formers = BTreeSet::new();
    let mut todo = vec![crate::mentions(store, signature, id)];
    while let Some(found) = todo.pop() {
        for global in found.globals {
            if global.index() > id.index() {
                return true;
            }
            if globals.insert(global) {
                todo.push(crate::mentions(store, signature, global));
            }
        }
        for former in found.formers {
            if formers.insert(former) {
                todo.push(crate::former_mentions(store, signature, former));
            }
        }
    }
    false
}

/// The rules at `head` whose lemmas come before the definition checked now.
///
/// # Cost
///
/// One read of each global checked since the last call, and one look in
/// the table.
fn rules_at<S: Terms>(kernel: &mut Kernel<'_, S>, head: GlobalId) -> Vec<Rule> {
    let now = kernel.global.index().min(kernel.signature.global_count());
    for index in kernel.rules.scanned..now {
        if let Some((at, rule)) = rule_of(kernel, GlobalId::new(index)) {
            kernel.rules.at.entry(at).or_default().push(rule);
        }
    }
    kernel.rules.scanned = kernel.rules.scanned.max(now);
    kernel
        .rules
        .at
        .get(&head)
        .map(|rules| {
            rules
                .iter()
                .filter(|rule| rule.lemma.index() < now)
                .copied()
                .collect()
        })
        .unwrap_or_default()
}

/// A value written with a constructor, as that constructor and what it
/// holds. A closed `Natural` is `.Zero`, or `.Successor` of the number
/// before it (`lang.md` 2.11), so a pattern of either matches a literal.
///
/// # Cost
///
/// A copy of what a constructor holds; for a number, one subtraction.
fn written<S: Terms>(kernel: &Kernel<'_, S>, value: &Value) -> Option<(CtorId, Vec<Value>)> {
    match value.kind() {
        ValueKind::Ctor(ctor, held, ..) => Some((*ctor, held.as_slice().to_vec())),
        ValueKind::Nat(number) => {
            let builtins = kernel.signature.builtins();
            if *number == num_bigint::BigUint::ZERO {
                return Some((builtins.ctor(Known::PreludeNaturalZero)?, Vec::new()));
            }
            let before = Value::new(ValueKind::Nat(number - 1u32));
            Some((builtins.ctor(Known::PreludeNaturalSuccessor)?, vec![before]))
        }
        _ => None,
    }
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

/// `value` read once by a rule of computation it matches, or `None`, for a
/// reader that meets a call where it is stuck, as the reading of a goal of
/// `lang.md` 3.1 meets an atom. A parameter met twice matches where its two
/// values convert in full.
///
/// # Cost
///
/// That of [`read`].
///
/// # Mirrors
///
/// `lus_core::conv::rewrite::read_by_rule` reads the same, from `lang.md`
/// 1.5.
pub(crate) fn read_by_rule<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    value: &Value,
) -> Result<Option<Value>, Refusal> {
    read(kernel, depth, value, crate::conv::full)
}

/// `value` read once by a rule it matches, or `None`. `same` compares two
/// values met at one parameter.
///
/// # Cost
///
/// One look in the index of the rules at the head of the call, and for each
/// rule there one walk of its left side against the value, each repeated
/// parameter compared by `same`; one evaluation of the right side that
/// matched.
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
        Term::Ctor(ctor, ..) => Ok(written(kernel, value).is_some_and(|(found, _)| found == ctor)),
        Term::App(callee, args) => {
            let found: Vec<Value> = match (kernel.store.term(callee), written(kernel, value)) {
                (Some(Term::Ctor(ctor, ..)), Some((found, held))) if found == ctor => held,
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
