//! The facts of products (`lang.md` 3.1, "The facts of products").
//!
//! A product of two terms that are not literals is read as their expansion,
//! and each product of unknowns is an unknown of its own. The linear search
//! knows nothing of what such an unknown is a product of, so where it finds
//! a model that gives a product another value than its factors give, the
//! search states a fixed set of facts that every product satisfies and
//! decides again, once:
//!
//! - (a) each fact that names a factor or a product, times each proper
//!   divisor of each product;
//! - (b) for each product `x * y`, each bound of `x` times each bound of `y`,
//!   a bound being a fact that names one unknown, or the `x >= 0` it carries.
//!
//! Each is the product of two facts at least zero, so it holds, and a
//! certificate derives each one it reads with a `Multiply` step. The set is
//! read off the problem, so no outcome depends on what the search met first:
//! a model that gives every product its value meets every one of them.
//!
//! These are the rules Rocq's `nia` and Mathlib's `nlinarith` add, kept to
//! what a fact in hand and the products of the problem name (`rationale.md`
//! 3.1).

use std::collections::{BTreeMap, BTreeSet};

use lus_term::arith::certificate::{Certificate, EndAt, FactRef};
use lus_term::arith::linear::{BigInt, Linear, Unknown};
use lus_term::arith::problem::{Problem, Sort};
use lus_term::arith::rational::Rational;

/// True when every product of the integer sort has, in `values`, the
/// product of the values of its factors.
pub fn consistent(problem: &Problem, values: &[Rational]) -> bool {
    problem.products.iter().all(|product| {
        if problem.sort(product.unknown) != Sort::Integer {
            return true;
        }
        let mut made = Rational::one();
        for factor in &product.factors {
            match values.get(factor.0 as usize) {
                Some(value) => made = made.times(value),
                None => return false,
            }
        }
        values.get(product.unknown.0 as usize) == Some(&made)
    })
}

/// `values` with each product of the integer sort set to the product of the
/// values of its factors.
pub fn repaired(problem: &Problem, values: &[Rational]) -> Vec<Rational> {
    let mut fixed = values.to_vec();
    for product in &problem.products {
        if problem.sort(product.unknown) != Sort::Integer {
            continue;
        }
        let mut made = Rational::one();
        for factor in &product.factors {
            made = made.times(values.get(factor.0 as usize).unwrap_or(&Rational::zero()));
        }
        if let Some(slot) = fixed.get_mut(product.unknown.0 as usize) {
            *slot = made;
        }
    }
    fixed
}

/// The facts of products a problem was extended with.
#[derive(Default)]
pub struct Made {
    /// For each fact after the problem's own, the two facts it is the
    /// product of.
    pub facts: Vec<(FactRef, FactRef)>,
    /// For each guarded fact after the problem's own, which guard of the
    /// guarded fact it copies the guards of it multiplies, and by which
    /// unknown.
    pub guarded: Vec<(usize, Unknown)>,
}

impl Made {
    /// True when the problem was extended with nothing.
    pub fn is_empty(&self) -> bool {
        self.facts.is_empty() && self.guarded.is_empty()
    }
}

/// The problem with the facts of products after its own: for each, the two
/// facts it is the product of, and, under the guards of each guarded fact,
/// each of those guards times each divisor. Empty where the problem has no
/// product of the integer sort. Only the facts `read` marks are multiplied
/// (`crate::omega::facts_read`).
pub fn with_products(problem: &Problem, read: &[bool]) -> (Problem, Made) {
    let integer: Vec<&lus_term::arith::problem::Product> = problem
        .products
        .iter()
        .filter(|product| problem.sort(product.unknown) == Sort::Integer)
        .collect();
    if integer.is_empty() {
        return (problem.clone(), Made::default());
    }
    let multiply = Multiplier::of(problem);
    // The factors and the products of the problem.
    let mut named: BTreeSet<Unknown> = BTreeSet::new();
    for product in &integer {
        named.insert(product.unknown);
        named.extend(product.factors.iter().copied());
    }
    // The proper divisors of each product that are unknowns of the problem.
    let mut divisors: BTreeSet<Unknown> = BTreeSet::new();
    for product in &integer {
        for divisor in proper_divisors(&product.factors) {
            match divisor.as_slice() {
                [only] => {
                    divisors.insert(*only);
                }
                many => {
                    if let Some(unknown) = multiply.products.get(many) {
                        divisors.insert(*unknown);
                    }
                }
            }
        }
    }
    // The facts in hand of the integer sort, by what names them.
    // A fact the search does not read, which another fact or the sort
    // states, makes no fact of products either: its products are stated by
    // those of the fact that states it.
    let whole = |at: usize| -> Option<&Linear> {
        if !read.get(at).copied().unwrap_or(true) {
            return None;
        }
        let fact = problem.facts.get(at)?;
        let strict = problem.strict.contains(&u32::try_from(at).ok()?);
        (!strict && !problem.names(fact, Sort::Rational)).then_some(fact)
    };
    let mut made: Vec<(FactRef, FactRef)> = Vec::new();
    let mut facts: Vec<Linear> = Vec::new();
    let mut seen: lus_term::ids::IdSet<Linear> = problem.facts.iter().cloned().collect();
    let mut add = |left: FactRef, right: FactRef, term: Option<Linear>| {
        let Some(term) = term else {
            return;
        };
        if term.terms.is_empty() || !seen.insert(term.clone()) {
            return;
        }
        facts.push(term);
        made.push((left, right));
    };
    // (a): each fact that names a factor or a product, times each divisor.
    for at in 0..problem.facts.len() {
        let Some(fact) = whole(at) else {
            continue;
        };
        if !fact
            .terms
            .iter()
            .any(|(unknown, _)| named.contains(unknown))
        {
            continue;
        }
        let reference = FactRef::Problem(u32::try_from(at).unwrap_or(u32::MAX));
        for divisor in &divisors {
            let product = multiply.times(fact, &Linear::unknown(*divisor));
            add(reference, FactRef::NonNegative(*divisor), product);
        }
    }
    // (b): for each product of two, each bound of one factor times each
    // bound of the other.
    let bounds = |unknown: Unknown| -> Vec<(FactRef, Linear)> {
        let mut found = vec![(FactRef::NonNegative(unknown), Linear::unknown(unknown))];
        for at in 0..problem.facts.len() {
            if let Some(fact) = whole(at)
                && fact.terms.len() == 1
                && fact.terms.first().map(|(u, _)| *u) == Some(unknown)
            {
                found.push((
                    FactRef::Problem(u32::try_from(at).unwrap_or(u32::MAX)),
                    fact.clone(),
                ));
            }
        }
        found
    };
    for product in &integer {
        let [x, y] = product.factors.as_slice() else {
            continue;
        };
        for (left, one) in bounds(*x) {
            for (right, other) in bounds(*y) {
                add(left, right, multiply.times(&one, &other));
            }
        }
    }
    // (b) of integers of either sign: for each two that a product joins,
    // each bound of one times each bound of the other, a bound being a fact
    // over the two unknowns of that integer alone. Neither has an `x >= 0`
    // of its own: `u - v` is any integer.
    let pair_of: BTreeMap<Unknown, usize> = problem
        .signed
        .iter()
        .enumerate()
        .flat_map(|(at, (u, v))| [(*u, at), (*v, at)])
        .collect();
    let mut joined: BTreeSet<(usize, usize)> = BTreeSet::new();
    for product in &integer {
        if let [x, y] = product.factors.as_slice()
            && let (Some(a), Some(b)) = (pair_of.get(x), pair_of.get(y))
        {
            joined.insert(((*a).min(*b), (*a).max(*b)));
        }
    }
    let pair_bounds = |at: usize| -> Vec<(FactRef, Linear)> {
        let Some((u, v)) = problem.signed.get(at) else {
            return Vec::new();
        };
        (0..problem.facts.len())
            .filter_map(|index| {
                let fact = whole(index)?;
                (!fact.terms.is_empty()
                    && fact
                        .terms
                        .iter()
                        .all(|(unknown, _)| unknown == u || unknown == v))
                .then(|| {
                    (
                        FactRef::Problem(u32::try_from(index).unwrap_or(u32::MAX)),
                        fact.clone(),
                    )
                })
            })
            .collect()
    };
    for (a, b) in joined {
        let left = pair_bounds(a);
        let right = pair_bounds(b);
        for (one, l) in &left {
            for (other, r) in &right {
                add(*one, *other, multiply.times(l, r));
            }
        }
    }
    // (a) under a guard: each guard of a guarded fact that names a factor
    // or a product, times each divisor, under the same guards: a guard is a
    // fact in hand only where its guarded fact is used.
    let mut guarded = Vec::new();
    let mut guarded_made = Vec::new();
    for held in &problem.guarded {
        for (which, guard) in held.guards.iter().enumerate() {
            if problem.names(guard, Sort::Rational)
                || !guard
                    .terms
                    .iter()
                    .any(|(unknown, _)| named.contains(unknown))
            {
                continue;
            }
            for divisor in &divisors {
                let Some(term) = multiply.times(guard, &Linear::unknown(*divisor)) else {
                    continue;
                };
                if term.terms.is_empty() {
                    continue;
                }
                guarded.push(lus_term::arith::problem::Guarded {
                    guards: held.guards.clone(),
                    then: vec![term],
                });
                guarded_made.push((which, *divisor));
            }
        }
    }
    let mut extended = problem.clone();
    extended.facts.extend(facts);
    extended.guarded.extend(guarded);
    (
        extended,
        Made {
            facts: made,
            guarded: guarded_made,
        },
    )
}

/// Every product a certificate of the extended problem reads, derived at
/// its root with a `Multiply`, and every fact it names numbered again: the
/// facts of products are derived facts there, and every derived fact comes
/// after them (`lang.md` 3.1, "Numbering" of derived facts).
pub fn wrapped(
    (own, own_guarded): (u32, u32),
    made: &Made,
    certificate: &Certificate,
) -> Certificate {
    let unguarded = |at: u32| -> Option<(usize, Unknown)> {
        made.guarded
            .get(at.checked_sub(own_guarded)? as usize)
            .copied()
    };
    // The facts of products the certificate reads, in their order.
    let mut used: BTreeSet<u32> = BTreeSet::new();
    let mut todo = vec![certificate];
    while let Some(step) = todo.pop() {
        for_each_ref(step, &mut |reference| {
            if let FactRef::Problem(at) = reference
                && *at >= own
            {
                used.insert(*at - own);
            }
        });
        todo.extend(children(step));
    }
    let place: BTreeMap<u32, u32> = used
        .iter()
        .enumerate()
        .map(|(rank, at)| (*at, u32::try_from(rank).unwrap_or(u32::MAX)))
        .collect();
    let shift = u32::try_from(place.len()).unwrap_or(u32::MAX);
    let moved = |reference: FactRef| match reference {
        FactRef::Problem(at) if at >= own => {
            FactRef::Derived(place.get(&(at - own)).copied().unwrap_or(u32::MAX))
        }
        FactRef::Derived(at) => FactRef::Derived(at.saturating_add(shift)),
        other => other,
    };
    let mut wrapped = mapped(certificate, &moved, &unguarded);
    for at in used.iter().rev() {
        let (left, right) = made
            .facts
            .get(*at as usize)
            .copied()
            .unwrap_or((FactRef::Problem(u32::MAX), FactRef::Problem(u32::MAX)));
        wrapped = Certificate::Multiply {
            left,
            right,
            then: Box::new(wrapped),
        };
    }
    wrapped
}

/// The facts a step names.
fn for_each_ref(step: &Certificate, each: &mut impl FnMut(&FactRef)) {
    match step {
        Certificate::Add { parts, .. } => parts.iter().for_each(|(at, _)| each(at)),
        Certificate::AddRational { parts, .. } => parts.iter().for_each(|(at, _)| each(at)),
        Certificate::Divide { fact, .. } => each(fact),
        Certificate::Multiply { left, right, .. } => {
            each(left);
            each(right);
        }
        Certificate::Use { guards, .. } => guards.iter().for_each(&mut *each),
        Certificate::Split { .. } | Certificate::SplitRational { .. } => {}
        Certificate::End(EndAt::Negative(at) | EndAt::NotPositive(at)) => each(at),
        Certificate::End(EndAt::Differ { up, down, .. }) => {
            each(up);
            each(down);
        }
    }
}

/// The steps right under a step.
fn children(step: &Certificate) -> Vec<&Certificate> {
    match step {
        Certificate::Add { then, .. }
        | Certificate::AddRational { then, .. }
        | Certificate::Divide { then, .. }
        | Certificate::Multiply { then, .. }
        | Certificate::Use { then, .. } => vec![then],
        Certificate::Split { low, high, .. } | Certificate::SplitRational { low, high, .. } => {
            vec![low, high]
        }
        Certificate::End(_) => Vec::new(),
    }
}

/// `certificate` with every fact it names put through `map`. The tree is
/// rebuilt from the bottom on a stack of its own.
fn mapped(
    certificate: &Certificate,
    map: &dyn Fn(FactRef) -> FactRef,
    unguarded: &dyn Fn(u32) -> Option<(usize, Unknown)>,
) -> Certificate {
    enum Job<'c> {
        Visit(&'c Certificate),
        Build(&'c Certificate),
    }
    let mut jobs = vec![Job::Visit(certificate)];
    let mut built: Vec<Certificate> = Vec::new();
    while let Some(job) = jobs.pop() {
        match job {
            Job::Visit(step) => {
                jobs.push(Job::Build(step));
                for child in children(step).into_iter().rev() {
                    jobs.push(Job::Visit(child));
                }
            }
            Job::Build(step) => {
                let count = children(step).len();
                let at = built.len().saturating_sub(count);
                let mut under = built.split_off(at).into_iter().map(Box::new);
                let mut next = || under.next().unwrap_or_else(|| Box::new(end()));
                let made = match step {
                    Certificate::Add { parts, .. } => Certificate::Add {
                        parts: parts
                            .iter()
                            .map(|(at, by)| (map(*at), by.clone()))
                            .collect(),
                        then: next(),
                    },
                    Certificate::AddRational { parts, .. } => Certificate::AddRational {
                        parts: parts
                            .iter()
                            .map(|(at, by)| (map(*at), by.clone()))
                            .collect(),
                        then: next(),
                    },
                    Certificate::Divide { fact, by, .. } => Certificate::Divide {
                        fact: map(*fact),
                        by: by.clone(),
                        then: next(),
                    },
                    Certificate::Multiply { left, right, .. } => Certificate::Multiply {
                        left: map(*left),
                        right: map(*right),
                        then: next(),
                    },
                    // A guarded fact of products is the product of one of its
                    // guards, in hand, and an unknown at least zero.
                    Certificate::Use {
                        guarded, guards, ..
                    } => match unguarded(*guarded) {
                        Some((which, divisor)) => Certificate::Multiply {
                            left: map(guards
                                .get(which)
                                .copied()
                                .unwrap_or(FactRef::Problem(u32::MAX))),
                            right: FactRef::NonNegative(divisor),
                            then: next(),
                        },
                        None => Certificate::Use {
                            guarded: *guarded,
                            guards: guards.iter().map(|guard| map(*guard)).collect(),
                            then: next(),
                        },
                    },
                    Certificate::Split { term, at, .. } => {
                        let low = next();
                        let high = next();
                        Certificate::Split {
                            term: term.clone(),
                            at: at.clone(),
                            low,
                            high,
                        }
                    }
                    Certificate::SplitRational { term, at, .. } => {
                        let low = next();
                        let high = next();
                        Certificate::SplitRational {
                            term: term.clone(),
                            at: at.clone(),
                            low,
                            high,
                        }
                    }
                    Certificate::End(EndAt::Negative(at)) => {
                        Certificate::End(EndAt::Negative(map(*at)))
                    }
                    Certificate::End(EndAt::NotPositive(at)) => {
                        Certificate::End(EndAt::NotPositive(map(*at)))
                    }
                    Certificate::End(EndAt::Differ { differ, up, down }) => {
                        Certificate::End(EndAt::Differ {
                            differ: *differ,
                            up: map(*up),
                            down: map(*down),
                        })
                    }
                };
                built.push(made);
            }
        }
    }
    built.pop().unwrap_or_else(end)
}

/// A step that ends nothing, for a tree that came out short.
fn end() -> Certificate {
    Certificate::End(EndAt::Negative(FactRef::Problem(u32::MAX)))
}

/// The proper divisors of a product of these factors, each a multiset of at
/// least one factor and fewer than all, once each.
fn proper_divisors(factors: &[Unknown]) -> BTreeSet<Vec<Unknown>> {
    let mut found = BTreeSet::new();
    let count = factors.len();
    if count > 16 {
        return found;
    }
    for mask in 1u32..(1u32 << count) - 1 {
        let picked: Vec<Unknown> = (0..count)
            .filter(|at| mask & (1 << at) != 0)
            .filter_map(|at| factors.get(at).copied())
            .collect();
        found.insert(picked);
    }
    found
}

/// Multiplies two terms the way the checker does.
struct Multiplier {
    products: BTreeMap<Vec<Unknown>, Unknown>,
    factors: BTreeMap<Unknown, Vec<Unknown>>,
}

impl Multiplier {
    fn of(problem: &Problem) -> Multiplier {
        Multiplier {
            products: problem
                .products
                .iter()
                .map(|product| (product.factors.clone(), product.unknown))
                .collect(),
            factors: problem
                .products
                .iter()
                .map(|product| (product.unknown, product.factors.clone()))
                .collect(),
        }
    }

    /// The product of two terms, expanded, or `None` where it names a
    /// product of unknowns the problem has not.
    fn times(&self, left: &Linear, right: &Linear) -> Option<Linear> {
        let factors = |unknown: Unknown| match self.factors.get(&unknown) {
            Some(factors) => factors.clone(),
            None => vec![unknown],
        };
        let scaled = |term: &Linear, by: &BigInt| {
            Linear::new(
                BigInt::ZERO,
                term.terms
                    .iter()
                    .map(|(unknown, coefficient)| (*unknown, coefficient * by))
                    .collect(),
            )
        };
        let mut sum = Linear::constant(&left.constant * &right.constant);
        sum = sum.add(&scaled(right, &left.constant));
        sum = sum.add(&scaled(left, &right.constant));
        for (one, a) in &left.terms {
            for (other, b) in &right.terms {
                let mut key = factors(*one);
                key.extend(factors(*other));
                key.sort();
                let product = *self.products.get(&key)?;
                sum = sum.add(&Linear::new(BigInt::ZERO, vec![(product, a * b)]));
            }
        }
        Some(sum)
    }
}
