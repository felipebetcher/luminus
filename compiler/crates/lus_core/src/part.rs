//! A part as data (`lang.md` 2.10): the continued fraction of a positive
//! rational, so that each rational has one spelling. `Whole(n)` is `n + 1`
//! and `Fraction(whole, rest)` is `whole + 1/rest`; the rest is above 1,
//! `Last(n)` is `n + 2` and `More(n, rest)` is `n + 1 + 1/rest`.
//!
//! The elaborator writes the literal `m/n` as that spelling, and 3.1 reads a
//! closed spelling as the rational it is.

use crate::eval::{Cx, force_at, number_of};
use crate::region::Region;
use lus_term::arith::rational::Rational;
use lus_term::error::CoreError;
use lus_term::ids::{Origin, TermId};

use num_bigint::BigInt;

use crate::nat::BigUint;
use crate::value::Value;
use lus_term::library::Known;
use lus_term::signature::Builtins;
use lus_term::store::TermStore;
use lus_term::term::Term;

/// The terms of the continued fraction of `top / bottom`, both above zero:
/// the whole part, then each term of the rest. The last term is at least 2
/// when there is more than one. `None` when either number is zero.
///
/// # Cost
///
/// The steps of Euclid's algorithm on the two numbers: a number of divisions
/// logarithmic in the smaller, each linear to quadratic in the digits. It
/// clones both numbers once and returns one number for each step.
///
/// # Called by
///
/// [`literal`], [`value_of`].
pub fn spelling(top: &BigUint, bottom: &BigUint) -> Option<Vec<BigUint>> {
    if *top == BigUint::ZERO || *bottom == BigUint::ZERO {
        return None;
    }
    let mut terms = Vec::new();
    let (mut top, mut bottom) = (top.clone(), bottom.clone());
    while bottom != BigUint::ZERO {
        terms.push(&top / &bottom);
        let left = &top % &bottom;
        top = bottom;
        bottom = left;
    }
    Some(terms)
}

/// The literal `top / bottom` as a term of type `Part`: its spelling, built
/// from the constructors of `memory.lus`. `None` when either number is zero
/// or the library declares no `Part`.
///
/// # Cost
///
/// One [`spelling`], then one [`TermStore::add_nat`] and a few adds for each term
/// of the fraction, so linear in the length of the continued fraction, which is
/// logarithmic in the numbers. It never reads a term back.
///
/// # Called by
///
/// `lus_elab::memory::part_literal`, `crate::check::tokens::At::cell`.
pub fn literal(
    store: &mut TermStore,
    builtins: &Builtins,
    top: &BigUint,
    bottom: &BigUint,
    origin: Origin,
) -> Option<TermId> {
    let (whole, frac, last, more) = (
        builtins.ctor(Known::MemoryPartWhole)?,
        builtins.ctor(Known::MemoryPartFraction)?,
        builtins.ctor(Known::MemoryAboveLast)?,
        builtins.ctor(Known::MemoryAboveMore)?,
    );
    let terms = spelling(top, bottom)?;
    let one = BigUint::from(1u32);
    let two = BigUint::from(2u32);
    let nat = |store: &mut TermStore, n: BigUint| {
        let id = store.add_nat(n);
        store.add(Term::Nat(id), origin)
    };
    // `Part` and `Above` take no type, so they have no level, and a
    // mention of one writes no instance (`lang.md` 1.4).
    let apply = |store: &mut TermStore, ctor, fields: &[TermId]| {
        let head = store.add(Term::own_ctor(ctor), origin);
        let range = store.add_terms(fields);
        store.add(Term::App(head, range), origin)
    };
    let (first, rest) = terms.split_first()?;
    let Some((final_term, middle)) = rest.split_last() else {
        let n = nat(store, first - &one);
        return Some(apply(store, whole, &[n]));
    };
    let n = nat(store, final_term - &two);
    let mut tail = apply(store, last, &[n]);
    for term in middle.iter().rev() {
        let n = nat(store, term - &one);
        tail = apply(store, more, &[n, tail]);
    }
    let w = nat(store, first.clone());
    Some(apply(store, frac, &[w, tail]))
}

/// The part `top / bottom` as a value: its spelling. `None` when either
/// number is zero or the library declares no `Part`.
///
/// # Cost
///
/// One [`spelling`], then one constructor for each term of the fraction: linear in
/// its length.
///
/// # Called by
///
/// [`of_rational`].
pub fn value_of<'r>(
    region: &'r Region,
    builtins: &Builtins,
    top: &BigUint,
    bottom: &BigUint,
) -> Option<Value<'r>> {
    let (whole, frac, last, more) = (
        builtins.ctor(Known::MemoryPartWhole)?,
        builtins.ctor(Known::MemoryPartFraction)?,
        builtins.ctor(Known::MemoryAboveLast)?,
        builtins.ctor(Known::MemoryAboveMore)?,
    );
    let terms = spelling(top, bottom)?;
    let one = BigUint::from(1u32);
    let two = BigUint::from(2u32);
    // As in [`literal`], no instance.
    let apply = |ctor, fields: Vec<Value<'r>>| Value::own_ctor(ctor, region.run(fields));
    let (first, rest) = terms.split_first()?;
    let Some((final_term, middle)) = rest.split_last() else {
        return Some(apply(whole, vec![Value::Nat(region.nat(first - &one))]));
    };
    let mut tail = apply(last, vec![Value::Nat(region.nat(final_term - &two))]);
    for term in middle.iter().rev() {
        tail = apply(more, vec![Value::Nat(region.nat(term - &one)), tail]);
    }
    Some(apply(
        frac,
        vec![Value::Nat(region.nat(first.clone())), tail],
    ))
}

/// The part a positive rational is, as a value.
///
/// # Cost
///
/// One [`value_of`] of the numerator and the denominator.
///
/// # Called by
///
/// [`computed`], `lus_elab::moves::rest_of`.
pub fn of_rational<'r>(
    region: &'r Region,
    builtins: &Builtins,
    part: &Rational,
) -> Option<Value<'r>> {
    if !part.is_positive() {
        return None;
    }
    value_of(
        region,
        builtins,
        part.numerator().magnitude(),
        part.denominator(),
    )
}

/// A part as the literal it computes to when it is closed, and as it is
/// written otherwise: the product of `1/2` and `1/2` is `1/4`, and the half
/// of a variable stays the call, which 3.1 reads by its head.
///
/// # Cost
///
/// One [`value`], which forces the spelling, then one [`of_rational`] when it is
/// closed. A part that is not closed is returned as given, after the same force.
/// Linear in the length of the spelling, with rational arithmetic on numbers that
/// grow with it.
///
/// # Called by
///
/// `crate::check::tokens::At::scaled`, `lus_elab::moves::split`.
pub fn computed<'r>(cx: &Cx<'r>, part: Value<'r>, depth: u32) -> Result<Value<'r>, CoreError> {
    let builtins = *cx.signature().builtins();
    Ok(match value(cx, &part, depth)? {
        Some(rational) => of_rational(cx.region(), &builtins, &rational).unwrap_or(part),
        None => part,
    })
}

/// The fraction a term is, top over bottom in lowest terms, when it is a
/// spelling of a part written out with number literals: how the printer
/// shows a part, `1/2` and `1`.
///
/// # Cost
///
/// Reads the spelling from the store once, term by term, and clones the
/// arguments of each constructor it meets. Then it folds the continued fraction
/// back: linear in its length, with arithmetic on numbers that grow with it. It
/// forces nothing and evaluates nothing.
///
/// # Called by
///
/// `crate::print::Printer::call_leaving_out`, where a part is shown as a fraction.
pub fn of_term(store: &TermStore, builtins: &Builtins, term: TermId) -> Option<(BigUint, BigUint)> {
    let ctor_call = |term: TermId| -> Option<(lus_term::ids::CtorId, Vec<TermId>)> {
        let Term::App(head, args) = store.term(term)? else {
            return None;
        };
        let Term::Ctor(ctor, ..) = store.term(head)? else {
            return None;
        };
        Some((ctor, store.terms(args).to_vec()))
    };
    let number = |term: TermId| -> Option<BigUint> {
        match store.term(term)? {
            Term::Nat(id) => store.nat(id).cloned(),
            _ => None,
        }
    };
    let one = BigUint::from(1u32);
    let (head, fields) = ctor_call(term)?;
    if Some(head) == builtins.ctor(Known::MemoryPartWhole) {
        let [n] = fields.as_slice() else {
            return None;
        };
        return Some((number(*n)? + &one, one));
    }
    if Some(head) != builtins.ctor(Known::MemoryPartFraction) {
        return None;
    }
    let [w, rest] = fields.as_slice() else {
        return None;
    };
    let first = number(*w)?;
    let mut rest = *rest;
    let mut terms = Vec::new();
    let last_term = loop {
        let (head, fields) = ctor_call(rest)?;
        match fields.as_slice() {
            [n] if Some(head) == builtins.ctor(Known::MemoryAboveLast) => {
                break number(*n)? + BigUint::from(2u32);
            }
            [n, inner] if Some(head) == builtins.ctor(Known::MemoryAboveMore) => {
                terms.push(number(*n)? + &one);
                rest = *inner;
            }
            _ => return None,
        }
    };
    let (mut top, mut bottom) = (last_term, one);
    for term in terms.iter().rev() {
        let next = term * &top + &bottom;
        bottom = top;
        top = next;
    }
    Some((&first * &top + &bottom, top))
}

/// The rational a value of type `Part` is, when it computes to a spelling
/// whose numbers are all closed. `None` for any other value.
///
/// # Cost
///
/// One [`force_at`] for each constructor of the spelling and one [`number_of`]
/// for each number in it, so linear in the length of the spelling times what
/// those forces cost; the fold back is linear in its length, with rational
/// arithmetic on numbers that grow with it. The value is cloned at each step.
///
/// # Mirrors
///
/// `lus_kernel::forms::part_fraction` checks this again: the rational a Part
/// computes to, read from its continued fraction (`lang.md` 2.10).
///
/// # Called by
///
/// [`computed`], `crate::arith::translate::part_shape`, `lus_elab::moves::rest_of`.
pub fn value<'r>(
    cx: &Cx<'r>,
    value: &Value<'r>,
    depth: u32,
) -> Result<Option<Rational>, CoreError> {
    let builtins = *cx.signature().builtins();
    let (Some(whole), Some(frac), Some(last), Some(more)) = (
        builtins.ctor(Known::MemoryPartWhole),
        builtins.ctor(Known::MemoryPartFraction),
        builtins.ctor(Known::MemoryAboveLast),
        builtins.ctor(Known::MemoryAboveMore),
    ) else {
        return Ok(None);
    };
    let one = Rational::one();
    let number = |n: &Value<'r>| -> Result<Option<Rational>, CoreError> {
        Ok(number_of(cx, *n, depth)?.map(|n| Rational::from(BigInt::from(n))))
    };
    let Value::Ctor(head, fields, ..) = force_at(cx, *value, depth)? else {
        return Ok(None);
    };
    let (first, mut rest) = match (head, fields.as_ref()) {
        (id, [n]) if id == whole => return Ok(number(n)?.map(|n| n.add(&one))),
        (id, [w, rest]) if id == frac => match number(w)? {
            Some(w) => (w, *rest),
            None => return Ok(None),
        },
        _ => return Ok(None),
    };
    // The terms of the rest, outermost first, each with what it adds.
    let mut terms = Vec::new();
    let tail = loop {
        let Value::Ctor(head, fields, ..) = force_at(cx, rest, depth)? else {
            return Ok(None);
        };
        match (head, fields.as_ref()) {
            (id, [n]) if id == last => match number(n)? {
                Some(n) => break n.add(&one).add(&one),
                None => return Ok(None),
            },
            (id, [n, inner]) if id == more => match number(n)? {
                Some(n) => {
                    terms.push(n.add(&one));
                    rest = *inner;
                }
                None => return Ok(None),
            },
            _ => return Ok(None),
        }
    };
    let mut above = tail;
    for term in terms.iter().rev() {
        above = term.add(&inverse(&above).ok_or(CoreError::Malformed)?);
    }
    Ok(Some(
        first.add(&inverse(&above).ok_or(CoreError::Malformed)?),
    ))
}

/// `1 / x`, for `x` not zero.
fn inverse(x: &Rational) -> Option<Rational> {
    Rational::new(BigInt::from(x.denominator().clone()), x.numerator().clone())
}
