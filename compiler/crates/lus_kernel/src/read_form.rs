//! The facts a certificate of `lang.md` 3.1 reads, folded out of its
//! sources (`compiler.md` 3.5, "A certificate of 3.1").
//!
//! A reading is a term over the atoms of the certificate, written in the
//! heads 3.1 interprets. This module folds it into facts by those heads and
//! nothing else: it unfolds nothing, compares nothing and decides nothing.
//! Whoever checks the certificate converts each reading with what it was
//! read from first ([`crate::arith`]); the checker calls the same fold for the
//! problem it searches, so the two never read apart.
//!
//! The fold reads the store and the names of the library, and no kernel. It
//! keeps the sorts apart: an atom stands only where a term of its own sort
//! does, and a `Natural` reading is never below zero.

use std::collections::{BTreeMap, BTreeSet};

use lus_term::arith::linear::{BigInt, Linear, Unknown};
use lus_term::arith::problem::{Guarded, Problem};
use lus_term::arith::rational::Rational;
use lus_term::arith::read::{Atom, Made, Sort, Source};
use lus_term::ids::{CtorId, GlobalId, TermId, TypeConId};
use lus_term::library::Known;
use lus_term::signature::Builtins;
use lus_term::store::Terms;
use lus_term::term::{Range, Term};
use num_bigint::BigUint;

/// How deep a reading may nest, as the depth a term may have in the core.
const MAX_READING_DEPTH: usize = lus_term::error::MAX_DEPTH as usize;

/// Why the sources of a certificate fold into no problem. Each is a fault of
/// whoever wrote the certificate.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Unread {
    /// The atom of this number is not one the format allows: a made atom
    /// whose arguments are not those of its rule, or a product of unknowns
    /// the table does not have.
    Atom(u32),
    /// The source of this number names a hypothesis, an atom or a head the
    /// format does not read, or mixes the sorts.
    Source(u32),
}

/// The problem the sources state, with where each statement comes from.
///
/// # Invariants
///
/// `facts`, `differ` and `guarded` have one entry for each statement of
/// that list of `problem`: the number of the source that stated it.
/// `first` has one entry for each atom: the number of its first unknown.
#[derive(Clone, Debug, Default)]
pub struct Folded {
    /// The problem, through [`Problem::check`].
    pub problem: Problem,
    /// The source of each fact.
    pub facts: Vec<u32>,
    /// The source of each difference.
    pub differ: Vec<u32>,
    /// The source of each guarded fact.
    pub guarded: Vec<u32>,
    /// The first unknown of each atom.
    pub first: Vec<u32>,
    /// What the kernel still checks before the facts may be believed: each
    /// made difference, by the number of its atom, whose `fits` has to say
    /// that the second argument is at most the first.
    pub obligations: Vec<u32>,
}

/// The heads a reading may hold, by their names in the library.
#[derive(Clone, Copy)]
struct Heads {
    successor: Option<CtorId>,
    zero: Option<CtorId>,
    non_negative: Option<CtorId>,
    negative: Option<CtorId>,
    whole: Option<CtorId>,
    fraction: Option<CtorId>,
    last: Option<CtorId>,
    more: Option<CtorId>,
    natural: Option<TypeConId>,
    integer: Option<TypeConId>,
    part: Option<TypeConId>,
    equal: Option<TypeConId>,
    not: Option<GlobalId>,
    natural_less_or_equal: Option<GlobalId>,
    natural_less: Option<GlobalId>,
    integer_less_or_equal: Option<GlobalId>,
    integer_less: Option<GlobalId>,
    part_less_or_equal: Option<GlobalId>,
    part_less: Option<GlobalId>,
    natural_sum: Option<GlobalId>,
    natural_product: Option<GlobalId>,
    signed_difference: Option<GlobalId>,
    integer_sum: Option<GlobalId>,
    integer_negation: Option<GlobalId>,
    integer_product: Option<GlobalId>,
    part_sum: Option<GlobalId>,
    part_half: Option<GlobalId>,
    part_product: Option<GlobalId>,
    rational: Option<TypeConId>,
    rational_zero: Option<CtorId>,
    rational_positive: Option<CtorId>,
    rational_negative: Option<CtorId>,
    rational_sum: Option<GlobalId>,
    rational_difference: Option<GlobalId>,
    rational_negation: Option<GlobalId>,
    rational_product: Option<GlobalId>,
    rational_less_or_equal: Option<GlobalId>,
    rational_less: Option<GlobalId>,
}

impl Heads {
    fn of(builtins: &Builtins) -> Heads {
        Heads {
            successor: builtins.ctor(Known::PreludeNaturalSuccessor),
            zero: builtins.ctor(Known::PreludeNaturalZero),
            non_negative: builtins.ctor(Known::PreludeIntegerNonNegative),
            negative: builtins.ctor(Known::PreludeIntegerNegative),
            whole: builtins.ctor(Known::MemoryPartWhole),
            fraction: builtins.ctor(Known::MemoryPartFraction),
            last: builtins.ctor(Known::MemoryAboveLast),
            more: builtins.ctor(Known::MemoryAboveMore),
            natural: builtins.type_con(Known::PreludeNatural),
            integer: builtins.type_con(Known::PreludeInteger),
            part: builtins.type_con(Known::MemoryPart),
            equal: builtins.type_con(Known::PreludeEqual),
            not: builtins.global(Known::PreludeNot),
            natural_less_or_equal: builtins.global(Known::PreludeNaturalLessOrEqual),
            natural_less: builtins.global(Known::PreludeNaturalLess),
            integer_less_or_equal: builtins.global(Known::PreludeIntegerLessOrEqual),
            integer_less: builtins.global(Known::PreludeIntegerLess),
            part_less_or_equal: builtins.global(Known::MemoryPartLessOrEqual),
            part_less: builtins.global(Known::MemoryPartLess),
            natural_sum: builtins.global(Known::PreludeNaturalSum),
            natural_product: builtins.global(Known::PreludeNaturalProduct),
            signed_difference: builtins.global(Known::PreludeSignedDifference),
            integer_sum: builtins.global(Known::PreludeIntegerSum),
            integer_negation: builtins.global(Known::PreludeIntegerNegation),
            integer_product: builtins.global(Known::PreludeIntegerProduct),
            part_sum: builtins.global(Known::MemoryPartSum),
            part_half: builtins.global(Known::MemoryPartHalf),
            part_product: builtins.global(Known::MemoryPartProduct),
            rational: builtins.type_con(Known::RationalsRational),
            rational_zero: builtins.ctor(Known::RationalsRationalZero),
            rational_positive: builtins.ctor(Known::RationalsRationalPositive),
            rational_negative: builtins.ctor(Known::RationalsRationalNegative),
            rational_sum: builtins.global(Known::RationalsRationalSum),
            rational_difference: builtins.global(Known::RationalsRationalDifference),
            rational_negation: builtins.global(Known::RationalsRationalNegation),
            rational_product: builtins.global(Known::RationalsRationalProduct),
            rational_less_or_equal: builtins.global(Known::RationalsRationalLessOrEqual),
            rational_less: builtins.global(Known::RationalsRationalLess),
        }
    }
}

/// The head whose call a made atom is (`lang.md` 3.1).
///
/// # Cost
///
/// One lookup in `builtins`: constant time.
///
/// # Called by
///
/// [`crate::arith::refutes_goal`], which builds the value of a made atom,
/// and `lus_core::arith::translate::Translation::quotient_call`, which
/// writes it.
pub fn made_head(builtins: &Builtins, rule: Made) -> Option<GlobalId> {
    builtins.global(match rule {
        Made::Difference => Known::PreludeNaturalDifference,
        Made::Truncated => Known::PreludeTruncatedDifference,
        Made::Half => Known::PreludeHalf,
        Made::Minimum => Known::PreludeNaturalMinimum,
        Made::Maximum => Known::PreludeNaturalMaximum,
        Made::Quotient => Known::PreludeNaturalTotalQuotient,
        Made::Remainder(_) => Known::PreludeNaturalTotalRemainder,
        Made::Floored => Known::PreludeFlooredQuotient,
        Made::Modulo(_) => Known::PreludeModulo,
        Made::Towards => Known::PreludeIntegerTotalQuotient,
        Made::TowardsRemainder(_) => Known::PreludeIntegerTotalRemainder,
        Made::Depth => Known::PreludeDepth,
        Made::IntMinimum => Known::PreludeIntegerMinimum,
        Made::IntMaximum => Known::PreludeIntegerMaximum,
    })
}

/// The sort of the value a made atom is, and the sort of each argument its
/// rule reads.
///
/// # Cost
///
/// Constant time.
pub fn made_sorts(rule: Made) -> (Sort, &'static [Sort]) {
    use Sort::{Integer, Natural};
    match rule {
        Made::Difference
        | Made::Truncated
        | Made::Minimum
        | Made::Maximum
        | Made::Quotient
        | Made::Remainder(_) => (Natural, &[Natural, Natural]),
        Made::Half => (Natural, &[Natural]),
        Made::Floored => (Integer, &[Integer, Natural]),
        Made::Modulo(_) => (Natural, &[Integer, Natural]),
        Made::Towards | Made::TowardsRemainder(_) | Made::IntMinimum | Made::IntMaximum => {
            (Integer, &[Integer, Integer])
        }
        // The arguments of a depth are as many as its bounds, and one more.
        Made::Depth => (Natural, &[Natural]),
    }
}

/// A term of a sort as read: a constant and a coefficient for each unknown,
/// all fractions, none of them zero.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Poly {
    /// The constant.
    pub constant: Rational,
    /// The coefficient of each unknown.
    pub terms: BTreeMap<Unknown, Rational>,
}

impl Default for Poly {
    fn default() -> Poly {
        Poly::constant(Rational::zero())
    }
}

impl Poly {
    fn constant(value: Rational) -> Poly {
        Poly {
            constant: value,
            terms: BTreeMap::new(),
        }
    }

    fn natural(value: BigUint) -> Poly {
        Poly::constant(Rational::from(value))
    }

    fn integer(value: i64) -> Poly {
        Poly::constant(Rational::from(BigInt::from(value)))
    }

    fn unknown(unknown: Unknown) -> Poly {
        let mut terms = BTreeMap::new();
        terms.insert(unknown, Rational::one());
        Poly {
            constant: Rational::zero(),
            terms,
        }
    }

    fn plus(&self, other: &Poly) -> Poly {
        let mut sum = self.clone();
        sum.constant = sum.constant.add(&other.constant);
        for (unknown, coefficient) in &other.terms {
            let next = match sum.terms.get(unknown) {
                Some(have) => have.add(coefficient),
                None => coefficient.clone(),
            };
            if next.is_zero() {
                sum.terms.remove(unknown);
            } else {
                sum.terms.insert(*unknown, next);
            }
        }
        sum
    }

    fn scaled(&self, by: &Rational) -> Poly {
        if by.is_zero() {
            return Poly::default();
        }
        Poly {
            constant: self.constant.times(by),
            terms: self
                .terms
                .iter()
                .map(|(unknown, coefficient)| (*unknown, coefficient.times(by)))
                .collect(),
        }
    }

    fn minus(&self, other: &Poly) -> Poly {
        self.plus(&other.scaled(&Rational::from(BigInt::from(-1))))
    }

    fn shifted(&self, by: i64) -> Poly {
        self.plus(&Poly::integer(by))
    }

    /// The one unknown the term is, with coefficient one and no constant.
    fn as_single(&self) -> Option<Unknown> {
        let [(unknown, coefficient)] = self.terms.iter().collect::<Vec<_>>()[..] else {
            return None;
        };
        (self.constant.is_zero() && *coefficient == Rational::one()).then_some(*unknown)
    }

    /// The constant, when nothing else is left.
    pub fn as_constant(&self) -> Option<&Rational> {
        self.terms.is_empty().then_some(&self.constant)
    }

    /// The term with whole coefficients: times the least common multiple
    /// of the denominators, and by nothing else (`lang.md` 3.1).
    fn whole(&self) -> Linear {
        let mut multiple = BigUint::from(1u8);
        for value in self.terms.values().chain(std::iter::once(&self.constant)) {
            let bottom = value.denominator();
            let common = lus_term::arith::linear::gcd(&multiple, bottom);
            multiple = (&multiple * bottom) / common;
        }
        let by = Rational::from(multiple);
        let whole = |value: &Rational| -> BigInt { value.times(&by).numerator().clone() };
        Linear::new(
            whole(&self.constant),
            self.terms
                .iter()
                .map(|(unknown, coefficient)| (*unknown, whole(coefficient)))
                .collect(),
        )
    }

    /// The term, when every coefficient and the constant are whole.
    fn integral(&self) -> Option<Linear> {
        let whole = |value: &Rational| -> Option<BigInt> {
            (*value.denominator() == BigUint::from(1u8)).then(|| value.numerator().clone())
        };
        let mut terms = Vec::with_capacity(self.terms.len());
        for (unknown, coefficient) in &self.terms {
            terms.push((*unknown, whole(coefficient)?));
        }
        Some(Linear::new(whole(&self.constant)?, terms))
    }
}

/// One statement of a source.
enum Statement {
    Fact { term: Linear, strict: bool },
    Differ(Linear),
    Guarded(Guarded),
}

/// The layout of the table of atoms: the unknowns of each, and the
/// products by their factors.
///
/// # Invariants
///
/// `first` has one entry for each atom read so far. `factors` gives each
/// unknown its factors: itself alone, or the factors of a product, in order.
/// `monomials` is the other way round, for products only.
#[derive(Clone, Debug, Default)]
pub struct Table {
    first: Vec<u32>,
    value_sort: Vec<Option<Sort>>,
    unknowns: u32,
    rational: BTreeSet<Unknown>,
    factors: Vec<Vec<Unknown>>,
    monomials: lus_term::ids::IdMap<Vec<Unknown>, Unknown>,
}

impl Table {
    /// The table of `atoms`, or the first atom that does not fit.
    ///
    /// # Cost
    ///
    /// Linear in the atoms and in the factors of the products.
    pub fn of(atoms: &[Atom]) -> Result<Table, Unread> {
        let mut table = Table::default();
        for (at, atom) in atoms.iter().enumerate() {
            table.push(atom).ok_or(Unread::Atom(number(at)))?;
        }
        Ok(table)
    }

    /// Makes room for one more atom, or `None` where it is ill formed.
    ///
    /// # Cost
    ///
    /// An atom that is no product writes one or two unknowns. A product checks
    /// each of its factors once and looks its factors up once in the table of
    /// monomials: linear in its factors, times the logarithm of the table.
    pub fn push(&mut self, atom: &Atom) -> Option<()> {
        let first = self.unknowns;
        let (count, sort, rational) = match atom {
            Atom::Term { sort, .. } => match sort {
                Sort::Natural => (1, Some(Sort::Natural), false),
                Sort::Integer => (2, Some(Sort::Integer), false),
                Sort::Part => (1, Some(Sort::Part), true),
                Sort::Rational => (1, Some(Sort::Rational), true),
            },
            Atom::Made { rule, .. } => match made_sorts(*rule).0 {
                Sort::Integer => (2, Some(Sort::Integer), false),
                sort => (1, Some(sort), false),
            },
            Atom::Product(factors) => {
                // A product has two factors or more, of one sort, in order,
                // each an unknown of the table that is no product.
                if factors.len() < 2 || factors.windows(2).any(|pair| pair[0] > pair[1]) {
                    return None;
                }
                let mut rational = None;
                for factor in factors {
                    if factor.0 >= self.unknowns
                        || self.factors.get(factor.0 as usize).map(Vec::len) != Some(1)
                    {
                        return None;
                    }
                    let here = self.rational.contains(factor);
                    if rational.is_some_and(|was| was != here) {
                        return None;
                    }
                    rational = Some(here);
                }
                if self.monomials.contains_key(factors) {
                    return None;
                }
                self.monomials.insert(factors.clone(), Unknown(first));
                self.factors.push(factors.clone());
                self.first.push(first);
                self.value_sort.push(None);
                if rational == Some(true) {
                    self.rational.insert(Unknown(first));
                }
                self.unknowns = first.checked_add(1)?;
                return Some(());
            }
        };
        for offset in 0..count {
            let unknown = Unknown(first + offset);
            self.factors.push(vec![unknown]);
            if rational {
                self.rational.insert(unknown);
            }
        }
        self.first.push(first);
        self.value_sort.push(sort);
        self.unknowns = first.checked_add(count)?;
        Some(())
    }

    /// Cuts the table back to its first `atoms` atoms.
    ///
    /// # Cost
    ///
    /// Linear in what is cut, and in the products left.
    pub fn truncate(&mut self, atoms: usize) {
        let Some(&end) = self.first.get(atoms) else {
            return;
        };
        self.first.truncate(atoms);
        self.value_sort.truncate(atoms);
        self.factors.truncate(end as usize);
        self.rational.retain(|unknown| unknown.0 < end);
        self.monomials.retain(|_, unknown| unknown.0 < end);
        self.unknowns = end;
    }

    /// How many atoms the table has.
    pub fn atoms(&self) -> usize {
        self.first.len()
    }

    /// How many unknowns the table has.
    pub fn unknowns(&self) -> u32 {
        self.unknowns
    }

    /// The first unknown of each atom.
    pub fn first(&self) -> &[u32] {
        &self.first
    }

    /// The value of atom `at`, when it stands where a term of `sort` does.
    fn value(&self, at: usize, sort: Sort) -> Option<Poly> {
        if *self.value_sort.get(at)? != Some(sort) {
            return None;
        }
        let first = Unknown(*self.first.get(at)?);
        Some(match sort {
            Sort::Integer => Poly::unknown(first).minus(&Poly::unknown(Unknown(first.0 + 1))),
            Sort::Natural | Sort::Part | Sort::Rational => Poly::unknown(first),
        })
    }

    /// The product of two terms, expanded: each product of unknowns is the
    /// unknown of the table with those factors (`lang.md` 3.1).
    fn product(&self, left: &Poly, right: &Poly) -> Option<Poly> {
        let mut sum = right
            .scaled(&left.constant)
            .plus(&left.scaled(&right.constant));
        sum = sum.minus(&Poly::constant(left.constant.times(&right.constant)));
        for (one, a) in &left.terms {
            for (other, b) in &right.terms {
                let mut key: Vec<Unknown> = self.factors.get(one.0 as usize)?.clone();
                key.extend(self.factors.get(other.0 as usize)?.iter().copied());
                key.sort();
                let monomial = *self.monomials.get(&key)?;
                sum = sum.plus(&Poly::unknown(monomial).scaled(&a.times(b)));
            }
        }
        Some(sum)
    }

    /// The monomials, by their factors, that the product of these two terms
    /// names and the table does not have yet, each once.
    ///
    /// # Cost
    ///
    /// One lookup in the table of monomials for each pair of a monomial of
    /// `left` and one of `right`, and a scan of the list found so far:
    /// quadratic in the terms of the two, times the monomials found.
    ///
    /// # Called by
    ///
    /// The checker, which adds them before it writes a product.
    pub fn missing_monomials(&self, left: &Poly, right: &Poly) -> Vec<Vec<Unknown>> {
        let mut missing: Vec<Vec<Unknown>> = Vec::new();
        for one in left.terms.keys() {
            for other in right.terms.keys() {
                let (Some(a), Some(b)) = (
                    self.factors.get(one.0 as usize),
                    self.factors.get(other.0 as usize),
                ) else {
                    continue;
                };
                let mut key = a.clone();
                key.extend(b.iter().copied());
                key.sort();
                if !self.monomials.contains_key(&key) && !missing.contains(&key) {
                    missing.push(key);
                }
            }
        }
        missing
    }
}

/// Reads terms over a table of atoms.
pub struct Reader<'a, S: Terms> {
    store: &'a S,
    heads: Heads,
    table: &'a Table,
}

impl<'a, S: Terms> Reader<'a, S> {
    /// A reader of terms over `table`.
    ///
    /// # Cost
    ///
    /// One lookup in `builtins` for each head the reader knows: constant time.
    pub fn new(store: &'a S, builtins: &Builtins, table: &'a Table) -> Self {
        Reader {
            store,
            heads: Heads::of(builtins),
            table,
        }
    }

    /// The reading `term` of `sort`, over the first `atoms` atoms of the
    /// table, the last of them its variable `0`. `None` when it is not
    /// written in the heads of that sort.
    ///
    /// # Cost
    ///
    /// One pass over the term, on a stack of its own: linear in its size,
    /// and in the products of the sizes of the two sides of each product.
    pub fn number(&self, term: TermId, sort: Sort, atoms: usize) -> Option<Poly> {
        enum Job {
            Read(TermId, Sort),
            Add,
            Scale(Rational),
            Shift(i64),
            Product,
        }
        let mut jobs = vec![Job::Read(term, sort)];
        let mut done: Vec<Poly> = Vec::new();
        while let Some(job) = jobs.pop() {
            if jobs.len() > MAX_READING_DEPTH {
                return None;
            }
            match job {
                Job::Add => {
                    let right = done.pop()?;
                    let left = done.pop()?;
                    done.push(left.plus(&right));
                }
                Job::Scale(by) => {
                    let inner = done.pop()?;
                    done.push(inner.scaled(&by));
                }
                Job::Shift(by) => {
                    let inner = done.pop()?;
                    done.push(inner.shifted(by));
                }
                Job::Product => {
                    let right = done.pop()?;
                    let left = done.pop()?;
                    done.push(self.table.product(&left, &right)?);
                }
                Job::Read(term, sort) => {
                    let node = self.store.term(term)?;
                    if let Term::Var(ix) = node {
                        let at = atoms.checked_sub(ix.0 as usize)?.checked_sub(1)?;
                        done.push(self.table.value(at, sort)?);
                        continue;
                    }
                    let h = self.heads;
                    match (sort, node) {
                        (Sort::Natural, Term::Nat(id)) => {
                            done.push(Poly::natural(self.store.nat(id)?.clone()));
                        }
                        (Sort::Natural, Term::Ctor(id, _)) if Some(id) == h.zero => {
                            done.push(Poly::default());
                        }
                        (Sort::Rational, Term::Ctor(id, _)) if Some(id) == h.rational_zero => {
                            done.push(Poly::default());
                        }
                        (Sort::Part, _) if self.part_literal(term).is_some() => {
                            done.push(Poly::constant(self.part_literal(term)?));
                        }
                        (_, Term::App(head, args)) => {
                            let args = self.store.terms(args);
                            let (ctor, global) = match self.store.term(head)? {
                                Term::Ctor(id, _) => (Some(id), None),
                                Term::Global(id, _) => (None, Some(id)),
                                _ => return None,
                            };
                            let is = |want: Option<GlobalId>| global.is_some() && global == want;
                            let ctor_is = |want: Option<CtorId>| ctor.is_some() && ctor == want;
                            match (sort, args) {
                                (Sort::Natural, [inner]) if ctor_is(h.successor) => {
                                    jobs.push(Job::Shift(1));
                                    jobs.push(Job::Read(*inner, Sort::Natural));
                                }
                                (Sort::Natural, [a, b]) if is(h.natural_sum) => {
                                    jobs.push(Job::Add);
                                    jobs.push(Job::Read(*b, Sort::Natural));
                                    jobs.push(Job::Read(*a, Sort::Natural));
                                }
                                (Sort::Natural, [a, b]) if is(h.natural_product) => {
                                    jobs.push(Job::Product);
                                    jobs.push(Job::Read(*b, Sort::Natural));
                                    jobs.push(Job::Read(*a, Sort::Natural));
                                }
                                (Sort::Integer, [n]) if ctor_is(h.non_negative) => {
                                    jobs.push(Job::Read(*n, Sort::Natural));
                                }
                                (Sort::Integer, [p]) if ctor_is(h.negative) => {
                                    jobs.push(Job::Scale(Rational::from(BigInt::from(-1))));
                                    jobs.push(Job::Shift(1));
                                    jobs.push(Job::Read(*p, Sort::Natural));
                                }
                                (Sort::Integer, [a, b]) if is(h.signed_difference) => {
                                    jobs.push(Job::Add);
                                    jobs.push(Job::Scale(Rational::from(BigInt::from(-1))));
                                    jobs.push(Job::Read(*b, Sort::Natural));
                                    jobs.push(Job::Read(*a, Sort::Natural));
                                }
                                (Sort::Integer, [x, y]) if is(h.integer_sum) => {
                                    jobs.push(Job::Add);
                                    jobs.push(Job::Read(*y, Sort::Integer));
                                    jobs.push(Job::Read(*x, Sort::Integer));
                                }
                                (Sort::Integer, [x]) if is(h.integer_negation) => {
                                    jobs.push(Job::Scale(Rational::from(BigInt::from(-1))));
                                    jobs.push(Job::Read(*x, Sort::Integer));
                                }
                                (Sort::Integer, [x, y]) if is(h.integer_product) => {
                                    jobs.push(Job::Product);
                                    jobs.push(Job::Read(*y, Sort::Integer));
                                    jobs.push(Job::Read(*x, Sort::Integer));
                                }
                                (Sort::Part, [p, q]) if is(h.part_sum) => {
                                    jobs.push(Job::Add);
                                    jobs.push(Job::Read(*q, Sort::Part));
                                    jobs.push(Job::Read(*p, Sort::Part));
                                }
                                (Sort::Part, [p]) if is(h.part_half) => {
                                    jobs.push(Job::Scale(Rational::new(
                                        BigInt::from(1),
                                        BigInt::from(2),
                                    )?));
                                    jobs.push(Job::Read(*p, Sort::Part));
                                }
                                (Sort::Part, [p, q]) if is(h.part_product) => {
                                    jobs.push(Job::Product);
                                    jobs.push(Job::Read(*q, Sort::Part));
                                    jobs.push(Job::Read(*p, Sort::Part));
                                }
                                (Sort::Rational, []) if ctor_is(h.rational_zero) => {
                                    done.push(Poly::default());
                                }
                                (Sort::Rational, [p]) if ctor_is(h.rational_positive) => {
                                    jobs.push(Job::Read(*p, Sort::Part));
                                }
                                (Sort::Rational, [p]) if ctor_is(h.rational_negative) => {
                                    jobs.push(Job::Scale(minus_one()));
                                    jobs.push(Job::Read(*p, Sort::Part));
                                }
                                (Sort::Rational, [x, y]) if is(h.rational_sum) => {
                                    jobs.push(Job::Add);
                                    jobs.push(Job::Read(*y, Sort::Rational));
                                    jobs.push(Job::Read(*x, Sort::Rational));
                                }
                                (Sort::Rational, [x, y]) if is(h.rational_difference) => {
                                    jobs.push(Job::Add);
                                    jobs.push(Job::Scale(minus_one()));
                                    jobs.push(Job::Read(*y, Sort::Rational));
                                    jobs.push(Job::Read(*x, Sort::Rational));
                                }
                                (Sort::Rational, [x]) if is(h.rational_negation) => {
                                    jobs.push(Job::Scale(minus_one()));
                                    jobs.push(Job::Read(*x, Sort::Rational));
                                }
                                (Sort::Rational, [x, y]) if is(h.rational_product) => {
                                    jobs.push(Job::Product);
                                    jobs.push(Job::Read(*y, Sort::Rational));
                                    jobs.push(Job::Read(*x, Sort::Rational));
                                }
                                _ => return None,
                            }
                        }
                        _ => return None,
                    }
                }
            }
        }
        let read = done.pop()?;
        done.is_empty().then_some(read)
    }

    /// The part a term spells with the constructors of `Part`, or `None`.
    fn part_literal(&self, term: TermId) -> Option<Rational> {
        let h = self.heads;
        let one = Rational::one();
        let ctor = |term: TermId| -> Option<(CtorId, Vec<TermId>)> {
            match self.store.term(term)? {
                Term::App(head, args) => match self.store.term(head)? {
                    Term::Ctor(id, _) => Some((id, self.store.terms(args).to_vec())),
                    _ => None,
                },
                _ => None,
            }
        };
        let natural = |term: TermId| -> Option<Rational> {
            match self.store.term(term)? {
                Term::Nat(id) => Some(Rational::from(self.store.nat(id)?.clone())),
                _ => None,
            }
        };
        let (head, fields) = ctor(term)?;
        let (first, mut rest) = match fields.as_slice() {
            [n] if Some(head) == h.whole => return Some(natural(*n)?.add(&one)),
            [w, rest] if Some(head) == h.fraction => (natural(*w)?, *rest),
            _ => return None,
        };
        let mut terms = Vec::new();
        let tail = loop {
            if terms.len() > MAX_READING_DEPTH {
                return None;
            }
            let (head, fields) = ctor(rest)?;
            match fields.as_slice() {
                [n] if Some(head) == h.last => break natural(*n)?.add(&one).add(&one),
                [n, inner] if Some(head) == h.more => {
                    terms.push(natural(*n)?.add(&one));
                    rest = *inner;
                }
                _ => return None,
            }
        };
        let inverse = |x: &Rational| {
            Rational::new(BigInt::from(x.denominator().clone()), x.numerator().clone())
        };
        let mut above = tail;
        for term in terms.iter().rev() {
            above = term.add(&inverse(&above)?);
        }
        Some(first.add(&inverse(&above)?))
    }

    /// What a proposition says, with a `Not` around it when `negated`: its
    /// facts and differences, in order. `None` when it is not one of the
    /// propositions 3.1 reads.
    fn proposition(&self, term: TermId, negated: bool, atoms: usize) -> Option<Vec<Statement>> {
        let h = self.heads;
        let mut negated = negated;
        let mut term = term;
        let mut steps = 0usize;
        // `Not(P)` is `P` the other way round, and `Not(Not(P))` is `P`.
        let (head, args) = loop {
            steps += 1;
            if steps > MAX_READING_DEPTH {
                return None;
            }
            let Term::App(head, args) = self.store.term(term)? else {
                return None;
            };
            let args = self.store.terms(args).to_vec();
            match (self.store.term(head)?, args.as_slice()) {
                (Term::Global(id, _), [inner]) if Some(id) == h.not => {
                    negated = !negated;
                    term = *inner;
                }
                (node, _) => break (node, args),
            }
        };
        let fact = |term: Poly| Statement::Fact {
            term: term.whole(),
            strict: false,
        };
        let strict = |term: Poly| Statement::Fact {
            term: term.whole(),
            strict: true,
        };
        match (head, args.as_slice()) {
            (Term::Global(id, _), [a, b]) => {
                let order = [
                    (h.natural_less_or_equal, Sort::Natural, false),
                    (h.natural_less, Sort::Natural, true),
                    (h.integer_less_or_equal, Sort::Integer, false),
                    (h.integer_less, Sort::Integer, true),
                    (h.part_less_or_equal, Sort::Part, false),
                    (h.part_less, Sort::Part, true),
                    (h.rational_less_or_equal, Sort::Rational, false),
                    (h.rational_less, Sort::Rational, true),
                ];
                let (_, sort, less) = order.into_iter().find(|(want, ..)| *want == Some(id))?;
                let a = self.number(*a, sort, atoms)?;
                let b = self.number(*b, sort, atoms)?;
                Some(vec![match (sort, less, negated) {
                    // Over whole numbers `a < b` is `b - a - 1 >= 0`, and not
                    // `a <= b` is `a - b - 1 >= 0`.
                    // Over rationals `a < b` is strict.
                    (Sort::Part | Sort::Rational, false, false) => fact(b.minus(&a)),
                    (Sort::Part | Sort::Rational, false, true) => strict(a.minus(&b)),
                    (Sort::Part | Sort::Rational, true, false) => strict(b.minus(&a)),
                    (Sort::Part | Sort::Rational, true, true) => fact(a.minus(&b)),
                    (_, false, false) => fact(b.minus(&a)),
                    (_, false, true) => fact(a.minus(&b).shifted(-1)),
                    (_, true, false) => fact(b.minus(&a).shifted(-1)),
                    (_, true, true) => fact(a.minus(&b)),
                }])
            }
            (Term::TypeCon(id, _), [ty, a, b]) if Some(id) == h.equal => {
                let Term::TypeCon(of, levels) = self.store.term(*ty)? else {
                    return None;
                };
                if levels.len != 0 {
                    return None;
                }
                let sort = if Some(of) == h.natural {
                    Sort::Natural
                } else if Some(of) == h.integer {
                    Sort::Integer
                } else if Some(of) == h.part {
                    Sort::Part
                } else if Some(of) == h.rational {
                    Sort::Rational
                } else {
                    return None;
                };
                let difference = self
                    .number(*a, sort, atoms)?
                    .minus(&self.number(*b, sort, atoms)?);
                Some(match negated {
                    false => vec![
                        fact(difference.clone()),
                        fact(difference.scaled(&minus_one())),
                    ],
                    true => vec![Statement::Differ(difference.whole())],
                })
            }
            _ => None,
        }
    }

    /// The statements of one source, over the whole table.
    fn source(
        &self,
        atoms: &[Atom],
        source: &Source,
        obligations: &mut Vec<u32>,
    ) -> Option<Vec<Statement>> {
        let all = atoms.len();
        match source {
            Source::Hypothesis { read, .. } => self.proposition(*read, false, all),
            Source::Goal { read } => self.proposition(*read, true, all),
            Source::Guarded { guards, result, .. } => {
                // Each premise says its facts, and each of those is a guard
                // (`lang.md` 3.1): an order is one, an `Equal` two.
                let mut said = Vec::new();
                for each in guards {
                    for statement in self.proposition(*each, false, all)? {
                        match statement {
                            Statement::Fact {
                                term,
                                strict: false,
                            } => said.push(term),
                            _ => return None,
                        }
                    }
                }
                if said.is_empty() {
                    return None;
                }
                let mut then = Vec::new();
                for statement in self.proposition(*result, false, all)? {
                    match statement {
                        Statement::Fact {
                            term,
                            strict: false,
                        } => then.push(term),
                        _ => return None,
                    }
                }
                let integer = |term: &Linear| {
                    term.terms
                        .iter()
                        .all(|(u, _)| !self.table.rational.contains(u))
                };
                if !said.iter().all(integer) || !then.iter().all(integer) {
                    return None;
                }
                Some(vec![Statement::Guarded(Guarded { guards: said, then })])
            }
            Source::Defines { atom } => self.defines(atoms, *atom as usize, obligations),
        }
    }

    /// What the rule of atom `at` states.
    fn defines(
        &self,
        atoms: &[Atom],
        at: usize,
        obligations: &mut Vec<u32>,
    ) -> Option<Vec<Statement>> {
        let first = Unknown(*self.table.first.get(at)?);
        match atoms.get(at)? {
            // A part is above zero, and so is a product of parts.
            Atom::Term {
                sort: Sort::Part, ..
            } => Some(vec![Statement::Fact {
                term: Linear::unknown(first),
                strict: true,
            }]),
            Atom::Product(_) if self.table.rational.contains(&first) => {
                Some(vec![Statement::Fact {
                    term: Linear::unknown(first),
                    strict: true,
                }])
            }
            Atom::Term { .. } | Atom::Product(_) => None,
            Atom::Made {
                rule: Made::Depth,
                args,
                proof: Some(_),
            } => {
                // `depth(P)` is the largest of its bounds: the first argument
                // is that largest, a chain of maxima over the others in
                // their order, and the kernel checks that the others are
                // the bounds of `P` (`lang.md` 3.6).
                let (largest, bounds) = args.split_first()?;
                let me = self.table.value(at, Sort::Natural)?;
                let largest = self.number(*largest, Sort::Natural, at)?;
                let mut read = Vec::with_capacity(bounds.len());
                for bound in bounds {
                    read.push(self.number(*bound, Sort::Natural, at)?);
                }
                if !self.largest_of(atoms, &largest, &read) {
                    return None;
                }
                obligations.push(number(at));
                Some(vec![
                    Statement::Fact {
                        term: me.minus(&largest).integral()?,
                        strict: false,
                    },
                    Statement::Fact {
                        term: largest.minus(&me).integral()?,
                        strict: false,
                    },
                ])
            }
            Atom::Made { rule, args, proof } => {
                let (sort, wanted) = made_sorts(*rule);
                if *rule == Made::Depth
                    || args.len() != wanted.len()
                    || proof.is_some() != (*rule == Made::Difference)
                {
                    return None;
                }
                let mut read = Vec::with_capacity(args.len());
                for (arg, sort) in args.iter().zip(wanted) {
                    read.push(self.number(*arg, *sort, at)?);
                }
                let me = self.table.value(at, sort)?;
                let facts = |terms: Vec<Poly>| -> Option<Vec<Statement>> {
                    terms
                        .into_iter()
                        .map(|term| {
                            Some(Statement::Fact {
                                term: term.integral()?,
                                strict: false,
                            })
                        })
                        .collect()
                };
                let guarded = |cases: Vec<(Poly, Vec<Poly>)>| -> Option<Vec<Statement>> {
                    cases
                        .into_iter()
                        .map(|(guard, then)| {
                            Some(Statement::Guarded(Guarded {
                                guards: vec![guard.integral()?],
                                then: then
                                    .iter()
                                    .map(Poly::integral)
                                    .collect::<Option<Vec<Linear>>>()?,
                            }))
                        })
                        .collect()
                };
                let equal = |left: &Poly, right: &Poly| vec![left.minus(right), right.minus(left)];
                match (rule, read.as_slice()) {
                    (Made::Difference, [a, b]) => {
                        obligations.push(number(at));
                        let mut said = equal(&me, &a.minus(b));
                        said.push(a.minus(b));
                        facts(said)
                    }
                    (Made::Truncated, [a, b]) => guarded(vec![
                        (a.minus(b), equal(&me, &a.minus(b))),
                        (b.minus(a).shifted(-1), equal(&me, &Poly::default())),
                    ]),
                    (Made::Half, [a]) => {
                        let twice = me.scaled(&Rational::from(BigInt::from(2)));
                        facts(vec![a.minus(&twice), twice.minus(a).shifted(1)])
                    }
                    (Made::Minimum | Made::IntMinimum, [a, b]) => guarded(vec![
                        (b.minus(a), equal(&me, a)),
                        (a.minus(b).shifted(-1), equal(&me, b)),
                    ]),
                    (Made::Maximum | Made::IntMaximum, [a, b]) => guarded(vec![
                        (a.minus(b), equal(&me, a)),
                        (b.minus(a).shifted(-1), equal(&me, b)),
                    ]),
                    // By zero, the values the prelude gives (`lang.md` 3.1):
                    // a quotient towards zero is `0` and its remainder what
                    // was divided; a floored quotient is `0` at or above zero
                    // and `-1` below, and the modulo what was divided at or
                    // above zero and `0` below.
                    (Made::Towards, [_, k]) if is_zero(k) => facts(equal(&me, &Poly::default())),
                    (Made::TowardsRemainder(_), [x, k]) if is_zero(k) => facts(equal(&me, x)),
                    (Made::Floored, [x, k]) if is_zero(k) => guarded(vec![
                        (x.clone(), equal(&me, &Poly::default())),
                        (
                            x.scaled(&minus_one()).shifted(-1),
                            equal(&me, &Poly::constant(minus_one())),
                        ),
                    ]),
                    (Made::Modulo(_), [x, k]) if is_zero(k) => guarded(vec![
                        (x.clone(), equal(&me, x)),
                        (
                            x.scaled(&minus_one()).shifted(-1),
                            equal(&me, &Poly::default()),
                        ),
                    ]),
                    // By a term that is not a literal, `q` with the product
                    // `n*q`: the two facts under `n >= 1`, and `q = 0` under
                    // `n <= 0`, which is the prelude's value at a divisor of
                    // zero (`lang.md` 3.1).
                    (Made::Quotient, [a, n]) if positive(n).is_none() => {
                        let multiple = self.table.product(&me, n)?;
                        guarded(vec![
                            (
                                n.shifted(-1),
                                vec![a.minus(&multiple), multiple.minus(a).plus(n).shifted(-1)],
                            ),
                            (n.scaled(&minus_one()), vec![me.scaled(&minus_one())]),
                        ])
                    }
                    (Made::Remainder(of), [a, n]) if positive(n).is_none() => {
                        let quotient =
                            self.made_of(atoms, *of as usize, at, Made::Quotient, a, n)?;
                        let multiple = self.table.product(&quotient, n)?;
                        facts(equal(&me, &a.minus(&multiple)))
                    }
                    (Made::Quotient | Made::Floored, [a, k]) => {
                        let k = positive(k)?;
                        let multiple = me.scaled(&k);
                        facts(vec![
                            a.minus(&multiple),
                            multiple.minus(a).plus(&Poly::constant(k)).shifted(-1),
                        ])
                    }
                    (Made::Remainder(of) | Made::Modulo(of), [a, k]) => {
                        let want = match rule {
                            Made::Remainder(_) => Made::Quotient,
                            _ => Made::Floored,
                        };
                        let quotient = self.made_of(atoms, *of as usize, at, want, a, k)?;
                        let k = positive(k)?;
                        facts(equal(&me, &a.minus(&quotient.scaled(&k))))
                    }
                    (Made::Towards, [x, k]) => {
                        let (n, q) = self.towards(&me, k)?;
                        let multiple = q.scaled(&n);
                        let most = Poly::constant(n).shifted(-1);
                        guarded(vec![
                            (
                                x.clone(),
                                vec![x.minus(&multiple), multiple.minus(x).plus(&most)],
                            ),
                            (
                                x.scaled(&minus_one()).shifted(-1),
                                vec![multiple.minus(x), x.minus(&multiple).plus(&most)],
                            ),
                        ])
                    }
                    (Made::TowardsRemainder(of), [x, k]) => {
                        let of = *of as usize;
                        if of >= at {
                            return None;
                        }
                        let Atom::Made {
                            rule: Made::Towards,
                            args: theirs,
                            ..
                        } = atoms.get(of)?
                        else {
                            return None;
                        };
                        let [their_x, their_k] = theirs.as_slice() else {
                            return None;
                        };
                        let their_x = self.number(*their_x, Sort::Integer, of)?;
                        let their_k = self.number(*their_k, Sort::Integer, of)?;
                        let (n, _) = self.towards(&me, k)?;
                        let quotient = self.table.value(of, Sort::Integer)?;
                        let (their_n, q) = self.towards(&quotient, &their_k)?;
                        if their_x != *x || their_n != n {
                            return None;
                        }
                        facts(equal(&me, &x.minus(&q.scaled(&n))))
                    }
                    _ => None,
                }
            }
        }
    }

    /// Whether `largest` is the largest of `bounds` as the reading writes
    /// it: no bound is `0`, one is that bound, and more are the
    /// `natural_maximum` of the largest of all but the last and the last.
    fn largest_of(&self, atoms: &[Atom], largest: &Poly, bounds: &[Poly]) -> bool {
        let mut largest = largest.clone();
        let mut bounds = bounds.to_vec();
        loop {
            match bounds.len() {
                0 => return largest == Poly::default(),
                1 => return bounds.first() == Some(&largest),
                _ => {}
            }
            // The largest is the unknown of a maximum of two, whose second
            // argument is the last bound.
            let Some(unknown) = largest.as_single() else {
                return false;
            };
            let Some(at) = self
                .table
                .first
                .iter()
                .position(|first| *first == unknown.0)
            else {
                return false;
            };
            let Some(Atom::Made {
                rule: Made::Maximum,
                args,
                ..
            }) = atoms.get(at)
            else {
                return false;
            };
            let [before, last] = args.as_slice() else {
                return false;
            };
            let (Some(before), Some(last)) = (
                self.number(*before, Sort::Natural, at),
                self.number(*last, Sort::Natural, at),
            ) else {
                return false;
            };
            if bounds.pop().as_ref() != Some(&last) {
                return false;
            }
            largest = before;
        }
    }

    /// The value of the quotient atom `of`, before `at`, of the rule `want`
    /// with the same `a` and `k`.
    fn made_of(
        &self,
        atoms: &[Atom],
        of: usize,
        at: usize,
        want: Made,
        a: &Poly,
        k: &Poly,
    ) -> Option<Poly> {
        if of >= at {
            return None;
        }
        let Atom::Made { rule, args, .. } = atoms.get(of)? else {
            return None;
        };
        if *rule != want {
            return None;
        }
        let (sort, sorts) = made_sorts(want);
        let [their_a, their_k] = args.as_slice() else {
            return None;
        };
        let [a_sort, k_sort] = sorts else {
            return None;
        };
        if self.number(*their_a, *a_sort, of)? != *a || self.number(*their_k, *k_sort, of)? != *k {
            return None;
        }
        self.table.value(of, sort)
    }

    /// For an `integer_total_quotient` atom of value `me` by `k`: the
    /// distance of `k` from zero, and the quotient by that distance.
    fn towards(&self, me: &Poly, k: &Poly) -> Option<(Rational, Poly)> {
        let k = k.as_constant()?;
        if *k.denominator() != BigUint::from(1u8) || k.is_zero() {
            return None;
        }
        Some(match k.is_negative() {
            true => (k.negate(), me.scaled(&minus_one())),
            false => (k.clone(), me.clone()),
        })
    }
}

/// `-1`.
fn minus_one() -> Rational {
    Rational::from(BigInt::from(-1))
}

/// Whether a reading is the literal zero.
fn is_zero(k: &Poly) -> bool {
    k.as_constant().is_some_and(|k| *k == Rational::zero())
}

/// The literal a reading is, when it is a whole number above zero.
fn positive(k: &Poly) -> Option<Rational> {
    let k = k.as_constant()?;
    (k.is_positive() && *k.denominator() == BigUint::from(1u8)).then(|| k.clone())
}

/// `at` as a number of the format.
fn number(at: usize) -> u32 {
    u32::try_from(at).unwrap_or(u32::MAX)
}

/// The problem `sources` state over `atoms` (`compiler.md` 3.5): the facts,
/// the differences and the guarded facts of each source in its order.
///
/// # Cost
///
/// One [`Table::of`], then each reading once, each linear in its size, and
/// one [`Problem::check`].
pub fn fold<S: Terms>(
    store: &S,
    builtins: &Builtins,
    atoms: &[Atom],
    sources: &[Source],
) -> Result<Folded, Unread> {
    let table = Table::of(atoms)?;
    let reader = Reader::new(store, builtins, &table);
    let mut folded = Folded {
        first: table.first.clone(),
        ..Folded::default()
    };
    let mut products: Vec<lus_term::arith::problem::Product> = table
        .monomials
        .iter()
        .map(|(factors, unknown)| lus_term::arith::problem::Product {
            unknown: *unknown,
            factors: factors.clone(),
        })
        .collect();
    products.sort_by_key(|product| product.unknown);
    // Each atom of sort `Integer`, and each integer a rule makes, is two
    // unknowns `u - v`.
    let signed = table
        .first
        .iter()
        .zip(&table.value_sort)
        .filter(|(_, sort)| **sort == Some(Sort::Integer))
        .map(|(first, _)| (Unknown(*first), Unknown(first.saturating_add(1))))
        .collect();
    let mut problem = Problem {
        unknowns: table.unknowns,
        rational: table.rational.clone(),
        products,
        signed,
        ..Problem::new()
    };
    for (at, source) in sources.iter().enumerate() {
        let from = number(at);
        let statements = reader
            .source(atoms, source, &mut folded.obligations)
            .ok_or(Unread::Source(from))?;
        for statement in statements {
            match statement {
                Statement::Fact { term, strict } => {
                    if strict {
                        problem.strict.insert(number(problem.facts.len()));
                    }
                    problem.facts.push(term);
                    folded.facts.push(from);
                }
                Statement::Differ(term) => {
                    problem.differ.push(term);
                    folded.differ.push(from);
                }
                Statement::Guarded(guarded) => {
                    problem.guarded.push(guarded);
                    folded.guarded.push(from);
                }
            }
        }
    }
    // A statement that `Problem::check` refuses is named by its source.
    if let Err(place) = problem.check() {
        use lus_term::arith::problem::Place;
        let source = match place {
            Place::Fact(at) | Place::Strict(at) => folded.facts.get(at as usize),
            Place::Differ(at) => folded.differ.get(at as usize),
            Place::Guard(at) | Place::Then { guarded: at, .. } => folded.guarded.get(at as usize),
            Place::Rational(_) | Place::Product(_) => None,
        };
        return Err(Unread::Source(
            source.copied().unwrap_or(number(sources.len())),
        ));
    }
    folded.problem = problem;
    Ok(folded)
}

/// The heads of the readings, so that the checker writes what the fold
/// reads: one per name, `None` where the library does not declare it.
///
/// # Cost
///
/// One lookup in `builtins` for each head of a reading: constant time.
pub fn reading_heads(builtins: &Builtins) -> ReadingHeads {
    let h = Heads::of(builtins);
    ReadingHeads {
        natural_sum: h.natural_sum,
        natural_product: h.natural_product,
        signed_difference: h.signed_difference,
        integer_sum: h.integer_sum,
        integer_negation: h.integer_negation,
        integer_product: h.integer_product,
        part_sum: h.part_sum,
        part_half: h.part_half,
        part_product: h.part_product,
        not: h.not,
        equal: h.equal,
    }
}

/// The heads the checker writes readings with (see [`reading_heads`]).
#[derive(Clone, Copy, Debug)]
pub struct ReadingHeads {
    /// `natural_sum`.
    pub natural_sum: Option<GlobalId>,
    /// `natural_product`.
    pub natural_product: Option<GlobalId>,
    /// `signed_difference`.
    pub signed_difference: Option<GlobalId>,
    /// `integer_sum`.
    pub integer_sum: Option<GlobalId>,
    /// `integer_negation`.
    pub integer_negation: Option<GlobalId>,
    /// `integer_product`.
    pub integer_product: Option<GlobalId>,
    /// `part_sum`.
    pub part_sum: Option<GlobalId>,
    /// `part_half`.
    pub part_half: Option<GlobalId>,
    /// `part_product`.
    pub part_product: Option<GlobalId>,
    /// `Not`.
    pub not: Option<GlobalId>,
    /// `Equal`.
    pub equal: Option<TypeConId>,
}

/// An empty range, for a head written with no instance.
pub fn no_levels() -> Range<TermId> {
    Range::new(0, 0)
}
