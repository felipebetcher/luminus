//! Linear arithmetic in conversion (`lang.md` 1.5): a number of `Natural` or
//! of `Integer` built from sums, products by a closed number and differences
//! that hold their bound is read as a linear form over what it does not read,
//! its atoms, and two such numbers are one where their forms are.
//!
//! A difference `natural_difference(a, b, p)` holds a proof `p` of `b <= a`,
//! so it is `a - b` exactly, never truncated: the form reads it so, with a
//! coefficient below zero. Two forms equal as forms over the integers are
//! equal at every value of their atoms where every bound holds, which is
//! every value the scope can give. So `len + { cap - len }` is `cap`, and
//! `a + b` is `b + a`.
//!
//! The rule is tried only where the comparison as the two stand found them
//! different, and only where one side reads a sum, a product or a
//! difference: two constructors or two literals are compared as they are.

use num_bigint::BigInt;

use super::Conversion;
use crate::eval::{Cx, Unfolding, force_at_with};
use crate::value::Value;
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::library::Known;

/// Which number a form is of.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Number {
    Natural,
    Integer,
}

/// A number read as `constant + sum of coefficient * atom`. An atom may
/// stand more than once: two atoms are one where conversion says so, which
/// only the comparison asks.
struct Form<'r> {
    constant: BigInt,
    terms: Vec<(Number, Value<'r>, BigInt)>,
    /// True where a sum, a product or a difference was read.
    computed: bool,
}

/// The heads the form reads, each `None` where the prelude does not have it.
struct Heads {
    zero: Option<lus_term::ids::CtorId>,
    successor: Option<lus_term::ids::CtorId>,
    non_negative: Option<lus_term::ids::CtorId>,
    negative: Option<lus_term::ids::CtorId>,
    sum: Option<lus_term::ids::GlobalId>,
    product: Option<lus_term::ids::GlobalId>,
    difference: Option<lus_term::ids::GlobalId>,
    signed_difference: Option<lus_term::ids::GlobalId>,
    integer_sum: Option<lus_term::ids::GlobalId>,
    integer_difference: Option<lus_term::ids::GlobalId>,
    integer_negation: Option<lus_term::ids::GlobalId>,
    integer_product: Option<lus_term::ids::GlobalId>,
}

impl Heads {
    fn of(cx: &Cx<'_>) -> Heads {
        let builtins = cx.signature().builtins();
        Heads {
            zero: builtins.ctor(Known::PreludeNaturalZero),
            successor: builtins.ctor(Known::PreludeNaturalSuccessor),
            non_negative: builtins.ctor(Known::PreludeIntegerNonNegative),
            negative: builtins.ctor(Known::PreludeIntegerNegative),
            sum: builtins.global(Known::PreludeNaturalSum),
            product: builtins.global(Known::PreludeNaturalProduct),
            difference: builtins.global(Known::PreludeNaturalDifference),
            signed_difference: builtins.global(Known::PreludeSignedDifference),
            integer_sum: builtins.global(Known::PreludeIntegerSum),
            integer_difference: builtins.global(Known::PreludeIntegerDifference),
            integer_negation: builtins.global(Known::PreludeIntegerNegation),
            integer_product: builtins.global(Known::PreludeIntegerProduct),
        }
    }

    /// The number a value is of by its head, where its head says.
    fn number(&self, value: &Value<'_>) -> Option<Number> {
        match value {
            Value::Nat(_) => Some(Number::Natural),
            Value::Ctor(id, _, ..) if Some(*id) == self.zero || Some(*id) == self.successor => {
                Some(Number::Natural)
            }
            Value::Ctor(id, _, ..)
                if Some(*id) == self.non_negative || Some(*id) == self.negative =>
            {
                Some(Number::Integer)
            }
            _ => {
                let (id, _) = value.call()?;
                let id = Some(id);
                if id == self.sum || id == self.product || id == self.difference {
                    Some(Number::Natural)
                } else if id == self.signed_difference
                    || id == self.integer_sum
                    || id == self.integer_difference
                    || id == self.integer_negation
                    || id == self.integer_product
                {
                    Some(Number::Integer)
                } else {
                    None
                }
            }
        }
    }

    /// Adds `scale` times `value`, a number of `number`, to `form`.
    fn read<'r>(
        &self,
        cx: &Cx<'r>,
        value: Value<'r>,
        number: Number,
        scale: BigInt,
        form: &mut Form<'r>,
        rec: u32,
    ) -> Result<(), CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let rec = rec + 1;
        let value = force_at_with(cx, value, rec, Unfolding::No)?;
        if scale == BigInt::ZERO {
            return Ok(());
        }
        if self.number(&value) != Some(number) {
            form.terms.push((number, value, scale));
            return Ok(());
        }
        if let Value::Nat(n) = value {
            form.constant += scale * BigInt::from((*n).clone());
            return Ok(());
        }
        if let Value::Ctor(id, args, ..) = &value {
            let last = args.last().copied();
            let id = Some(*id);
            match last {
                // `.Successor(m)` is `m + 1`, and `.Negative(p)` is `-(p + 1)`.
                Some(inner) if id == self.successor => {
                    form.constant += &scale;
                    return self.read(cx, inner, Number::Natural, scale, form, rec);
                }
                Some(inner) if id == self.non_negative => {
                    return self.read(cx, inner, Number::Natural, scale, form, rec);
                }
                Some(inner) if id == self.negative => {
                    form.constant -= &scale;
                    return self.read(cx, inner, Number::Natural, -scale, form, rec);
                }
                _ => return Ok(()),
            }
        }
        let Some((id, args)) = value.call() else {
            form.terms.push((number, value, scale));
            return Ok(());
        };
        let id = Some(id);
        let args = args.to_vec();
        match args.as_slice() {
            [a, b] if id == self.sum || id == self.integer_sum => {
                form.computed = true;
                self.read(cx, *a, number, scale.clone(), form, rec)?;
                self.read(cx, *b, number, scale, form, rec)
            }
            // The proof of `b <= a` makes the difference exact.
            [a, b, _] if id == self.difference => {
                form.computed = true;
                self.read(cx, *a, number, scale.clone(), form, rec)?;
                self.read(cx, *b, number, -scale, form, rec)
            }
            [a, b] if id == self.integer_difference => {
                form.computed = true;
                self.read(cx, *a, number, scale.clone(), form, rec)?;
                self.read(cx, *b, number, -scale, form, rec)
            }
            [a, b] if id == self.signed_difference => {
                form.computed = true;
                self.read(cx, *a, Number::Natural, scale.clone(), form, rec)?;
                self.read(cx, *b, Number::Natural, -scale, form, rec)
            }
            [a] if id == self.integer_negation => {
                form.computed = true;
                self.read(cx, *a, number, -scale, form, rec)
            }
            [a, b] if id == self.product || id == self.integer_product => {
                // A product is linear where one side is closed.
                let one = self.closed(cx, *a, number, rec)?;
                let other = self.closed(cx, *b, number, rec)?;
                match (one, other) {
                    (Some(k), _) => {
                        form.computed = true;
                        self.read(cx, *b, number, scale * k, form, rec)
                    }
                    (None, Some(k)) => {
                        form.computed = true;
                        self.read(cx, *a, number, scale * k, form, rec)
                    }
                    (None, None) => {
                        form.terms.push((number, value, scale));
                        Ok(())
                    }
                }
            }
            _ => {
                form.terms.push((number, value, scale));
                Ok(())
            }
        }
    }

    /// The value of `value` where it reads as a closed number.
    fn closed<'r>(
        &self,
        cx: &Cx<'r>,
        value: Value<'r>,
        number: Number,
        rec: u32,
    ) -> Result<Option<BigInt>, CoreError> {
        let mut form = Form {
            constant: BigInt::ZERO,
            terms: Vec::new(),
            computed: false,
        };
        self.read(cx, value, number, BigInt::from(1), &mut form, rec)?;
        Ok(form.terms.is_empty().then_some(form.constant))
    }
}

/// Whether the arithmetic of conversion reads a call of `id`: such a call
/// converts with other forms of its number, so nothing may tell it apart
/// from them by its head.
///
/// # Cost
///
/// Eight looks in the table of the library.
///
/// # Called by
///
/// `crate::arith::translate::print_into`.
pub(crate) fn reads_call(cx: &Cx<'_>, id: lus_term::ids::GlobalId) -> bool {
    let heads = Heads::of(cx);
    [
        heads.sum,
        heads.product,
        heads.difference,
        heads.signed_difference,
        heads.integer_sum,
        heads.integer_difference,
        heads.integer_negation,
        heads.integer_product,
    ]
    .contains(&Some(id))
}

impl<'r> Conversion<'_, 'r> {
    /// Whether `left` and `right`, found different as they stand, are one
    /// number by their linear forms. `None` where neither reads a sum, a
    /// product or a difference, or the two are not of one number.
    ///
    /// # Cost
    ///
    /// One walk of each side down to its atoms, then one comparison of each
    /// atom with each distinct atom before it: quadratic in the count of
    /// atoms.
    pub(super) fn arithmetic(
        &mut self,
        at: super::At,
        left: &Value<'r>,
        right: &Value<'r>,
    ) -> Result<Option<bool>, CoreError> {
        let heads = Heads::of(self.cx);
        let rec = at.rec;
        let left = force_at_with(self.cx, *left, rec, Unfolding::No)?;
        let right = force_at_with(self.cx, *right, rec, Unfolding::No)?;
        let number = match (heads.number(&left), heads.number(&right)) {
            (Some(one), Some(other)) if one != other => return Ok(None),
            (Some(one), _) | (None, Some(one)) => one,
            (None, None) => return Ok(None),
        };
        let empty = || Form {
            constant: BigInt::ZERO,
            terms: Vec::new(),
            computed: false,
        };
        let (mut mine, mut theirs) = (empty(), empty());
        heads.read(self.cx, left, number, BigInt::from(1), &mut mine, rec)?;
        heads.read(self.cx, right, number, BigInt::from(1), &mut theirs, rec)?;
        if !mine.computed && !theirs.computed {
            return Ok(None);
        }
        if mine.constant != theirs.constant {
            return Ok(Some(false));
        }
        // The atoms of both sides, each with its coefficient on the left less
        // its coefficient on the right.
        let mut atoms: Vec<(Number, Value<'r>, BigInt)> = Vec::new();
        let sides = mine
            .terms
            .into_iter()
            .chain(theirs.terms.into_iter().map(|(n, v, k)| (n, v, -k)));
        for (number, value, scale) in sides {
            let mut place = None;
            for (at_place, (other_number, other, _)) in atoms.iter().enumerate() {
                if *other_number != number {
                    continue;
                }
                let one = value.identity().is_some() && value.identity() == other.identity();
                if one || self.converts(at, other, &value)? {
                    place = Some(at_place);
                    break;
                }
            }
            match place {
                Some(place) => atoms[place].2 += scale,
                None => atoms.push((number, value, scale)),
            }
        }
        Ok(Some(atoms.iter().all(|(_, _, k)| *k == BigInt::ZERO)))
    }
}
