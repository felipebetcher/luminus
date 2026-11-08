//! Linear arithmetic in conversion (`lang.md` 1.5). A number of `Natural`
//! or `Integer` is read as a constant and a sum of atoms, each with a
//! coefficient: a literal and `.Zero` are constants, `.Successor(m)` is
//! `m + 1`, `.NonNegative(m)` is `m` and `.Negative(p)` is `-(p + 1)`;
//! `natural_sum` and `integer_sum` add, `integer_difference` and
//! `signed_difference` subtract, `integer_negation` negates, a product by a
//! closed number scales, and `natural_difference(a, b, p)` is `a - b`
//! exactly, since `p` proves `b <= a`. Anything else is an atom. Two numbers
//! one of which reads a sum, a product or a difference are convertible
//! where their constants are equal and, with atoms that convert taken as
//! one, every coefficient of the left less the right is zero.

use lus_core::ids::{CtorId, GlobalId, Lvl};
use lus_core::library::Known;
use lus_core::store::Terms;
use num_bigint::BigInt;

use crate::conv::Answer;
use crate::value::{Elim, Value, ValueKind};
use crate::{Kernel, Refusal};

/// How deep a reading goes before what is left is an atom.
const READ_DEPTH: u32 = 256;

/// Which number a reading is of.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Number {
    Natural,
    Integer,
}

/// What a number reads as.
#[derive(Default)]
struct Reading {
    constant: BigInt,
    atoms: Vec<(Number, Value, BigInt)>,
    /// Whether a sum, a product or a difference was read.
    computed: bool,
}

/// The constructors and functions of the prelude that a reading knows.
struct Names {
    zero: Option<CtorId>,
    successor: Option<CtorId>,
    non_negative: Option<CtorId>,
    negative: Option<CtorId>,
    natural_sum: Option<GlobalId>,
    natural_product: Option<GlobalId>,
    natural_difference: Option<GlobalId>,
    signed_difference: Option<GlobalId>,
    integer_sum: Option<GlobalId>,
    integer_difference: Option<GlobalId>,
    integer_negation: Option<GlobalId>,
    integer_product: Option<GlobalId>,
}

impl Names {
    fn of<S: Terms>(kernel: &Kernel<'_, S>) -> Names {
        let builtins = kernel.signature.builtins();
        Names {
            zero: builtins.ctor(Known::PreludeNaturalZero),
            successor: builtins.ctor(Known::PreludeNaturalSuccessor),
            non_negative: builtins.ctor(Known::PreludeIntegerNonNegative),
            negative: builtins.ctor(Known::PreludeIntegerNegative),
            natural_sum: builtins.global(Known::PreludeNaturalSum),
            natural_product: builtins.global(Known::PreludeNaturalProduct),
            natural_difference: builtins.global(Known::PreludeNaturalDifference),
            signed_difference: builtins.global(Known::PreludeSignedDifference),
            integer_sum: builtins.global(Known::PreludeIntegerSum),
            integer_difference: builtins.global(Known::PreludeIntegerDifference),
            integer_negation: builtins.global(Known::PreludeIntegerNegation),
            integer_product: builtins.global(Known::PreludeIntegerProduct),
        }
    }

    /// The callee and the arguments of a call.
    fn call(value: &Value) -> Option<(GlobalId, &[Value])> {
        match value.kind() {
            ValueKind::Global(id, spine, ..) => match spine.as_slice() {
                [Elim::App(args)] => Some((*id, args.as_slice())),
                _ => None,
            },
            _ => None,
        }
    }

    /// The number `value` is of, where its head says.
    fn number(&self, value: &Value) -> Option<Number> {
        match value.kind() {
            ValueKind::Nat(_) => return Some(Number::Natural),
            ValueKind::Ctor(id, _, ..) => {
                let id = Some(*id);
                if id == self.zero || id == self.successor {
                    return Some(Number::Natural);
                }
                if id == self.non_negative || id == self.negative {
                    return Some(Number::Integer);
                }
                return None;
            }
            _ => {}
        }
        let (id, _) = Self::call(value)?;
        let id = Some(id);
        if id == self.natural_sum || id == self.natural_product || id == self.natural_difference {
            Some(Number::Natural)
        } else if [
            self.signed_difference,
            self.integer_sum,
            self.integer_difference,
            self.integer_negation,
            self.integer_product,
        ]
        .contains(&id)
        {
            Some(Number::Integer)
        } else {
            None
        }
    }

    /// Adds `scale` times `value`, of `number`, to `reading`.
    fn read(&self, value: &Value, number: Number, scale: BigInt, reading: &mut Reading) {
        self.read_at(value, number, scale, reading, 0);
    }

    /// [`Names::read`], `rec` levels down. Past [`READ_DEPTH`] what is left
    /// is an atom, which conversion compares with its own bound.
    fn read_at(
        &self,
        value: &Value,
        number: Number,
        scale: BigInt,
        reading: &mut Reading,
        rec: u32,
    ) {
        if scale == BigInt::ZERO {
            return;
        }
        if rec >= READ_DEPTH || self.number(value) != Some(number) {
            reading.atoms.push((number, value.clone(), scale));
            return;
        }
        match value.kind() {
            ValueKind::Nat(n) => {
                reading.constant += scale * BigInt::from(n.clone());
                return;
            }
            ValueKind::Ctor(id, args, ..) => {
                let id = Some(*id);
                let Some(inner) = args.as_slice().last() else {
                    return;
                };
                if id == self.successor {
                    reading.constant += &scale;
                    self.read_at(inner, Number::Natural, scale, reading, rec + 1);
                } else if id == self.non_negative {
                    self.read_at(inner, Number::Natural, scale, reading, rec + 1);
                } else if id == self.negative {
                    reading.constant -= &scale;
                    self.read_at(inner, Number::Natural, -scale, reading, rec + 1);
                }
                return;
            }
            _ => {}
        }
        let Some((id, args)) = Self::call(value) else {
            reading.atoms.push((number, value.clone(), scale));
            return;
        };
        let id = Some(id);
        match args {
            [a, b] if id == self.natural_sum || id == self.integer_sum => {
                reading.computed = true;
                self.read_at(a, number, scale.clone(), reading, rec + 1);
                self.read_at(b, number, scale, reading, rec + 1);
            }
            [a, b, _] if id == self.natural_difference => {
                reading.computed = true;
                self.read_at(a, number, scale.clone(), reading, rec + 1);
                self.read_at(b, number, -scale, reading, rec + 1);
            }
            [a, b] if id == self.integer_difference => {
                reading.computed = true;
                self.read_at(a, number, scale.clone(), reading, rec + 1);
                self.read_at(b, number, -scale, reading, rec + 1);
            }
            [a, b] if id == self.signed_difference => {
                reading.computed = true;
                self.read_at(a, Number::Natural, scale.clone(), reading, rec + 1);
                self.read_at(b, Number::Natural, -scale, reading, rec + 1);
            }
            [a] if id == self.integer_negation => {
                reading.computed = true;
                self.read_at(a, number, -scale, reading, rec + 1);
            }
            [a, b] if id == self.natural_product || id == self.integer_product => {
                match (self.closed(a, number), self.closed(b, number)) {
                    (Some(k), _) => {
                        reading.computed = true;
                        self.read_at(b, number, scale * k, reading, rec + 1);
                    }
                    (None, Some(k)) => {
                        reading.computed = true;
                        self.read_at(a, number, scale * k, reading, rec + 1);
                    }
                    (None, None) => reading.atoms.push((number, value.clone(), scale)),
                }
            }
            _ => reading.atoms.push((number, value.clone(), scale)),
        }
    }

    /// The number `value` is, where it reads with no atom.
    fn closed(&self, value: &Value, number: Number) -> Option<BigInt> {
        let mut reading = Reading::default();
        self.read(value, number, BigInt::from(1), &mut reading);
        reading.atoms.is_empty().then_some(reading.constant)
    }
}

/// Whether `left` and `right`, found different as they stand, are one
/// number by their readings: `None` where neither reads a sum, a product or
/// a difference, or the two are not of one number. Two atoms are one where
/// `same` says they convert. The arithmetic of the checker's conversion
/// reads the same, from `lang.md` 1.5.
///
/// # Cost
///
/// One walk of each side down to its atoms, then one comparison of each
/// atom with each distinct atom before it: quadratic in the count of atoms,
/// a few in any number a program writes.
///
/// # Called by
///
/// `crate::conv::compare_values`.
pub(crate) fn one_number<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    depth: Lvl,
    (left, right): (&Value, &Value),
    same: fn(&mut Kernel<'_, S>, Lvl, &Value, &Value) -> Result<Answer, Refusal>,
) -> Result<Option<bool>, Refusal> {
    let names = Names::of(kernel);
    let number = match (names.number(left), names.number(right)) {
        (Some(one), Some(other)) if one != other => return Ok(None),
        (Some(one), _) | (None, Some(one)) => one,
        (None, None) => return Ok(None),
    };
    let (mut mine, mut theirs) = (Reading::default(), Reading::default());
    names.read(left, number, BigInt::from(1), &mut mine);
    names.read(right, number, BigInt::from(1), &mut theirs);
    if !mine.computed && !theirs.computed {
        return Ok(None);
    }
    if mine.constant != theirs.constant {
        return Ok(Some(false));
    }
    let mut atoms: Vec<(Number, Value, BigInt)> = Vec::new();
    let sides = mine
        .atoms
        .into_iter()
        .chain(theirs.atoms.into_iter().map(|(n, v, k)| (n, v, -k)));
    for (number, value, scale) in sides {
        let mut place = None;
        for (at, (other_number, other, _)) in atoms.iter().enumerate() {
            if *other_number == number && same(kernel, depth, other, &value)? == Answer::Equal {
                place = Some(at);
                break;
            }
        }
        match place {
            Some(at) => atoms[at].2 += scale,
            None => atoms.push((number, value, scale)),
        }
    }
    Ok(Some(atoms.iter().all(|(_, _, k)| *k == BigInt::ZERO)))
}
