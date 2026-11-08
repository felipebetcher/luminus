//! The functions and claims of the library each binary operator stands for
//! (`lang.md` 2.12).

use lus_syntax::ast::BinOp;
use lus_term::library::Known;

/// What the operands of a function or a claim an operator stands for are
/// (`lang.md` 2.12).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum OperandsOf {
    /// Two `Natural`.
    Natural,
    /// Two `Integer`.
    Integer,
    /// Two values of one integer type, after its keys.
    Machine,
    /// Two floats of one type, after its precision.
    Float,
    /// Two parts.
    Part,
    /// Two values of any one type, after it.
    Any,
}

/// Where the two operands of a call an operator stands for are among its
/// arguments.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Operands {
    /// After this many arguments; a proof the operator owes follows them.
    At(usize),
    /// The last two, after the type or the keys.
    Last,
}

/// A function or a claim of the library an operator stands for.
#[derive(Clone, Copy, Debug)]
pub struct OperatorRow {
    /// The function or the claim.
    pub known: Known,
    /// The operator.
    pub op: BinOp,
    /// What its operands are.
    pub of: OperandsOf,
    /// Where its operands are.
    pub operands: Operands,
    /// Whether the operator is its one spelling, so a call of it by name is
    /// LUS2046 (`lang.md` 2.12). `part_sum` and `part_product` are written
    /// by name too.
    pub spelled: bool,
}

/// One row of [`OPERATORS`].
const fn row(known: Known, op: BinOp, of: OperandsOf, operands: Operands) -> OperatorRow {
    OperatorRow {
        known,
        op,
        of,
        operands,
        spelled: true,
    }
}

/// The functions and the claims each operator stands for, by what its
/// operands are (`lang.md` 2.12). `>` and `>=` are `<` and `<=` with their
/// operands swapped, and `!=` is `Not` of `==`. Each number's own definitions
/// are named only so the checker finds them; a message writes the operator
/// in their place.
pub const OPERATORS: [OperatorRow; 25] = {
    use BinOp::{Add, Div, EqEq, Le, Lt, Mul, Ne, Rem, Sub};
    use Operands::{At, Last};
    use OperandsOf::{Any, Float, Integer, Machine, Natural, Part};
    [
        row(Known::PreludeNaturalSum, Add, Natural, At(0)),
        row(Known::PreludeIntegerSum, Add, Integer, At(0)),
        row(Known::PreludeNaturalDifference, Sub, Natural, At(0)),
        row(Known::PreludeIntegerDifference, Sub, Integer, At(0)),
        row(Known::PreludeNaturalProduct, Mul, Natural, At(0)),
        row(Known::PreludeIntegerProduct, Mul, Integer, At(0)),
        row(Known::PreludeNaturalQuotient, Div, Natural, At(0)),
        row(Known::PreludeIntegerQuotient, Div, Integer, At(0)),
        row(Known::PreludeNaturalRemainder, Rem, Natural, At(0)),
        row(Known::PreludeIntegerRemainder, Rem, Integer, At(0)),
        row(Known::PreludeNaturalLess, Lt, Natural, At(0)),
        row(Known::PreludeIntegerLess, Lt, Integer, At(0)),
        row(Known::PreludeNaturalLessOrEqual, Le, Natural, At(0)),
        row(Known::PreludeIntegerLessOrEqual, Le, Integer, At(0)),
        row(Known::FixedIntegersFixedIntegerLess, Lt, Machine, Last),
        row(
            Known::FixedIntegersFixedIntegerLessOrEqual,
            Le,
            Machine,
            Last,
        ),
        row(Known::FloatsBefore, Lt, Float, Last),
        row(Known::FloatsBeforeOrSame, Le, Float, Last),
        row(Known::FloatsSame, EqEq, Float, Last),
        row(Known::MemoryPartLess, Lt, Part, Last),
        row(Known::MemoryPartLessOrEqual, Le, Part, Last),
        OperatorRow {
            spelled: false,
            ..row(Known::MemoryPartSum, Add, Part, At(0))
        },
        OperatorRow {
            spelled: false,
            ..row(Known::MemoryPartProduct, Mul, Part, At(0))
        },
        row(Known::PreludeEqual, EqEq, Any, Last),
        // `Not(Equal(a, b))` is `a != b`: its one argument is the equation.
        row(Known::PreludeNot, Ne, Any, At(0)),
    ]
};

/// The function or the claim `op` stands for on operands of `of`, where
/// there is one.
///
/// # Cost
///
/// A scan of [`OPERATORS`].
pub fn operator_known(op: BinOp, of: OperandsOf) -> Option<Known> {
    OPERATORS
        .iter()
        .find(|row| row.op == op && row.of == of)
        .map(|row| row.known)
}

/// The functions of the prelude that read an instance of the trait of their
/// operation, with the operator each is where the table fills the instance
/// (`lang.md` 2.12, 4.7), and the field of the trait that is the operation.
pub const TRAIT_OPERATORS: [(Known, Option<BinOp>, &str); 9] = [
    (Known::PreludeLess, Some(BinOp::Lt), "Less"),
    (Known::PreludeLessOrEqual, Some(BinOp::Le), "LessOrEqual"),
    (Known::PreludeSum, Some(BinOp::Add), "sum"),
    (Known::PreludeDifference, Some(BinOp::Sub), "difference"),
    (Known::PreludeProduct, Some(BinOp::Mul), "product"),
    (Known::PreludeQuotientOf, Some(BinOp::Div), "quotient"),
    (Known::PreludeRemainderOf, Some(BinOp::Rem), "remainder"),
    (Known::PreludeMinimum, None, "minimum"),
    (Known::PreludeMaximum, None, "maximum"),
];
