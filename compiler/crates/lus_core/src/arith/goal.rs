//! The head of a proposition, as 3.1 and `decide` read it (`lang.md` 3.1,
//! 2.12).
//!
//! A proposition is read by its head as written, before it is computed. Only
//! when the head is no form of the list is it computed, one call at a time,
//! and read as soon as its head is one. Every reader of a goal, of a
//! hypothesis and of a claim of `decide` asks this one walk, so each reads
//! the same head of the same proposition.

use crate::eval::{Cx, Unfolding, force_at_with};
use crate::value::Value;
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::GlobalId;
use lus_term::library::Known;
use lus_term::signature::Builtins;

/// An order that 3.1 reads where its call stands (`lang.md` 3.1).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Order {
    /// `NaturalLessOrEqual(a, b)`.
    NaturalLessOrEqual,
    /// `NaturalLess(a, b)`.
    NaturalLess,
    /// `IntegerLessOrEqual(x, y)`.
    IntegerLessOrEqual,
    /// `IntegerLess(x, y)`.
    IntegerLess,
    /// `PartLessOrEqual(p, q)`.
    PartLessOrEqual,
    /// `PartLess(p, q)`.
    PartLess,
    /// `RationalLessOrEqual(x, y)`.
    RationalLessOrEqual,
    /// `RationalLess(x, y)`.
    RationalLess,
}

impl Order {
    /// The eight orders with the name each is.
    const KNOWN: [(Order, Known); 8] = [
        (Order::NaturalLessOrEqual, Known::PreludeNaturalLessOrEqual),
        (Order::NaturalLess, Known::PreludeNaturalLess),
        (Order::IntegerLessOrEqual, Known::PreludeIntegerLessOrEqual),
        (Order::IntegerLess, Known::PreludeIntegerLess),
        (Order::PartLessOrEqual, Known::MemoryPartLessOrEqual),
        (Order::PartLess, Known::MemoryPartLess),
        (
            Order::RationalLessOrEqual,
            Known::RationalsRationalLessOrEqual,
        ),
        (Order::RationalLess, Known::RationalsRationalLess),
    ];

    /// The order a global is, if it is one.
    fn of(builtins: &Builtins, id: GlobalId) -> Option<Order> {
        Order::KNOWN
            .into_iter()
            .find(|(_, known)| builtins.global(*known) == Some(id))
            .map(|(order, _)| order)
    }

    /// True for the strict orders.
    ///
    /// # Cost
    ///
    /// Constant: one comparison.
    pub fn is_strict(self) -> bool {
        matches!(
            self,
            Order::NaturalLess | Order::IntegerLess | Order::PartLess | Order::RationalLess
        )
    }
}

/// The head of a proposition, read before each step of computing it.
#[derive(Clone, Debug)]
pub enum Head<'r> {
    /// `Not(P)`, with `P`.
    Not(Value<'r>),
    /// One of the orders, with its two sides.
    Order(Order, Value<'r>, Value<'r>),
    /// A call of another global of the list asked, with its arguments.
    Call(GlobalId, Vec<Value<'r>>),
    /// No head of the list was met: the proposition computed as far as it
    /// goes.
    Computed(Value<'r>),
}

/// Which globals stop the walk, besides `Not` and the orders.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Stops {
    /// The forms of a goal of section 3: `Filled`, `NoSize` and the three
    /// claims of floats.
    Goal,
    /// The claims of the table of `decide`: the orders of the integer types
    /// and the three claims of floats.
    Decide,
}

impl Stops {
    /// The names this list stops at, past `Not` and the orders.
    fn known(self) -> &'static [Known] {
        match self {
            Stops::Goal => &[
                Known::PreludeFilled,
                Known::PreludeNoSize,
                Known::FloatsBefore,
                Known::FloatsBeforeOrSame,
                Known::FloatsSame,
            ],
            Stops::Decide => &[
                Known::FixedIntegersFixedIntegerLess,
                Known::FixedIntegersFixedIntegerLessOrEqual,
                Known::FloatsBefore,
                Known::FloatsBeforeOrSame,
                Known::FloatsSame,
            ],
        }
    }
}

/// The head of `ty` as 3.1 reads a goal or a hypothesis (`lang.md` 3.1).
///
/// # Cost
///
/// One [`force_at_with`] without unfolding for each call the walk steps
/// through, at most `MAX_DEPTH`; past that, one force of what is left.
pub fn goal_head<'r>(cx: &Cx<'r>, ty: &Value<'r>) -> Result<Head<'r>, CoreError> {
    head(cx, ty, Stops::Goal)
}

/// The head of a proposition, read before each step of computing it, with
/// the walk stopped at `Not`, the six orders and the names of `stops`.
///
/// `Less(T, order, a, b)` and `LessOrEqual(T, order, a, b)` of the prelude
/// at `Natural`, `Integer` or `Part` whose instance is not known yet are read
/// as that number's own order, by their type argument (`lang.md` 3.1): the
/// table fills the instance at the end of the definition. Once the instance
/// is known the call is computed as any other, and the table's instance
/// gives the number's own order in one step.
///
/// # Cost
///
/// As [`goal_head`].
pub fn head<'r>(cx: &Cx<'r>, ty: &Value<'r>, stops: Stops) -> Result<Head<'r>, CoreError> {
    let builtins = *cx.signature().builtins();
    let not = builtins.global(Known::PreludeNot);
    let others: Vec<GlobalId> = stops
        .known()
        .iter()
        .filter_map(|known| builtins.global(*known))
        .collect();
    let mut at = force_at_with(cx, *ty, 0, Unfolding::No)?;
    for _ in 0..MAX_DEPTH {
        if let Some((id, args)) = at.call() {
            if Some(id) == not
                && let [inner] = args
            {
                return Ok(Head::Not(*inner));
            }
            if let Some(order) = Order::of(&builtins, id)
                && let [left, right] = args
            {
                return Ok(Head::Order(order, *left, *right));
            }
            if others.contains(&id) {
                return Ok(Head::Call(id, args.to_vec()));
            }
            if let Some(head) = generic_order(cx, &builtins, id, args)? {
                return Ok(head);
            }
        }
        let Value::Unfold(_, _, work) = &at else {
            return Ok(Head::Computed(at));
        };
        at = force_at_with(cx, work.get(cx, 0)?, 0, Unfolding::No)?;
    }
    Ok(Head::Computed(force_at_with(cx, at, 0, Unfolding::Yes)?))
}

/// `Less(T, order, a, b)` or `LessOrEqual(T, order, a, b)` at a number whose
/// instance is still unknown, read as the number's own order.
fn generic_order<'r>(
    cx: &Cx<'r>,
    builtins: &Builtins,
    id: GlobalId,
    args: &[Value<'r>],
) -> Result<Option<Head<'r>>, CoreError> {
    let strict = if builtins.global(Known::PreludeLess) == Some(id) {
        true
    } else if builtins.global(Known::PreludeLessOrEqual) == Some(id) {
        false
    } else {
        return Ok(None);
    };
    let [ty, order, left, right] = args else {
        return Ok(None);
    };
    if !matches!(
        force_at_with(cx, *order, 0, Unfolding::No)?,
        Value::Flex(..)
    ) {
        return Ok(None);
    }
    let Value::TypeCon(number, held, ..) = force_at_with(cx, *ty, 0, Unfolding::Yes)? else {
        return Ok(None);
    };
    if !held.is_empty() {
        return Ok(None);
    }
    let own = if builtins.type_con(Known::PreludeNatural) == Some(number) {
        [Order::NaturalLess, Order::NaturalLessOrEqual]
    } else if builtins.type_con(Known::PreludeInteger) == Some(number) {
        [Order::IntegerLess, Order::IntegerLessOrEqual]
    } else if builtins.type_con(Known::MemoryPart) == Some(number) {
        [Order::PartLess, Order::PartLessOrEqual]
    } else if builtins.type_con(Known::RationalsRational) == Some(number) {
        [Order::RationalLess, Order::RationalLessOrEqual]
    } else {
        return Ok(None);
    };
    let order = if strict { own[0] } else { own[1] };
    Ok(Some(Head::Order(order, *left, *right)))
}

/// True when a forced type is the prelude's `Empty`: the goal that says the
/// hypotheses contradict each other, and the hypothesis that refutes any
/// goal (`lang.md` 3.1). Another type with no constructor is neither.
///
/// # Cost
///
/// Constant time.
pub fn is_empty<'r>(builtins: &Builtins, forced: &Value<'r>) -> bool {
    matches!(forced, Value::TypeCon(id, args, ..)
        if args.is_empty() && builtins.type_con(Known::PreludeEmpty) == Some(*id))
}

/// True when a forced type is the prelude's `Unit`, a type of one value: a
/// goal that computes to it holds by `.Unit` (`lang.md` 3.1).
///
/// # Cost
///
/// Constant time.
pub fn is_unit<'r>(builtins: &Builtins, forced: &Value<'r>) -> bool {
    matches!(forced, Value::TypeCon(id, args, ..)
        if args.is_empty() && builtins.type_con(Known::PreludeUnit) == Some(*id))
}

/// The two sides of `NaturalLessOrEqual(a, b)`, and of `NaturalLess(a, b)`
/// read as `NaturalLessOrEqual(.Successor(a), b)`, when [`goal_head`] reads
/// one of the two. `None` for any other proposition.
///
/// # Cost
///
/// One [`goal_head`].
pub fn natural_at_most<'r>(
    cx: &Cx<'r>,
    ty: &Value<'r>,
) -> Result<Option<(Value<'r>, Value<'r>)>, CoreError> {
    Ok(match goal_head(cx, ty)? {
        Head::Order(Order::NaturalLessOrEqual, left, right) => Some((left, right)),
        Head::Order(Order::NaturalLess, left, right) => {
            let Some(successor) = cx
                .signature()
                .builtins()
                .ctor(Known::PreludeNaturalSuccessor)
            else {
                return Ok(None);
            };
            let after = crate::make::ctor_value(cx, successor, cx.region().run(vec![left]));
            Some((after, right))
        }
        _ => None,
    })
}

/// An entry of the table of `decide` with every argument it takes, by
/// position in the order of its binders (`lang.md` 2.12).
#[derive(Clone, Debug)]
pub struct Entry<'r> {
    /// The entry.
    pub known: Known,
    /// Its arguments, keys and operands.
    pub args: Vec<Value<'r>>,
    /// The type of its last two arguments, the operands, where the claim
    /// says it.
    pub operands: Option<Value<'r>>,
}

/// How `decide` decides a claim (`lang.md` 2.12).
#[derive(Clone, Debug)]
pub enum Decision<'r> {
    /// One entry of the table.
    Entry(Entry<'r>),
    /// `Not(P)` of a `P` no instruction decides the negation of: the
    /// decision of `P` with its two cases swapped, by `decide_not`.
    Not(Value<'r>, Box<Decision<'r>>),
}

/// The claims of the table read by their global head, with the entry of
/// each and the number its operands are, where the entry is a ghost function
/// of them alone.
const BY_HEAD: [(Known, Known, Option<Known>); 11] = [
    (
        Known::FixedIntegersFixedIntegerLess,
        Known::FixedIntegersDecideFixedIntegerLess,
        None,
    ),
    (
        Known::FixedIntegersFixedIntegerLessOrEqual,
        Known::FixedIntegersDecideFixedIntegerLessOrEqual,
        None,
    ),
    (Known::FloatsBefore, Known::FloatsDecideBefore, None),
    (
        Known::FloatsBeforeOrSame,
        Known::FloatsDecideBeforeOrSame,
        None,
    ),
    (Known::FloatsSame, Known::FloatsDecideSame, None),
    (
        Known::PreludeNaturalLess,
        Known::PreludeDecideNaturalLess,
        Some(Known::PreludeNatural),
    ),
    (
        Known::PreludeNaturalLessOrEqual,
        Known::PreludeDecideNaturalLessOrEqual,
        Some(Known::PreludeNatural),
    ),
    (
        Known::PreludeIntegerLess,
        Known::PreludeDecideIntegerLess,
        Some(Known::PreludeInteger),
    ),
    (
        Known::PreludeIntegerLessOrEqual,
        Known::PreludeDecideIntegerLessOrEqual,
        Some(Known::PreludeInteger),
    ),
    (
        Known::MemoryPartLess,
        Known::MemoryDecidePartLess,
        Some(Known::MemoryPart),
    ),
    (
        Known::MemoryPartLessOrEqual,
        Known::MemoryDecidePartLessOrEqual,
        Some(Known::MemoryPart),
    ),
];

/// How `decide(claim)` decides it: the head of the claim is read before
/// each step of computing it, as 3.1 reads a goal, and the first row of the
/// table that matches is taken (`lang.md` 2.12). `Not` of an equality of
/// the machine or of two addresses is one instruction, the inverse of the
/// equality; `Not` of any other row is that row with its cases swapped.
/// `None` where no step reaches a row.
///
/// # Cost
///
/// One [`head`] of the claim, and one more for each `Not` around it, at
/// most `MAX_DEPTH`.
pub fn decision<'r>(cx: &Cx<'r>, claim: &Value<'r>) -> Result<Option<Decision<'r>>, CoreError> {
    let mut nots = Vec::new();
    let mut at = head(cx, claim, Stops::Decide)?;
    let found = loop {
        let Head::Not(inner) = at else {
            break entry(cx, &at, false)?.map(Decision::Entry);
        };
        let under = head(cx, &inner, Stops::Decide)?;
        if let Some(found) = entry(cx, &under, true)? {
            break Some(Decision::Entry(found));
        }
        if nots.len() >= MAX_DEPTH as usize {
            return Ok(None);
        }
        nots.push(inner);
        at = under;
    };
    Ok(found.map(|mut decision| {
        while let Some(inner) = nots.pop() {
            decision = Decision::Not(inner, Box::new(decision));
        }
        decision
    }))
}

/// The entry of the table at a head read by [`head`]; with `negated`, the
/// instruction that decides `Not` of it, where one does.
fn entry<'r>(cx: &Cx<'r>, at: &Head<'r>, negated: bool) -> Result<Option<Entry<'r>>, CoreError> {
    let builtins = *cx.signature().builtins();
    let number = |known: Option<Known>| {
        known
            .and_then(|known| builtins.type_con(known))
            .map(|id| crate::make::type_con_value(cx, id, cx.region().run(Vec::new())))
    };
    let (id, args) = match at {
        Head::Order(order, left, right) => {
            let known = Order::KNOWN
                .into_iter()
                .find(|(one, _)| one == order)
                .map(|(_, known)| known);
            (
                known.and_then(|known| builtins.global(known)),
                vec![*left, *right],
            )
        }
        Head::Call(id, args) => (Some(*id), args.clone()),
        Head::Computed(Value::TypeCon(id, args, ..))
            if builtins.type_con(Known::PreludeEqual) == Some(*id) =>
        {
            let [ty, left, right] = args.as_ref() else {
                return Ok(None);
            };
            return equality_entry(cx, &builtins, (ty, left, right), negated);
        }
        Head::Not(_) | Head::Computed(_) => return Ok(None),
    };
    let Some(id) = id else {
        return Ok(None);
    };
    if negated {
        // `Not(Same(a, b))` of two floats is one instruction.
        return Ok(
            (builtins.global(Known::FloatsSame) == Some(id)).then_some(Entry {
                known: Known::FloatsDecideNotSame,
                args,
                operands: None,
            }),
        );
    }
    Ok(BY_HEAD
        .iter()
        .find(|(claim, ..)| builtins.global(*claim) == Some(id))
        .map(|(_, known, operands)| Entry {
            known: *known,
            args,
            operands: number(*operands),
        }))
}

/// The entry that decides `Equal(ty, left, right)`, or with `negated` its
/// `Not`: between two `address(at = p)`, between two values of an integer
/// type, and, not negated, of `Natural`, of `Integer` or of `Part`.
fn equality_entry<'r>(
    cx: &Cx<'r>,
    builtins: &Builtins,
    (ty, left, right): (&Value<'r>, &Value<'r>, &Value<'r>),
    negated: bool,
) -> Result<Option<Entry<'r>>, CoreError> {
    // Two addresses are compared by their numbers, one instruction each way.
    let address = builtins.global(Known::MemoryAddress);
    let one = force_at_with(cx, *left, 0, Unfolding::No)?;
    let other = force_at_with(cx, *right, 0, Unfolding::No)?;
    if let (Some((first, [pointee, at_one])), Some((second, [_, at_other]))) =
        (one.call(), other.call())
        && address == Some(first)
        && address == Some(second)
    {
        let known = match negated {
            false => Known::MemoryDecideAddressEqual,
            true => Known::MemoryDecideAddressNotEqual,
        };
        return Ok(Some(Entry {
            known,
            args: vec![*pointee, *at_one, *at_other],
            operands: None,
        }));
    }
    let forced = force_at_with(cx, *ty, 0, Unfolding::Yes)?;
    if let Some((sign, width)) = crate::integer::keys_at(cx, &forced, 0)? {
        let known = match negated {
            false => Known::FixedIntegersDecideFixedIntegerEqual,
            true => Known::FixedIntegersDecideFixedIntegerNotEqual,
        };
        return Ok(Some(Entry {
            known,
            args: vec![sign, width, *left, *right],
            operands: Some(forced),
        }));
    }
    // The equality of two numbers of the prelude or two parts is a ghost
    // function by recursion, and `Not` of it is `decide_not` around it.
    let Value::TypeCon(id, held, ..) = forced else {
        return Ok(None);
    };
    if negated || !held.is_empty() {
        return Ok(None);
    }
    let known = if builtins.type_con(Known::PreludeNatural) == Some(id) {
        Known::PreludeDecideNaturalEqual
    } else if builtins.type_con(Known::PreludeInteger) == Some(id) {
        Known::PreludeDecideIntegerEqual
    } else if builtins.type_con(Known::MemoryPart) == Some(id) {
        Known::MemoryDecidePartEqual
    } else {
        return Ok(None);
    };
    Ok(Some(Entry {
        known,
        args: vec![*left, *right],
        operands: Some(forced),
    }))
}
