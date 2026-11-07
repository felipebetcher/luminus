//! Operators that no binding stands in front of (`lang.md` 2.12), and the
//! names an operator is the one spelling of.
//!
//! Where a type is expected a comparison is its claim: `a < b` is
//! `FixedIntegerLess(a, b)` on two integers of one type, `NaturalLess(a, b)` on two `Natural`, and
//! `a == b` is `Equal(a, b)`. Where a `Natural` or an `Integer` is expected, `+`, `-`,
//! `*`, `/` and `%` are the functions of those numbers, with no width, and
//! an operand of a machine type is read by `natural` or `integer`. Any other
//! operator is the machine's: the call of its extern, bound in front of its
//! statement by `hoist.rs`, or, in an erased position where no statement
//! stands, erased where it is.
//!
//! The functions and the claims an operator stands for, written by name
//! where the operator would make them, are each an error that names the
//! operator, and so is `natural(x)` or `integer(x)` written as an operand that the
//! operator reads so anyway. The definition is still checked as the name
//! says, which is what the operator makes, so one run reports every one.

use lus_core::error::CoreError;
use lus_core::ids::{Origin, TermId};
use lus_core::integer::Sign;
use lus_core::library::Known;
use lus_core::term::Term;
use lus_core::value::Value;
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_syntax::ast::{Arg, BinOp, Expr, ExprId, Under};

use crate::call::{Entry, Matched};
use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};

/// The two numbers of specification (`lang.md` 2.11).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Number {
    /// `Natural`.
    Nat,
    /// `Integer`.
    Int,
}

/// What an operand is, read off its text.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Shape {
    /// An operator of arithmetic, through blocks that only group.
    Arithmetic,
    /// A form that takes its type from its place: a literal, a constructor,
    /// a list, a hole, a lambda, or a block or a `match` whose value is one.
    Untyped,
    /// Anything else, which is inferred.
    Typed,
}

/// One operand of an operator, as far as it is read.
struct Operand<'r> {
    /// Where it is written.
    expr: ExprId,
    /// What it is.
    shape: Shape,
    /// The term and the type it was inferred at, when it was.
    read: Option<(TermId, Value<'r>)>,
    /// The term it is as a number, when it is made already.
    made: Option<TermId>,
}

impl<'r> Operand<'r> {
    fn new(ctx: &Ctx<'_, 'r>, expr: ExprId) -> Self {
        Operand {
            expr,
            shape: shape(ctx, expr, 0),
            read: None,
            made: None,
        }
    }
}

/// An operator where no binding stands in front of it: a claim where a type
/// is expected, a function of `Natural` or of `Integer` where one of those is
/// expected or is the type of an operand, and the machine's operator erased
/// where it stands otherwise.
///
/// # Called by
///
/// `crate::operator::binary`.
pub fn unbound<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    expected: Option<&Value<'r>>,
) -> Elab<'r, (TermId, Value<'r>)> {
    let Expr::Binary { op, .. } = ctx.expr(expr) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let forced = match expected {
        Some(expected) => Some(ctx.force(expected)?),
        None => None,
    };
    if op.compares() {
        if matches!(forced, Some(Value::Sort(..))) {
            return claim(ctx, expr);
        }
        // Anywhere else a comparison decides its proposition: one of
        // numbers or parts through the ghost entries, where it stands
        // (`lang.md` 2.12).
        if let Some(made) = decided_comparison(ctx, expr)? {
            return Ok(made);
        }
        return crate::hoist::erased_operator(ctx, expr, expected, [None, None]);
    }
    if let Some(forced) = &forced
        && let Some(number) = number_of(ctx, forced)?
    {
        let (term, _) = arithmetic(ctx, expr, Some(number), false)?;
        return Ok((term, number_type(ctx, expr, number)?));
    }
    // Where a `Part` is expected, `+` and `*` are the sum and the product of
    // parts (`lang.md` 2.11).
    if let Some(forced) = &forced
        && is_part(ctx, forced)
        && matches!(op, BinOp::Add | BinOp::Mul)
    {
        let operands = operands_of(ctx, expr)?;
        return part_arithmetic(ctx, expr, operands);
    }
    // Nothing gives the number: an operand that is one makes the operator
    // that number's, and any other is the machine's.
    let mut operands = operands_of(ctx, expr)?;
    read_typed(ctx, &mut operands)?;
    if matches!(op, BinOp::Add | BinOp::Mul) && part_read(ctx, &operands)? {
        return part_arithmetic(ctx, expr, operands);
    }
    let mut number = strong_number(ctx, &operands)?;
    // A number where a word is expected: the operator there is the
    // machine's, and an operand of a number is no integer type.
    if number.is_some()
        && let Some(forced) = &forced
        && of_the_machine(ctx, forced)?
    {
        return Err(crate::hoist::number_where_a_word_is_expected(ctx, expr));
    }
    let machine = machine_read(ctx, &operands)?;
    // A constructor is of a number, which has some; an integer type has none.
    if number.is_none() && !machine {
        number = constructor_number(ctx, &operands)?;
    }
    // An operand that is an operator says what it is, read alone.
    if number.is_none() && !machine {
        for operand in &mut operands {
            if operand.shape == Shape::Arithmetic && operand.read.is_none() {
                let read = crate::expr::infer(ctx, operand.expr)?;
                number = number_of(ctx, &read.1)?;
                operand.read = Some(read);
                break;
            }
        }
    }
    if let Some(number) = number {
        let (term, _) = arithmetic_of(ctx, expr, operands, Some(number), false)?;
        return Ok((term, number_type(ctx, expr, number)?));
    }
    let [one, other] = operands;
    crate::hoist::erased_operator(ctx, expr, expected, [one.read, other.read])
}

/// Whether an operand read so far is a `Part`.
fn part_read<'r>(ctx: &mut Ctx<'_, 'r>, operands: &[Operand<'r>; 2]) -> Elab<'r, bool> {
    for operand in operands {
        if let Some((_, ty)) = &operand.read {
            let forced = ctx.force(ty)?;
            if is_part(ctx, &forced) {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// Reads alone the first operand of a claim that is an operator of
/// arithmetic, and keeps the reading where it is a part: `p + q` of two
/// parts is no number of `Natural` or of `Integer`. Any other reading is undone,
/// and the operand is read as a number by the claim.
fn part_arithmetic_read<'r>(
    ctx: &mut Ctx<'_, 'r>,
    operands: &mut [Operand<'r>; 2],
) -> Elab<'r, bool> {
    for operand in operands.iter_mut() {
        if operand.shape != Shape::Arithmetic || operand.read.is_some() {
            continue;
        }
        let checkpoint = ctx.checkpoint();
        let read = match crate::expr::infer(ctx, operand.expr) {
            Ok(read) => read,
            Err(error @ (ElabError::Move(_) | ElabError::Bind(_) | ElabError::NotChecked(_))) => {
                return Err(error);
            }
            Err(_) => {
                ctx.rewind(checkpoint);
                return Ok(false);
            }
        };
        let forced = ctx.force(&read.1)?;
        if is_part(ctx, &forced) {
            operand.read = Some(read);
            return Ok(true);
        }
        ctx.rewind(checkpoint);
        return Ok(false);
    }
    Ok(false)
}

/// `a + b` and `a * b` of two parts: `part_sum` and `part_product` of
/// `memory.lus`, which owe nothing (`lang.md` 2.11). An operand with no type
/// of its own is checked as a part, so `1/2` there is a literal of `Part`.
fn part_arithmetic<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    mut operands: [Operand<'r>; 2],
) -> Elab<'r, (TermId, Value<'r>)> {
    let Expr::Binary { op, .. } = ctx.expr(expr) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let known = match op {
        BinOp::Add => Known::MemoryPartSum,
        BinOp::Mul => Known::MemoryPartOf,
        _ => return Err(ElabError::Core(CoreError::Malformed)),
    };
    let ty = part_type(ctx, expr)?;
    let mut terms: Vec<TermId> = Vec::with_capacity(2);
    for operand in &mut operands {
        terms.push(as_number(ctx, operand, &ty)?);
    }
    let [a, b] = terms.as_slice() else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let origin = ctx.origin_of_expr(expr);
    let term = applied(ctx, known, &[(*a, ty), (*b, ty)], origin)?;
    Ok((term, ty))
}

/// `Part` of `memory.lus`, as a value, for the operator `expr`.
fn part_type<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId) -> Elab<'r, Value<'r>> {
    let Some(id) = ctx.cx().signature().builtins().type_con(Known::MemoryPart) else {
        return Err(missing(ctx.expr_loc(expr), Known::MemoryPart));
    };
    Ok(Value::TypeCon(id, lus_core::region::Thin::empty()))
}

/// Whether an operator whose binding a hoist point made stands where a
/// number or a type is expected, where it is no operator of the machine.
///
/// # Called by
///
/// `crate::operator::binary`.
pub fn expects_no_machine<'r>(ctx: &mut Ctx<'_, 'r>, expected: &Value<'r>) -> Elab<'r, bool> {
    let forced = ctx.force(expected)?;
    Ok(matches!(forced, Value::Sort(..)) || number_of(ctx, &forced)?.is_some())
}

/// Whether a type written in the source is `Natural`, `Integer` or a sort, read off
/// its text: `Type`, or a name of the library's `Natural` or `Integer`, under a mark
/// or none. A hoist point binds no operator that is the value of a binding
/// declared so.
///
/// # Called by
///
/// `crate::hoist::once`.
pub fn written_no_machine<'r>(ctx: &mut Ctx<'_, 'r>, declared: ExprId) -> Elab<'r, bool> {
    let mut own = declared;
    for _ in 0..lus_core::error::MAX_DEPTH {
        match ctx.expr(own) {
            Expr::Marked { inner, .. } => own = inner,
            Expr::Type => return Ok(true),
            Expr::Name(_) => {
                let Some(global) = crate::names::global_named(ctx, own) else {
                    return Ok(false);
                };
                let term = ctx.add(Term::Global(global), Origin::CHECKER);
                let value = ctx.eval(term)?;
                return Ok(number_of(ctx, &value)?.is_some());
            }
            _ => return Ok(false),
        }
    }
    Ok(false)
}

/// For each argument written in a call of a declared function, whether its
/// binder is of `Natural`, of `Integer` or of a sort: an operator given there is no
/// operator of the machine. Read off the declared type, by name or by the
/// place among the binders given by position; a binder whose type is not
/// one of those three by its head is none of them.
///
/// # Called by
///
/// `crate::hoist::operators`.
pub fn number_arguments<'r>(
    ctx: &mut Ctx<'_, 'r>,
    ast: &lus_syntax::ast::Ast,
    call: ExprId,
) -> Vec<bool> {
    let Expr::Call { head, args } = *ast.expr(call) else {
        return Vec::new();
    };
    let written = ast.args(args).to_vec();
    if !written
        .iter()
        .any(|arg| shape(ctx, arg.value, 0) == Shape::Arithmetic)
    {
        return Vec::new();
    }
    let Some(global) = crate::names::global_named(ctx, head) else {
        return Vec::new();
    };
    let Some(ty) = ctx.cx().signature().global(global).map(|decl| decl.ty) else {
        return Vec::new();
    };
    let Some(Term::Pi(telescope, _, _)) = ctx.cx().store().term(ty) else {
        return Vec::new();
    };
    let Some(binders) = ctx.cx().store().telescope(telescope).map(<[_]>::to_vec) else {
        return Vec::new();
    };
    let mut next = 0usize;
    let mut out: Vec<bool> = Vec::with_capacity(written.len());
    for arg in &written {
        let binder = match arg.name {
            Some(name) => {
                let wanted = ctx.text(name.sym).to_string();
                binders
                    .iter()
                    .find(|binder| ctx.text_of(binder.name) == wanted)
                    .copied()
            }
            None => {
                let at = binders
                    .iter()
                    .skip(next)
                    .position(|binder| binder.role == lus_core::term::Role::Positional)
                    .map(|found| found.saturating_add(next));
                if let Some(at) = at {
                    next = at.saturating_add(1);
                }
                at.and_then(|at| binders.get(at).copied())
            }
        };
        let numbers = match binder {
            Some(binder) => closed_no_machine(ctx, binder.ty).unwrap_or(false),
            None => false,
        };
        out.push(numbers);
    }
    out
}

/// Whether a type in the store is a sort, or names `Natural` or `Integer` by its
/// head with nothing it stands under.
fn closed_no_machine<'r>(ctx: &mut Ctx<'_, 'r>, ty: TermId) -> Elab<'r, bool> {
    match ctx.cx().store().term(ty) {
        Some(Term::Sort(..)) => Ok(true),
        Some(Term::Global(_) | Term::TypeCon(_)) => {
            let value = ctx.eval_in(&lus_core::value::Env::empty(), ty)?;
            Ok(number_of(ctx, &value)?.is_some())
        }
        _ => Ok(false),
    }
}

/// What an operator a hoist point binds is: the function of `Natural` or of
/// `Integer` where an operand is one of those, with its term and its type, or
/// the machine's, with the operands read so far. The operand with a type of
/// its own is read first, as the machine's operator reads it, and the other
/// one too where the first one's type is still to be found (`lang.md` 2.12).
///
/// # Called by
///
/// `crate::hoist::one_operator`, `crate::hoist::whole_call`.
pub fn bound_operator<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId) -> Elab<'r, Bound<'r>> {
    let Expr::Binary { op, lhs, rhs } = ctx.expr(expr) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let checkpoint = ctx.checkpoint();
    let mut operands = [Operand::new(ctx, lhs), Operand::new(ctx, rhs)];
    // An operand that is an operator is bound in front already, and is
    // read as the local it is.
    for operand in &mut operands {
        if operand.shape == Shape::Arithmetic {
            operand.shape = Shape::Typed;
        }
    }
    let first = match operands
        .iter()
        .position(|operand| operand.shape == Shape::Typed)
    {
        Some(first) => first,
        None => return Ok(Bound::Machine([None, None])),
    };
    let mut flexible = false;
    if let Some(operand) = operands.get_mut(first) {
        let read = crate::expr::infer(ctx, operand.expr)?;
        flexible = matches!(ctx.force(&read.1)?, Value::Flex(..));
        operand.read = Some(read);
    }
    if flexible
        && let Some(operand) = operands
            .iter_mut()
            .find(|operand| operand.shape == Shape::Typed && operand.read.is_none())
    {
        operand.read = Some(crate::expr::infer(ctx, operand.expr)?);
    }
    let numbers = strong_number(ctx, &operands)?.is_some();
    let part = part_read(ctx, &operands)?;
    // A comparison of two numbers or two parts decides its proposition by
    // the ghost entries of `decide`, where it stands: no instruction runs
    // it (`lang.md` 2.12).
    if op.compares() && (numbers || part || constructor_number(ctx, &operands)?.is_some()) {
        ctx.rewind(checkpoint);
        if let Some((term, ty)) = decided_comparison(ctx, expr)? {
            return Ok(Bound::Number(term, ty));
        }
        return Ok(Bound::Machine([None, None]));
    }
    // The sum and the product of two parts are no instruction either.
    if !op.compares() && part {
        let (term, ty) = part_arithmetic(ctx, expr, operands)?;
        return Ok(Bound::Number(term, ty));
    }
    if op.compares() || !numbers {
        let [one, other] = operands;
        return Ok(Bound::Machine([one.read, other.read]));
    }
    let (term, number) = arithmetic_of(ctx, expr, operands, None, false)?;
    Ok(Bound::Number(term, number_type(ctx, expr, number)?))
}

/// A comparison where a value is expected and its operands are numbers or
/// parts, by their own types or as operators of arithmetic: the decision of
/// its proposition, `decide(P)` where it stands, through the ghost entries
/// of the prelude and of `memory.lus` (`lang.md` 2.12). `None` where the
/// operands are of no such type, or `decide` has no entry for the claim:
/// the comparison is then the machine's.
///
/// # Cost
///
/// A reading of the operands, undone, then the claim and its decision,
/// which read them again.
///
/// # Called by
///
/// [`unbound`], [`bound_operator`].
fn decided_comparison<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
) -> Elab<'r, Option<(TermId, Value<'r>)>> {
    if !compares_numbers(ctx, expr)? {
        return Ok(None);
    }
    let origin = ctx.origin_of_expr(expr);
    let (claimed, _) = claim(ctx, expr)?;
    let value = ctx.eval(claimed)?;
    let Some(made) = crate::decide::decided(ctx, &value, origin)? else {
        return Ok(None);
    };
    let builtins = *ctx.cx().signature().builtins();
    let Some(decision) = builtins.type_con(Known::PreludeDecision) else {
        return Err(missing(ctx.expr_loc(expr), Known::PreludeDecision));
    };
    let wanted = Value::TypeCon(decision, ctx.cx().region().run(vec![value]));
    let term = crate::expr::check_against(ctx, made.term, &made.result, &wanted, origin)?;
    Ok(Some((term, wanted)))
}

/// Whether the operands of a comparison are numbers or parts: one is of
/// `Natural`, `Integer` or `Part` by its own type, or is a constructor of a number,
/// or is an operator of arithmetic whose value is one. What is read to tell
/// is undone.
fn compares_numbers<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId) -> Elab<'r, bool> {
    let checkpoint = ctx.checkpoint();
    let found = numbers_read(ctx, expr);
    ctx.rewind(checkpoint);
    match found {
        Ok(found) => Ok(found),
        Err(error @ (ElabError::Move(_) | ElabError::Bind(_) | ElabError::NotChecked(_))) => {
            Err(error)
        }
        Err(_) => Ok(false),
    }
}

/// The reading of [`compares_numbers`], which its caller undoes.
fn numbers_read<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId) -> Elab<'r, bool> {
    let mut operands = operands_of(ctx, expr)?;
    if constructor_number(ctx, &operands)?.is_some() {
        return Ok(true);
    }
    for operand in operands.iter_mut() {
        if operand.shape == Shape::Untyped {
            continue;
        }
        let (_, ty) = crate::expr::infer(ctx, operand.expr)?;
        let forced = ctx.force(&ty)?;
        if number_of(ctx, &forced)?.is_some() || is_part(ctx, &forced) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// What [`bound_operator`] found.
pub enum Bound<'r> {
    /// The function of a number, and its type.
    Number(TermId, Value<'r>),
    /// The machine's operator, with what was read of the left and the right
    /// operand.
    Machine([Option<(TermId, Value<'r>)>; 2]),
}

/// The two operands of an operator.
fn operands_of<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId) -> Elab<'r, [Operand<'r>; 2]> {
    let Expr::Binary { lhs, rhs, .. } = ctx.expr(expr) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    Ok([Operand::new(ctx, lhs), Operand::new(ctx, rhs)])
}

/// Whether an operand read so far is of an integer type or a float type.
fn machine_read<'r>(ctx: &mut Ctx<'_, 'r>, operands: &[Operand<'r>; 2]) -> Elab<'r, bool> {
    for operand in operands {
        if let Some((_, ty)) = &operand.read {
            let forced = ctx.force(ty)?;
            if lus_core::integer::keys_at(ctx.cx(), &forced, 0)?.is_some()
                || precision_of(ctx, &forced)?.is_some()
            {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// The number whose constructor an operand is: `.Successor` of `Natural`, `.NonNegative`
/// of `Integer`. The numbers are the only ones with constructors.
fn constructor_number<'r>(
    ctx: &mut Ctx<'_, 'r>,
    operands: &[Operand<'r>; 2],
) -> Elab<'r, Option<Number>> {
    for operand in operands {
        let Some(name) = constructor_name(ctx, operand.expr, 0) else {
            continue;
        };
        for number in [Number::Nat, Number::Int] {
            let ty = number_type(ctx, operand.expr, number)?;
            if crate::names::constructor_of(ctx, &ty, name)?.is_some() {
                return Ok(Some(number));
            }
        }
    }
    Ok(None)
}

/// Whether an expression is a constructor of `Natural` or of `Integer`, applied or
/// not, by its name.
pub(crate) fn number_constructor<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId) -> bool {
    let Some(name) = constructor_name(ctx, expr, 0) else {
        return false;
    };
    [Number::Nat, Number::Int].into_iter().any(|number| {
        let Ok(ty) = number_type(ctx, expr, number) else {
            return false;
        };
        matches!(crate::names::constructor_of(ctx, &ty, name), Ok(Some(_)))
    })
}

/// The name of the constructor an expression is, applied or not, through
/// blocks that only group.
fn constructor_name<'r>(
    ctx: &Ctx<'_, 'r>,
    expr: ExprId,
    rec: u32,
) -> Option<lus_syntax::intern::Symbol> {
    if rec >= lus_core::error::MAX_DEPTH {
        return None;
    }
    match ctx.expr(expr) {
        Expr::Ctor(name) => Some(name.sym),
        Expr::Call { head, .. } => match ctx.expr(head) {
            Expr::Ctor(name) => Some(name.sym),
            _ => None,
        },
        Expr::Block {
            stmts,
            tail: Some(tail),
        } if ctx.stmt_list(stmts).is_empty() => constructor_name(ctx, tail, rec.saturating_add(1)),
        _ => None,
    }
}

/// Reads each operand of a claim that has a type of its own, the left one
/// first, and the right one against the type of the left one where it is
/// of that type. Where the left one cannot be read alone, the right one is
/// read first and the left one is checked against its type: the order the
/// two are written in does not decide whether a claim checks, as it does
/// not for the arguments of a call (`lang.md` 2.3).
fn read_claim_operands<'r>(ctx: &mut Ctx<'_, 'r>, operands: &mut [Operand<'r>; 2]) -> Elab<'r, ()> {
    let [lhs, rhs] = operands;
    if lhs.shape == Shape::Typed {
        let checkpoint = ctx.checkpoint();
        match crate::expr::infer(ctx, lhs.expr) {
            Ok(read) => lhs.read = Some(read),
            Err(error @ (ElabError::Move(_) | ElabError::Bind(_) | ElabError::NotChecked(_))) => {
                return Err(error);
            }
            Err(error) if rhs.shape != Shape::Typed => return Err(error),
            Err(error) => {
                ctx.rewind(checkpoint);
                match crate::expr::infer(ctx, rhs.expr) {
                    Ok(read) => rhs.read = Some(read),
                    Err(_) => return Err(error),
                }
                lhs.shape = Shape::Untyped;
                return Ok(());
            }
        }
    }
    if rhs.shape != Shape::Typed {
        return Ok(());
    }
    // The right one is checked against the type of the left one, as the
    // second argument of `Equal` is; where it is of another type, a `Natural`
    // beside a word, it is read alone.
    if let Some((_, ty)) = lhs.read {
        // A word beside a word of another type is read alone: the two meet as
        // numbers (`lang.md` 2.12), and a cast between them has nothing to
        // prove it.
        if lus_core::integer::keys_at(ctx.cx(), &ctx.force(&ty)?, 0)?.is_some() {
            let checkpoint = ctx.checkpoint();
            if let Ok((term, found)) = crate::expr::infer(ctx, rhs.expr) {
                let forced = ctx.force(&found)?;
                let apart = match (
                    lus_core::integer::keys_at(ctx.cx(), &ctx.force(&ty)?, 0)?,
                    lus_core::integer::keys_at(ctx.cx(), &forced, 0)?,
                ) {
                    (Some((sign, width)), Some((other_sign, other_width))) => {
                        let read = |ctx: &Ctx<'_, 'r>,
                                    sign: &Value<'r>,
                                    width: &Value<'r>|
                         -> Elab<'r, _> {
                            Ok((
                                lus_core::integer::sign_at(ctx.cx(), sign, 0)?,
                                lus_core::integer::width_at(ctx.cx(), width, 0)?,
                            ))
                        };
                        let mine = read(ctx, &sign, &width)?;
                        let theirs = read(ctx, &other_sign, &other_width)?;
                        mine.0.is_some()
                            && mine.1.is_some()
                            && theirs.0.is_some()
                            && theirs.1.is_some()
                            && mine != theirs
                    }
                    _ => false,
                };
                if apart {
                    rhs.read = Some((term, found));
                    return Ok(());
                }
            }
            ctx.rewind(checkpoint);
        }
        let checkpoint = ctx.checkpoint();
        match crate::expr::check(ctx, rhs.expr, &ty) {
            Ok(term) => {
                // `natural(y)` here is an operand: the operator decides whether
                // it reads `y` so anyway, by the other operand.
                if reading(ctx, rhs.expr).is_some() {
                    let at = ctx.expr_loc(rhs.expr);
                    ctx.spelled_at(at, true);
                }
                rhs.read = Some((term, ty));
                return Ok(());
            }
            Err(error @ (ElabError::Move(_) | ElabError::Bind(_) | ElabError::NotChecked(_))) => {
                return Err(error);
            }
            Err(_) => ctx.rewind(checkpoint),
        }
    }
    rhs.read = Some(crate::expr::infer(ctx, rhs.expr)?);
    Ok(())
}

/// Infers each operand that has a type of its own, the left one first.
fn read_typed<'r>(ctx: &mut Ctx<'_, 'r>, operands: &mut [Operand<'r>; 2]) -> Elab<'r, ()> {
    for operand in operands.iter_mut() {
        if operand.shape == Shape::Typed && operand.read.is_none() {
            operand.read = Some(crate::expr::infer(ctx, operand.expr)?);
        }
    }
    Ok(())
}

/// The number an operand read so far is of, by its type: a `Natural` or an
/// `Integer` alone, not a fixed integer.
fn strong_number<'r>(
    ctx: &mut Ctx<'_, 'r>,
    operands: &[Operand<'r>; 2],
) -> Elab<'r, Option<Number>> {
    for operand in operands {
        if let Some((_, ty)) = &operand.read
            && let Some(number) = number_of(ctx, ty)?
        {
            return Ok(Some(number));
        }
    }
    Ok(None)
}

/// The number two operands of a claim meet in, read as numbers
/// (`lang.md` 2.12): `Integer` when one is an `Integer`, a signed integer or one of
/// a sign not known, beside a number or another word; `Natural` when one is a
/// `Natural` and none of them is so; and, of two words, the number of their
/// readings only where their types differ, since two words of one type are
/// compared as their type is. `None` where no operand is a number or a word.
fn meet<'r>(ctx: &mut Ctx<'_, 'r>, operands: &[Operand<'r>; 2]) -> Elab<'r, Option<Number>> {
    let mut strong: Vec<Number> = Vec::with_capacity(2);
    let mut words: Vec<(Number, Value<'r>)> = Vec::with_capacity(2);
    for operand in operands {
        let Some((_, ty)) = &operand.read else {
            continue;
        };
        if let Some(number) = number_of(ctx, ty)? {
            strong.push(number);
        } else if let Some(number) = number_of_machine(ctx, ty)? {
            words.push((number, ctx.force(ty)?));
        }
    }
    let int =
        strong.contains(&Number::Int) || words.iter().any(|(number, _)| *number == Number::Int);
    if !strong.is_empty() {
        return Ok(Some(if int { Number::Int } else { Number::Nat }));
    }
    if let [(_, one), (_, other)] = words.as_slice() {
        let same = |ctx: &mut Ctx<'_, 'r>| -> Elab<'r, bool> {
            let keys = |ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>| -> Elab<'r, Option<(Option<Sign>, Option<lus_core::integer::Width>)>> {
                let Some((sign, width)) = lus_core::integer::keys_at(ctx.cx(), ty, 0)? else {
                    return Ok(None);
                };
                Ok(Some((
                    lus_core::integer::sign_at(ctx.cx(), &sign, 0)?,
                    lus_core::integer::width_at(ctx.cx(), &width, 0)?,
                )))
            };
            let (mine, theirs) = (keys(ctx, one)?, keys(ctx, other)?);
            Ok(match (mine, theirs) {
                (Some((Some(a), Some(b))), Some((Some(c), Some(d)))) => a == c && b == d,
                _ => true,
            })
        };
        if !same(ctx)? {
            return Ok(Some(if int { Number::Int } else { Number::Nat }));
        }
    }
    Ok(None)
}

/// `Natural` or `Integer`, as a value, for the operator `expr`.
fn number_type<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId, number: Number) -> Elab<'r, Value<'r>> {
    let known = match number {
        Number::Nat => Known::PreludeNat,
        Number::Int => Known::PreludeInt,
    };
    let Some(id) = ctx.cx().signature().builtins().type_con(known) else {
        return Err(missing(ctx.expr_loc(expr), known));
    };
    Ok(Value::TypeCon(id, lus_core::region::Thin::empty()))
}

/// Which number a type is, when it is `Natural` or `Integer`.
pub(crate) fn number_of<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, Option<Number>> {
    let builtins = *ctx.cx().signature().builtins();
    Ok(match ctx.force(ty)? {
        Value::TypeCon(id, _) if builtins.type_con(Known::PreludeNat) == Some(id) => {
            Some(Number::Nat)
        }
        Value::TypeCon(id, _) if builtins.type_con(Known::PreludeInt) == Some(id) => {
            Some(Number::Int)
        }
        _ => None,
    })
}

/// LUS1004 for a name of the library that an operator stands for and that
/// the run does not have.
fn missing<'r>(at: lus_diag::span::Loc, known: Known) -> ElabError<'r> {
    crate::operator::unknown_builtin(
        at,
        known.name(),
        known.module(),
        "an operator stands for it",
    )
}

/// A function or a claim of the library called on `given`, as a call of it
/// by its name is elaborated: the terms go to the binders a call writes, and
/// every other binder is left out, an unknown, a key found from the types,
/// or a proof the operator owes, which is a hole decided where it stands
/// (`lang.md` 2.3, 2.12 and 3.1). A declared type is called
/// through the global that names it, as its name is.
fn applied<'r>(
    ctx: &mut Ctx<'_, 'r>,
    known: Known,
    given: &[(TermId, Value<'r>)],
    origin: Origin,
) -> Elab<'r, TermId> {
    let builtins = *ctx.cx().signature().builtins();
    let global = match (builtins.global(known), builtins.type_con(known)) {
        (Some(global), _) => Some(global),
        (None, Some(id)) => ctx.global_of_type_con(id),
        (None, None) => None,
    };
    let Some(global) = global else {
        return Err(missing(ctx.loc(origin), known));
    };
    let fun_ty = crate::expr::mention_type(ctx, global, origin)?;
    let Value::Pi(closure, _) = ctx.force(&fun_ty)? else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    // The terms are the numbers or the claims a call writes: the binders
    // before the proof that the five functions that owe one take last, and
    // the last binders of every other, after an unknown type or a key.
    let binders = ctx
        .cx()
        .store()
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let owes = matches!(
        known,
        Known::PreludeExactSub
            | Known::PreludeExactDiv
            | Known::PreludeExactRem
            | Known::PreludeIntExactDiv
            | Known::PreludeIntExactRem
    );
    let taken = match owes {
        true => binders.get(..given.len()),
        false => binders.get(binders.len().saturating_sub(given.len())..),
    };
    let names: Vec<String> = taken
        .unwrap_or_default()
        .iter()
        .map(|binder| ctx.text_of(binder.name))
        .collect();
    if names.len() != given.len() {
        return Err(ElabError::Core(CoreError::Malformed));
    }
    let entries: Vec<(&str, Entry<'r>)> = names
        .iter()
        .zip(given)
        .map(|(name, (term, ty))| (name.as_str(), Entry::Term(*term, *ty)))
        .collect();
    Ok(crate::call::apply_named(ctx, global, &entries, origin, known.name())?.term)
}

/// `a + b` and the other operators of arithmetic, as the function of
/// `number`, or with `None` of the number an operand is, and that number.
/// `claim` says that the operator is an operand of a claim, or of an operator
/// that is one, where its operands are read as numbers whatever they are
/// (`lang.md` 2.12).
fn arithmetic<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    given: Option<Number>,
    claim: bool,
) -> Elab<'r, (TermId, Number)> {
    let mut operands = operands_of(ctx, expr)?;
    read_typed(ctx, &mut operands)?;
    arithmetic_of(ctx, expr, operands, given, claim)
}

/// The same, with the operands read so far.
fn arithmetic_of<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    mut operands: [Operand<'r>; 2],
    given: Option<Number>,
    claim: bool,
) -> Elab<'r, (TermId, Number)> {
    let Expr::Binary { op, .. } = ctx.expr(expr) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let origin = ctx.origin_of_expr(expr);
    let number = match given {
        Some(number) => number,
        None => number_of_operands(ctx, expr, &mut operands, claim)?,
    };
    let ty = number_type(ctx, expr, number)?;
    let mut terms: Vec<TermId> = Vec::with_capacity(2);
    for operand in &mut operands {
        terms.push(as_number(ctx, operand, &ty)?);
    }
    // Under a claim the operands of an operator of arithmetic meet as
    // numbers, so `natural(x)` there is read so anyway: `natural(x) + natural(y) == 3`
    // is `x + y == 3`.
    read_anyway(ctx, op, &operands, given.is_some() || claim)?;
    let [a, b] = terms.as_slice() else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let (a, b) = (*a, *b);
    // `-`, `/` and `%` owe what the machine's do, a proof their function
    // takes after the two numbers.
    let known = match (number, op) {
        (Number::Nat, BinOp::Add) => Known::PreludeAdd,
        (Number::Nat, BinOp::Mul) => Known::PreludeMul,
        (Number::Nat, BinOp::Sub) => Known::PreludeExactSub,
        (Number::Nat, BinOp::Div) => Known::PreludeExactDiv,
        (Number::Nat, BinOp::Rem) => Known::PreludeExactRem,
        (Number::Int, BinOp::Add) => Known::PreludeIntAdd,
        (Number::Int, BinOp::Sub) => Known::PreludeIntSub,
        (Number::Int, BinOp::Mul) => Known::PreludeIntMul,
        (Number::Int, BinOp::Div) => Known::PreludeIntExactDiv,
        (Number::Int, BinOp::Rem) => Known::PreludeIntExactRem,
        _ => return Err(ElabError::Core(CoreError::Malformed)),
    };
    let term = applied(ctx, known, &[(a, ty), (b, ty)], origin)?;
    Ok((term, number))
}

/// The number of an operator of arithmetic that nothing outside gives: that
/// of an operand of `Natural` or of `Integer`, else that of an integer type of an
/// operand, its sign deciding, else that of an operand that is itself an
/// operator of arithmetic, which is read here.
fn number_of_operands<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    operands: &mut [Operand<'r>; 2],
    claim: bool,
) -> Elab<'r, Number> {
    if let Some(number) = strong_number(ctx, operands)? {
        return Ok(number);
    }
    for operand in operands.iter() {
        if let Some((_, ty)) = &operand.read
            && let Some(number) = number_of_machine(ctx, ty)?
        {
            return Ok(number);
        }
    }
    for operand in operands.iter_mut() {
        if operand.shape == Shape::Arithmetic {
            let (term, number) = arithmetic(ctx, operand.expr, None, claim)?;
            operand.made = Some(term);
            return Ok(number);
        }
    }
    // Under a claim, operands that are all literals are numbers: `Natural`,
    // or `Integer` where one is negative (`lang.md` 2.11, 2.12).
    if claim
        && let Some(negative) = operands.iter().try_fold(false, |negative, operand| {
            literal_leaves(ctx, operand.expr, 0).map(|one| negative || one)
        })
    {
        return Ok(if negative { Number::Int } else { Number::Nat });
    }
    // Nothing has a type: the operand is read alone, which says so.
    let lhs = operands.first().map_or(expr, |operand| operand.expr);
    let read = crate::expr::infer(ctx, lhs)?;
    match number_of(ctx, &read.1)? {
        Some(number) => Ok(number),
        None => Err(ElabError::Core(CoreError::Malformed)),
    }
}

/// The number the values of an integer type are: `Natural` of an unsigned type
/// and `Integer` of a signed one, or of one whose sign is not known.
fn number_of_machine<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, Option<Number>> {
    let Some((sign, _)) = lus_core::integer::keys_at(ctx.cx(), ty, 0)? else {
        return Ok(None);
    };
    Ok(Some(
        match lus_core::integer::sign_at(ctx.cx(), &sign, 0)? {
            Some(Sign::Unsigned) => Number::Nat,
            _ => Number::Int,
        },
    ))
}

/// An operand as a value of `ty`, the type of the number of its operator:
/// one of a machine type is read by `natural` or `integer`, as any value where a
/// number is expected is (`lang.md` 2.12).
fn as_number<'r>(
    ctx: &mut Ctx<'_, 'r>,
    operand: &mut Operand<'r>,
    ty: &Value<'r>,
) -> Elab<'r, TermId> {
    if let Some(made) = operand.made {
        return Ok(made);
    }
    let made = match operand.read {
        // A `Natural` where an `Integer` is asked is read by `.NonNegative`
        // (`lang.md` 2.12).
        Some((term, found))
            if number_of(ctx, &found)? == Some(Number::Nat)
                && number_of(ctx, ty)? == Some(Number::Int) =>
        {
            let origin = ctx.origin_of_expr(operand.expr);
            let builtins = *ctx.cx().signature().builtins();
            let Some(ctor) = builtins.ctor(Known::PreludeIntCtorNonNeg) else {
                return Err(missing(
                    ctx.expr_loc(operand.expr),
                    Known::PreludeIntCtorNonNeg,
                ));
            };
            let head = ctx.add(lus_core::term::Term::Ctor(ctor), origin);
            let args = ctx.cx_mut().store_mut().add_terms(&[term]);
            ctx.add(lus_core::term::Term::App(head, args), origin)
        }
        Some((term, found)) => {
            let origin = ctx.origin_of_expr(operand.expr);
            crate::expr::check_against(ctx, term, &found, ty, origin)?
        }
        None => crate::expr::check(ctx, operand.expr, ty)?,
    };
    operand.made = Some(made);
    Ok(made)
}

/// The number a value of `found` is read as where `expected` is asked: a
/// value of an integer type where `Natural` is, by `natural`, which reads an
/// unsigned type alone, and where `Integer` is, by `integer` (`lang.md` 2.12).
///
/// # Cost
///
/// A force of each type and, on an integer type, a read of its sign:
/// constant after the forces.
///
/// # Called by
///
/// `crate::expr::check_against`, `crate::expr::check_result`.
pub(crate) fn read_as<'r>(
    ctx: &mut Ctx<'_, 'r>,
    found: &Value<'r>,
    expected: &Value<'r>,
) -> Elab<'r, Option<Number>> {
    let Some(number) = number_of(ctx, expected)? else {
        return Ok(None);
    };
    let found = ctx.force(found)?;
    let Some((sign, _)) = lus_core::integer::keys_at(ctx.cx(), &found, 0)? else {
        return Ok(None);
    };
    if number == Number::Nat
        && lus_core::integer::sign_at(ctx.cx(), &sign, 0)? != Some(Sign::Unsigned)
    {
        return Ok(None);
    }
    Ok(Some(number))
}

/// `natural(term)` or `integer(term)` of a value of `found`.
///
/// # Cost
///
/// One call of `natural` or `integer` by its name, as [`applied`] makes it.
///
/// # Called by
///
/// `crate::expr::check_against`.
pub(crate) fn reading_of<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (term, found): (TermId, &Value<'r>),
    number: Number,
    origin: Origin,
) -> Elab<'r, TermId> {
    let known = match number {
        Number::Nat => Known::MachineNat,
        Number::Int => Known::MachineInt,
    };
    applied(ctx, known, &[(term, *found)], origin)
}

/// A comparison where a type is expected: its claim (`lang.md` 2.12).
fn claim<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId) -> Elab<'r, (TermId, Value<'r>)> {
    let Expr::Binary { op, .. } = ctx.expr(expr) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let origin = ctx.origin_of_expr(expr);
    let mut operands = operands_of(ctx, expr)?;
    read_claim_operands(ctx, &mut operands)?;
    let arithmetic = operands
        .iter()
        .any(|operand| operand.shape == Shape::Arithmetic);
    // A part meets no other number: an operator of arithmetic beside it is
    // the sum or the product of parts (`lang.md` 2.11), and so is one whose
    // operands are parts, read alone: `1 < p + q`.
    let mut part = part_read(ctx, &operands)?;
    if !part && arithmetic && meet(ctx, &operands)?.is_none() {
        part = part_arithmetic_read(ctx, &mut operands)?;
    }
    let term = match meet(ctx, &operands)? {
        Some(number) => number_claim(ctx, expr, &mut operands, Some(number))?,
        None if arithmetic && !part => number_claim(ctx, expr, &mut operands, None)?,
        None if operands.iter().all(|operand| operand.read.is_none()) => {
            untyped_claim(ctx, expr, op, &mut operands, origin)?
        }
        None => {
            let Some((first, (_, ty))) = operands
                .iter()
                .enumerate()
                .find_map(|(at, operand)| operand.read.map(|read| (at, read)))
            else {
                return Err(ElabError::Core(CoreError::Malformed));
            };
            let mut terms: Vec<TermId> = Vec::with_capacity(2);
            for (at, operand) in operands.iter().enumerate() {
                let term = match operand.read {
                    Some((term, found)) if at != first => {
                        let origin = ctx.origin_of_expr(operand.expr);
                        crate::expr::check_against(ctx, term, &found, &ty, origin)?
                    }
                    Some((term, _)) => term,
                    None => crate::expr::check(ctx, operand.expr, &ty)?,
                };
                terms.push(term);
            }
            let [a, b] = terms.as_slice() else {
                return Err(ElabError::Core(CoreError::Malformed));
            };
            typed_claim(ctx, expr, op, (*a, *b), &ty, origin)?
        }
    };
    let ty = type_here(ctx, term)?;
    Ok((term, ty))
}

/// A claim of two operands that nothing gives a type. A constructor of a
/// number makes it that number's. Two literals, a digit or `m/n` of two, wait
/// with the rest of their definition: their type is an unknown, which the
/// end of the definition makes `Natural`, or `Integer` where one is negative,
/// unless something ties it first (`lang.md` 2.11). The claim at that unknown
/// is the order of the prelude, `Less` or `LessOrEqual`, whose instance the
/// table fills once the type is known (`lang.md` 4.7), or `Equal`.
fn untyped_claim<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    op: BinOp,
    operands: &mut [Operand<'r>; 2],
    origin: Origin,
) -> Elab<'r, TermId> {
    if let Some(number) = constructor_number(ctx, operands)? {
        return number_claim(ctx, expr, operands, Some(number));
    }
    let literals = operands
        .iter()
        .all(|operand| is_literal(ctx, operand.expr, 0));
    if !literals {
        // A hole or a lambda beside a literal: the number the literal is.
        let negative = operands
            .iter()
            .any(|operand| matches!(ctx.expr(operand.expr), Expr::Negative(_)));
        let number = if negative { Number::Int } else { Number::Nat };
        return number_claim(ctx, expr, operands, Some(number));
    }
    let (_, ty) = ctx.fresh_type_meta(origin)?;
    let mut terms: Vec<TermId> = Vec::with_capacity(2);
    for operand in operands.iter() {
        terms.push(crate::expr::check(ctx, operand.expr, &ty)?);
    }
    let [a, b] = terms.as_slice() else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let (a, b) = ((*a, ty), (*b, ty));
    match op {
        BinOp::Lt => applied(ctx, Known::PreludeLess, &[a, b], origin),
        BinOp::Le => applied(ctx, Known::PreludeLessOrEqual, &[a, b], origin),
        BinOp::Gt => applied(ctx, Known::PreludeLess, &[b, a], origin),
        BinOp::Ge => applied(ctx, Known::PreludeLessOrEqual, &[b, a], origin),
        BinOp::EqEq => applied(ctx, Known::PreludeEq, &[a, b], origin),
        BinOp::Ne => {
            let same = applied(ctx, Known::PreludeEq, &[a, b], origin)?;
            negated(ctx, same, origin)
        }
        _ => Err(ElabError::Core(CoreError::Malformed)),
    }
}

/// Whether every leaf of an operand is a literal, through operators of
/// arithmetic and blocks that only group, and whether one is negative.
/// `None` where a leaf is no literal.
fn literal_leaves<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId, rec: u32) -> Option<bool> {
    if rec >= lus_core::error::MAX_DEPTH {
        return None;
    }
    match ctx.expr(expr) {
        Expr::Number(_) => Some(false),
        Expr::Negative(_) => Some(true),
        // `m/n` is a part, which meets no other number (`lang.md` 2.11).
        Expr::Binary { .. } if crate::memory::is_fraction(ctx, expr) => None,
        Expr::Binary { op, lhs, rhs } if !op.compares() => {
            let left = literal_leaves(ctx, lhs, rec.saturating_add(1))?;
            let right = literal_leaves(ctx, rhs, rec.saturating_add(1))?;
            Some(left || right)
        }
        Expr::Block {
            stmts,
            tail: Some(tail),
        } if ctx.stmt_list(stmts).is_empty() => literal_leaves(ctx, tail, rec.saturating_add(1)),
        _ => None,
    }
}

/// Whether an operand is a literal of a number, through blocks that only
/// group: digits, `-` and digits, or `m/n` of two digits.
fn is_literal<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId, rec: u32) -> bool {
    if rec >= lus_core::error::MAX_DEPTH {
        return false;
    }
    match ctx.expr(expr) {
        Expr::Number(_) | Expr::Negative(_) => true,
        Expr::Binary { .. } => crate::memory::is_fraction(ctx, expr),
        Expr::Block {
            stmts,
            tail: Some(tail),
        } if ctx.stmt_list(stmts).is_empty() => is_literal(ctx, tail, rec.saturating_add(1)),
        _ => false,
    }
}

/// The type of a term the checker built here.
pub(crate) fn type_here<'r>(ctx: &mut Ctx<'_, 'r>, term: TermId) -> Elab<'r, Value<'r>> {
    let mut locals = ctx.scope_locals();
    let (cx, levels) = ctx.core_mut();
    Ok(lus_core::check::typing::type_of(
        cx,
        levels,
        &mut locals,
        term,
    )?)
}

/// A comparison of two numbers where a type is expected: `NaturalLess` and `NaturalLessOrEqual` of
/// `Natural`, `FixedIntegerLess` and `FixedIntegerLessOrEqual` of `Integer`, and `Equal` of either.
fn number_claim<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    operands: &mut [Operand<'r>; 2],
    given: Option<Number>,
) -> Elab<'r, TermId> {
    let Expr::Binary { op, .. } = ctx.expr(expr) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let origin = ctx.origin_of_expr(expr);
    let number = match given {
        Some(number) => number,
        None => number_of_operands(ctx, expr, operands, true)?,
    };
    let ty = number_type(ctx, expr, number)?;
    let mut terms: Vec<TermId> = Vec::with_capacity(2);
    for operand in operands.iter_mut() {
        terms.push(as_number(ctx, operand, &ty)?);
    }
    read_anyway(ctx, op, operands, false)?;
    let [a, b] = terms.as_slice() else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let (less, at_most) = match number {
        Number::Nat => (Known::PreludeLt, Known::PreludeLe),
        Number::Int => (Known::PreludeIntLt, Known::PreludeIntLe),
    };
    let (a, b) = ((*a, ty), (*b, ty));
    match op {
        BinOp::Lt => applied(ctx, less, &[a, b], origin),
        BinOp::Le => applied(ctx, at_most, &[a, b], origin),
        BinOp::Gt => applied(ctx, less, &[b, a], origin),
        BinOp::Ge => applied(ctx, at_most, &[b, a], origin),
        BinOp::EqEq => applied(ctx, Known::PreludeEq, &[a, b], origin),
        BinOp::Ne => {
            let same = applied(ctx, Known::PreludeEq, &[a, b], origin)?;
            negated(ctx, same, origin)
        }
        _ => Err(ElabError::Core(CoreError::Malformed)),
    }
}

/// `Not(claim)`.
fn negated<'r>(ctx: &mut Ctx<'_, 'r>, claim: TermId, origin: Origin) -> Elab<'r, TermId> {
    let ty = type_here(ctx, claim)?;
    applied(ctx, Known::PreludeNot, &[(claim, ty)], origin)
}

/// A comparison of two values of `ty` where a type is expected: the claim
/// its `Decision` decides in code on an integer type, a float type and an
/// address, the orders of `memory.lus` on a part, and `Equal` of any other
/// type.
fn typed_claim<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    op: BinOp,
    (a, b): (TermId, TermId),
    ty: &Value<'r>,
    origin: Origin,
) -> Elab<'r, TermId> {
    let forced = ctx.force(ty)?;
    // The type is given as it was read, as a call by name gives it.
    let (a, b) = ((a, *ty), (b, *ty));
    let integer = lus_core::integer::keys_at(ctx.cx(), &forced, 0)?.is_some();
    let float = precision_of(ctx, &forced)?.is_some();
    let address = pointee_of(ctx, &forced)?.is_some();
    let part = is_part(ctx, &forced);
    // The orders of the integers and of the floats, and their equalities:
    // the claims each comparison decides in code. A part is ordered by the
    // orders of `memory.lus` (`lang.md` 2.11).
    let (less, at_most, same) = match (integer, float, part) {
        (true, _, _) => (
            Known::MachineLess,
            Known::MachineLessEqual,
            Known::PreludeEq,
        ),
        (_, true, _) => (
            Known::FloatsBefore,
            Known::FloatsNotAfter,
            Known::FloatsSame,
        ),
        (_, _, true) => (Known::MemoryPartLt, Known::MemoryPartLe, Known::PreludeEq),
        _ => (Known::PreludeLt, Known::PreludeLe, Known::PreludeEq),
    };
    let ordered = integer || float || part;
    match op {
        BinOp::Lt if ordered => applied(ctx, less, &[a, b], origin),
        BinOp::Le if ordered => applied(ctx, at_most, &[a, b], origin),
        BinOp::Gt if ordered => applied(ctx, less, &[b, a], origin),
        BinOp::Ge if ordered => applied(ctx, at_most, &[b, a], origin),
        BinOp::EqEq | BinOp::Ne if address => {
            // `==` on two addresses compares their numbers (`lang.md` 2.12).
            let left = number_of_address(ctx, a, origin)?;
            let right = number_of_address(ctx, b, origin)?;
            let equal = applied(ctx, Known::PreludeEq, &[left, right], origin)?;
            match op {
                BinOp::EqEq => Ok(equal),
                _ => negated(ctx, equal, origin),
            }
        }
        BinOp::EqEq => applied(ctx, same, &[a, b], origin),
        BinOp::Ne => {
            let equal = applied(ctx, same, &[a, b], origin)?;
            negated(ctx, equal, origin)
        }
        _ => Err(no_order(ctx, expr, op, &forced)),
    }
}

/// `address(at)` of an address, with its type.
fn number_of_address<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: (TermId, Value<'r>),
    origin: Origin,
) -> Elab<'r, (TermId, Value<'r>)> {
    let term = applied(ctx, Known::MemoryAddress, &[at], origin)?;
    let ty = type_here(ctx, term)?;
    Ok((term, ty))
}

/// LUS2001: an order of two values of a type that has none.
fn no_order<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId, op: BinOp, ty: &Value<'r>) -> ElabError<'r> {
    let names = ctx.names();
    let found = ctx.show(ty, &names);
    let expected = "a number, an integer type, a float type or a part";
    let written = op.written();
    let at = ctx.expr_loc(expr);
    ElabError::of(
        Diagnostic::new(
            codes::TYPE_MISMATCH,
            at,
            format!("expected {expected}, found `{found}`"),
        )
        .with_data("expected", Data::str(expected))
        .with_data("found", Data::str(&found))
        .with_note(
            at,
            format!("`{written}` is an order, and `{found}` has none"),
        ),
    )
}

/// Whether a type is an integer type or a float type, whose operators are
/// the machine's.
///
/// # Called by
///
/// `crate::operator::binary`, [`unbound`].
pub(crate) fn of_the_machine<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, bool> {
    let forced = ctx.force(ty)?;
    Ok(lus_core::integer::keys_at(ctx.cx(), &forced, 0)?.is_some()
        || precision_of(ctx, &forced)?.is_some())
}

/// Whether a type is `Part` of `memory.lus`.
pub(crate) fn is_part<'r>(ctx: &Ctx<'_, 'r>, ty: &Value<'r>) -> bool {
    let part = ctx.cx().signature().builtins().type_con(Known::MemoryPart);
    matches!(ty, Value::TypeCon(id, _) if part == Some(*id))
}

/// The precision of a float type, when the type is one.
fn precision_of<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, Option<Value<'r>>> {
    if lus_core::float::float_at(ctx.cx(), ty, 0)? == lus_core::float::Float::Other {
        return Ok(None);
    }
    let Value::Rigid(_, spine) = ty else {
        return Ok(None);
    };
    let Some(lus_core::value::Elim::App(args)) = spine.first() else {
        return Ok(None);
    };
    Ok(args.first().copied())
}

/// The type an address points to, when the type is `Pointer(T)`.
fn pointee_of<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, Option<Value<'r>>> {
    let ref_type = ctx.cx().signature().builtins().global(Known::MemoryRef);
    let Value::Rigid(lus_core::value::Head::Global(id), spine) = ty else {
        return Ok(None);
    };
    if Some(*id) != ref_type {
        return Ok(None);
    }
    let Some(lus_core::value::Elim::App(args)) = spine.first() else {
        return Ok(None);
    };
    Ok(args.first().copied())
}

// ---- What an operand is ------------------------------------------------------

/// What an operand is, read off its text, through blocks that only group.
fn shape<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId, rec: u32) -> Shape {
    if rec >= lus_core::error::MAX_DEPTH {
        return Shape::Typed;
    }
    let next = rec.saturating_add(1);
    match ctx.expr(expr) {
        // `m/n` of two literals takes its type from its place: a part, or
        // the quotient of the integer type there (`lang.md` 2.11).
        Expr::Binary { .. } if crate::memory::is_fraction(ctx, expr) => Shape::Untyped,
        Expr::Binary { op, .. } if !op.compares() => Shape::Arithmetic,
        Expr::Number(_)
        | Expr::Negative(_)
        | Expr::Ctor(_)
        | Expr::List(_)
        | Expr::Repeat { .. }
        | Expr::Hole
        | Expr::Lambda { .. } => Shape::Untyped,
        Expr::Call { head, .. } if matches!(ctx.expr(head), Expr::Ctor(_)) => Shape::Untyped,
        Expr::Block {
            stmts,
            tail: Some(tail),
        } if ctx.stmt_list(stmts).is_empty() => shape(ctx, tail, next),
        Expr::Block {
            tail: Some(tail), ..
        } if shape(ctx, tail, next) == Shape::Untyped => Shape::Untyped,
        Expr::Match { branches, .. } => {
            let untyped = ctx.ast().is_some_and(|ast| {
                ast.branches(branches)
                    .iter()
                    .any(|branch| shape(ctx, branch.body, next) == Shape::Untyped)
            });
            match untyped {
                true => Shape::Untyped,
                false => Shape::Typed,
            }
        }
        _ => Shape::Typed,
    }
}

// ---- The one spelling ---------------------------------------------------------

/// How tightly an operator binds, the levels of `lang.md` 2.1.
fn level(op: BinOp) -> u8 {
    match op {
        BinOp::Mul | BinOp::Div | BinOp::Rem => 3,
        BinOp::Add | BinOp::Sub => 2,
        _ => 1,
    }
}

/// The text of an expression as the source wrote it.
fn text_of<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId) -> String {
    let loc = ctx.expr_loc(expr);
    ctx.session()
        .sources
        .text(loc.file)
        .get(loc.span.start as usize..loc.span.end as usize)
        .unwrap_or("")
        .to_string()
}

/// The text of an operand of `operation` on its `right` side or not, grouped in
/// `{ }` where the operator it is would bind otherwise.
fn operand_text<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId, op: BinOp, right: bool) -> String {
    let text = text_of(ctx, expr);
    match ctx.expr(expr) {
        Expr::Binary { op: inner, .. } if needs_group(op, inner, right) => format!("{{ {text} }}"),
        _ if is_function(ctx, expr, 0) => format!("{{ {text} }}"),
        _ => text,
    }
}

/// Whether an expression is a function or a function type, under a mark or
/// `constant`: written as an operand it would take the operator into its result
/// type, so it is grouped.
fn is_function<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId, rec: u32) -> bool {
    if rec >= lus_core::error::MAX_DEPTH {
        return false;
    }
    match ctx.expr(expr) {
        Expr::Function(_) => true,
        Expr::Marked { inner, .. } | Expr::Const(inner) => {
            is_function(ctx, inner, rec.saturating_add(1))
        }
        _ => false,
    }
}

/// Whether an operator `inner` that is an operand of `outer` is grouped.
fn needs_group(outer: BinOp, inner: BinOp, right: bool) -> bool {
    let (outer, inner_level) = (level(outer), level(inner));
    inner_level < outer || (inner_level == outer && (right || inner.compares()))
}

/// The text `a operation b` that a name applied to `a` and `b` is written as, in
/// `{ }` where what stands around it would bind otherwise, with an operand
/// that `read` names written `natural(x)` or `integer(x)`.
fn written_as<'r>(
    ctx: &Ctx<'_, 'r>,
    call: ExprId,
    op: BinOp,
    (a, b): (ExprId, ExprId),
    read: [Option<Number>; 2],
) -> String {
    let [read_a, read_b] = read;
    let operand = |expr: ExprId, read: Option<Number>, right: bool| match read {
        Some(Number::Nat) => format!("natural({})", text_of(ctx, expr)),
        Some(Number::Int) => format!("integer({})", text_of(ctx, expr)),
        None => operand_text(ctx, expr, op, right),
    };
    let text = format!(
        "{} {} {}",
        operand(a, read_a, false),
        op.written(),
        operand(b, read_b, true)
    );
    match ctx.ast().and_then(|ast| ast.stands_under(call)) {
        Some(Under::Operator(outer, right)) if needs_group(outer, op, right) => {
            format!("{{ {text} }}")
        }
        Some(Under::Fix) => format!("{{ {text} }}"),
        _ => text,
    }
}

/// Whether the source text of a call is the call: its callee written first,
/// and each argument inside it in order. A tree the checker builds, the
/// parts of an async function, holds nodes that stand at the text of the
/// whole function, and those are no call the program wrote.
pub(crate) fn written_here<'r>(ctx: &Ctx<'_, 'r>, call: ExprId, args: &[ExprId]) -> bool {
    let Expr::Call { head, .. } = ctx.expr(call) else {
        return false;
    };
    let whole = ctx.expr_loc(call).span;
    let callee = ctx.expr_loc(head).span;
    if callee.start != whole.start || !text_of(ctx, call).ends_with(')') {
        return false;
    }
    let mut from = callee.end;
    for arg in args {
        let span = ctx.expr_loc(*arg).span;
        if span.start < from || span.end > whole.end {
            return false;
        }
        from = span.end;
    }
    true
}

/// LUS2046 for `written`, which is `replacement`, the spelling of `operator`.
fn spelled<'r>(ctx: &mut Ctx<'_, 'r>, at: ExprId, operator: &str, replacement: &str) {
    let loc = ctx.expr_loc(at);
    let written = text_of(ctx, at);
    let diagnostic = Diagnostic::new(
        codes::WRITE_THE_OPERATOR,
        loc,
        format!("write `{replacement}`: `{operator}` is the spelling of `{written}`"),
    )
    .with_data("operator", Data::str(operator))
    .with_data("replacement", Data::str(replacement))
    .with_edit(loc, replacement);
    ctx.spell(diagnostic);
}

/// LUS2046 for `natural(x)` or `integer(x)` written where `x` is read so anyway:
/// by its place, where `Natural` or `Integer` is expected, or by the operator `by`
/// it is an operand of.
fn read_anyway_at<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: ExprId,
    number: Number,
    by: Option<BinOp>,
    replacement: &str,
) {
    let loc = ctx.expr_loc(at);
    let (ty, reading) = match number {
        Number::Nat => ("a `Natural`", "natural"),
        Number::Int => ("an `Integer`", "integer"),
    };
    let message = match by {
        Some(op) => format!(
            "write `{replacement}`: `{}` reads `{replacement}` by `{reading}`",
            op.written()
        ),
        None => format!(
            "write `{replacement}`: where {ty} is expected, `{replacement}` is read by `{reading}`"
        ),
    };
    let mut diagnostic = Diagnostic::new(codes::WRITE_THE_OPERATOR, loc, message)
        .with_data("reads", Data::str(reading))
        .with_data("replacement", Data::str(replacement))
        .with_edit(loc, replacement);
    if let Some(op) = by {
        diagnostic = diagnostic.with_data("operator", Data::str(op.written()));
    }
    ctx.spell(diagnostic);
}

/// The argument of `natural(x)` or `integer(x)` written as an operand, when it is
/// one: a call of `natural` or `integer` of `fixed_integers.lus` by one entry, whose
/// argument is no operator, whose reading would change.
fn reading<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId) -> Option<(ExprId, Number)> {
    let Expr::Call { head, args } = ctx.expr(expr) else {
        return None;
    };
    let global = crate::names::global_named(ctx, head)?;
    let builtins = ctx.cx().signature().builtins();
    let number = match () {
        () if builtins.global(Known::MachineNat) == Some(global) => Number::Nat,
        () if builtins.global(Known::MachineInt) == Some(global) => Number::Int,
        () => return None,
    };
    let written = ctx.args(args);
    let [arg] = written.as_slice() else {
        return None;
    };
    let arg = *arg;
    if matches!(arg.name, Some(name) if ctx.text(name.sym) != "x") {
        return None;
    }
    match ctx.expr(arg.value) {
        Expr::Binary { .. } => None,
        _ => Some((arg.value, number)),
    }
}

/// Whether an operand is a number of itself: of type `Natural` or `Integer` by what
/// it is and not by a reading, or, in a claim, an operator of arithmetic,
/// which computes on numbers there.
fn of_itself<'r>(ctx: &mut Ctx<'_, 'r>, operand: &Operand<'r>, claim: bool) -> Elab<'r, bool> {
    if operand.shape == Shape::Arithmetic {
        return Ok(claim);
    }
    if reading(ctx, operand.expr).is_some() {
        return Ok(false);
    }
    match &operand.read {
        Some((_, ty)) => Ok(number_of(ctx, ty)?.is_some()),
        None => Ok(false),
    }
}

/// LUS2046 for each operand written `natural(x)` or `integer(x)` that the operator
/// reads so anyway: where the number is given from outside, or the other
/// operand is a number of itself.
fn read_anyway<'r>(
    ctx: &mut Ctx<'_, 'r>,
    op: BinOp,
    operands: &[Operand<'r>; 2],
    given: bool,
) -> Elab<'r, ()> {
    let [lhs, rhs] = operands;
    for (operand, other) in [(lhs, rhs), (rhs, lhs)] {
        let Some((inner, number)) = reading(ctx, operand.expr) else {
            continue;
        };
        if !written_here(ctx, operand.expr, &[inner]) {
            continue;
        }
        if given || of_itself(ctx, other, op.compares())? {
            let text = text_of(ctx, inner);
            read_anyway_at(ctx, operand.expr, number, Some(op), &text);
        }
    }
    Ok(())
}

/// What the place of a call asks, read before the call fixes anything: a
/// type, where a comparison is a claim, or a number, where an operator is
/// that number's.
#[derive(Clone, Copy, Default)]
pub(crate) struct Asked {
    /// A type is expected.
    claim: bool,
    /// `Natural` or `Integer` is expected.
    numbers: bool,
}

impl Asked {
    /// What `expected` asks as it stands now.
    pub(crate) fn of<'r>(ctx: &mut Ctx<'_, 'r>, expected: Option<&Value<'r>>) -> Elab<'r, Self> {
        let Some(expected) = expected else {
            return Ok(Asked::default());
        };
        let forced = ctx.force(expected)?;
        Ok(Asked {
            claim: matches!(forced, Value::Sort(..)),
            numbers: number_of(ctx, &forced)?.is_some(),
        })
    }
}

/// The operator a function or a claim of the library is the spelling of,
/// as a call names it.
fn operator_of<'r>(ctx: &mut Ctx<'_, 'r>, fun: TermId) -> Option<(Known, BinOp)> {
    let builtins = *ctx.cx().signature().builtins();
    let table = [
        (Known::PreludeAdd, BinOp::Add),
        (Known::PreludeMul, BinOp::Mul),
        (Known::PreludeExactSub, BinOp::Sub),
        (Known::PreludeExactDiv, BinOp::Div),
        (Known::PreludeExactRem, BinOp::Rem),
        (Known::PreludeIntAdd, BinOp::Add),
        (Known::PreludeIntSub, BinOp::Sub),
        (Known::PreludeIntMul, BinOp::Mul),
        (Known::PreludeIntExactDiv, BinOp::Div),
        (Known::PreludeIntExactRem, BinOp::Rem),
        (Known::PreludeLt, BinOp::Lt),
        (Known::PreludeLe, BinOp::Le),
        (Known::PreludeIntLt, BinOp::Lt),
        (Known::PreludeIntLe, BinOp::Le),
        (Known::MachineLess, BinOp::Lt),
        (Known::MachineLessEqual, BinOp::Le),
        (Known::FloatsBefore, BinOp::Lt),
        (Known::FloatsNotAfter, BinOp::Le),
        (Known::MemoryPartLt, BinOp::Lt),
        (Known::MemoryPartLe, BinOp::Le),
        (Known::FloatsSame, BinOp::EqEq),
        (Known::PreludeEq, BinOp::EqEq),
        (Known::PreludeNot, BinOp::Ne),
    ];
    let term = ctx.cx().store().term(fun)?;
    // A declared type is named by a global whose value is its former, and a
    // claim declared by recursion by the global itself: the head says which.
    let former = match term {
        Term::Global(global) => former_of(ctx, global),
        Term::TypeCon(id) => Some(id),
        _ => None,
    };
    table.into_iter().find(|(known, _)| match (term, former) {
        (_, Some(id)) => builtins.type_con(*known) == Some(id),
        (Term::Global(global), None) => builtins.global(*known) == Some(global),
        _ => false,
    })
}

/// The former a global of a declared type stands for: its body is the
/// former applied to the parameters, under a lambda where it has some.
fn former_of<'r>(
    ctx: &Ctx<'_, 'r>,
    global: lus_core::ids::GlobalId,
) -> Option<lus_core::ids::TypeConId> {
    let store = ctx.cx().store();
    let mut body = ctx.cx().signature().global(global)?.body()?;
    if let Some(Term::Lam(_, inner)) = store.term(body) {
        body = inner;
    }
    if let Some(Term::App(head, _)) = store.term(body) {
        body = head;
    }
    match store.term(body) {
        Some(Term::TypeCon(id)) => Some(id),
        _ => None,
    }
}

/// LUS2046 for a call of a function or a claim that an operator is the
/// spelling of, where the operator would make the same term: `natural_sum(a, b)`
/// where a `Natural` is expected, `NaturalLess(a, b)` and `Equal(a, b)` where a type is.
/// The call is checked already, and stays as it is.
///
/// # Called by
///
/// `crate::call`, once a call of a declared name is built.
pub(crate) fn spelled_call<'r>(
    ctx: &mut Ctx<'_, 'r>,
    call: ExprId,
    fun: TermId,
    written: &[Arg],
    matched: &Matched<'r>,
    asked: Asked,
) -> Elab<'r, ()> {
    // `natural(x)` where a `Natural` is expected, and `integer(x)` where an `Integer` is:
    // the place reads `x` so anyway.
    if asked.numbers
        && let Some((arg, number)) = reading(ctx, call)
        && typed_alone(ctx, arg)
        && written_here(ctx, call, &[arg])
    {
        let text = text_of(ctx, arg);
        read_anyway_at(ctx, call, number, None, &text);
        return Ok(());
    }
    if spelled_instance(ctx, call, fun, written, matched)? {
        return Ok(());
    }
    let Some((known, op)) = operator_of(ctx, fun) else {
        return Ok(());
    };
    if written.iter().any(|arg| arg.name.is_some()) {
        return Ok(());
    }
    // A definition of the library does not name the operator that stands
    // for itself.
    if ctx
        .definition()
        .is_some_and(|definition| ctx.text(definition.sym) == known.name())
    {
        return Ok(());
    }
    let Asked { claim, numbers } = asked;
    let values: Vec<ExprId> = written.iter().map(|arg| arg.value).collect();
    if !written_here(ctx, call, &values) {
        return Ok(());
    }
    if op == BinOp::Ne {
        // `Not(Equal(a, b))` is `a != b`, and `Not(Same(a, b))` too.
        let [inner] = values.as_slice() else {
            return Ok(());
        };
        if claim && let Some((a, b)) = spelled_equation(ctx, *inner) {
            let at = ctx.expr_loc(*inner);
            ctx.spelled_at(at, true);
            let text = written_as(ctx, call, BinOp::Ne, (a, b), [None, None]);
            spelled(ctx, call, "!=", &text);
        }
        return Ok(());
    }
    let [a, b] = values.as_slice() else {
        return Ok(());
    };
    let (a, b) = (*a, *b);
    // The operator reads the type of an operand that has one of its own;
    // with none, it would not know which function or claim it is.
    let typed = typed_alone(ctx, a) || typed_alone(ctx, b);
    // A function or a claim of numbers is what the operator makes where an
    // operand is a number by its own type, or, in a claim, an operator of
    // arithmetic. A word its binder reads by `natural` makes the operator the
    // machine's: `NaturalLess(x, 1)` of `x: u64` is no `x < 1`.
    let own = number_of_itself(ctx, matched, a) || number_of_itself(ctx, matched, b);
    let arithmetic = shape(ctx, a, 0) == Shape::Arithmetic || shape(ctx, b, 0) == Shape::Arithmetic;
    let of_numbers = match known {
        Known::PreludeLt | Known::PreludeLe | Known::PreludeIntLt | Known::PreludeIntLe => true,
        Known::PreludeEq => match matched.values.first() {
            Some(ty) => number_of(ctx, ty)?.is_some(),
            None => false,
        },
        _ => false,
    };
    // A word read by its binder is written read: `NaturalLess(x, 10)` of `x: u64` is
    // `natural(x) < 10`, which makes the same claim.
    let read = [
        implicit_reading(ctx, matched, a),
        implicit_reading(ctx, matched, b),
    ];
    let some_read = read.iter().any(Option::is_some);
    let calculates = matches!(
        op,
        BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem
    );
    let written_read = match calculates {
        true => !numbers && !own,
        false => of_numbers && !own && !arithmetic,
    };
    let serves = match op {
        _ if calculates => numbers || own || some_read,
        _ if of_numbers => claim && (own || arithmetic || some_read),
        BinOp::EqEq if known == Known::PreludeEq => claim && typed && plain_equation(ctx, matched)?,
        _ => claim && typed,
    };
    if !serves {
        return Ok(());
    }
    // `natural(x)` given to the call stays an operand of the operator, which
    // judges it by its own rule: its place no longer reads it.
    for arg in [a, b] {
        if reading(ctx, arg).is_some() {
            let at = ctx.expr_loc(arg);
            ctx.spelled_at(at, true);
        }
    }
    let read = match written_read {
        true => read,
        false => [None, None],
    };
    let text = written_as(ctx, call, op, (a, b), read);
    spelled(ctx, call, op.written(), &text);
    Ok(())
}

/// The functions of the prelude that read an instance of their trait, one
/// for each operation: the operator each is where the table fills the
/// instance, if any, and the field of the trait that is the operation.
const GENERIC: [(Known, Option<BinOp>, &str); 9] = [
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

/// A binder of a call whose type is a trait the table fills at a number of
/// the language (`lang.md` 4.7).
struct TableBinder {
    /// Its name.
    name: String,
    /// Whether the call wrote it.
    written: bool,
    /// Whether the value it has is the table's instance, or converts to it.
    is_the_table: bool,
}

/// The binders of a call of a global whose type is a trait the table fills
/// at the type they are at here.
fn table_binders<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (fun, origin): (TermId, Origin),
    written: &[Arg],
    matched: &Matched<'r>,
) -> Elab<'r, Vec<TableBinder>> {
    let Some(Term::Global(global)) = ctx.cx().store().term(fun) else {
        return Ok(Vec::new());
    };
    let fun_ty = crate::expr::mention_type(ctx, global, origin)?;
    let Value::Pi(closure, _) = ctx.force(&fun_ty)? else {
        return Ok(Vec::new());
    };
    let binders = crate::call::Binders::of_function(&closure);
    let list = ctx
        .cx()
        .store()
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let mut found = Vec::new();
    for (at, binder) in list.iter().enumerate() {
        let Some(before) = matched.values.get(..at) else {
            break;
        };
        let env = binders.under(ctx, before)?;
        let ty = ctx.eval_in(&env, binder.ty)?;
        if !crate::table::is_trait(ctx, &ty)? {
            continue;
        }
        let Some(instance) = crate::table::instance(ctx, &ty)? else {
            continue;
        };
        let Some(value) = matched.values.get(at).copied() else {
            continue;
        };
        let name = ctx.text_of(binder.name);
        let by_name = written
            .iter()
            .any(|arg| arg.name.is_some_and(|given| ctx.text(given.sym) == name));
        let table = ctx.eval(instance)?;
        // Whether the value is the table's is a question of conversion,
        // which fixes nothing of the definition.
        let checkpoint = ctx.checkpoint();
        let is_the_table = ctx.unify(origin, &value, &table).is_ok();
        ctx.rewind(checkpoint);
        found.push(TableBinder {
            name,
            written: by_name,
            is_the_table,
        });
    }
    Ok(found)
}

/// LUS2046 for a call that writes what the table gives (`lang.md` 2.12,
/// 4.7). The functions of the prelude that read an instance are the
/// operation itself where the table fills it: `Less(a, b)` at `u64` is
/// `a < b`, and `sum(a, b)` at `Natural` is `a + b`. One given an instance by
/// name is the field of that instance: `Less(a, b, order = order)` is
/// `order.Less(a, b)`, and with the table's own instance it is the operator
/// again. Any other call that writes the table's own instance, or one that
/// converts to it, writes what the table gives: it is left out. An instance
/// in scope as a binder is no instance of the table, so a generic body that
/// passes its own on writes none, whatever its type becomes. Says whether a
/// spelling was noted.
fn spelled_instance<'r>(
    ctx: &mut Ctx<'_, 'r>,
    call: ExprId,
    fun: TermId,
    written: &[Arg],
    matched: &Matched<'r>,
) -> Elab<'r, bool> {
    let builtins = *ctx.cx().signature().builtins();
    let global = match ctx.cx().store().term(fun) {
        Some(Term::Global(global)) => Some(global),
        _ => None,
    };
    let generic = GENERIC
        .iter()
        .find(|(known, _, _)| global.is_some() && builtins.global(*known) == global)
        .copied();
    let values: Vec<ExprId> = written.iter().map(|arg| arg.value).collect();
    if !written_here(ctx, call, &values) {
        return Ok(false);
    }
    let origin = ctx.origin_of_expr(call);
    let found = table_binders(ctx, (fun, origin), written, matched)?;
    let instance_of = |ctx: &Ctx<'_, 'r>, name: &str| {
        written
            .iter()
            .find(|arg| arg.name.is_some_and(|given| ctx.text(given.sym) == name))
            .map(|arg| arg.value)
    };
    if let Some((_, Some(op), field)) = generic {
        let Some(binder) = found.first() else {
            return Ok(false);
        };
        // The two operands, by position or by the names `a` and `b`, and
        // nothing else but the instance.
        let mut positional = written.iter().filter(|arg| arg.name.is_none());
        let first = positional.next().map(|arg| arg.value);
        let second = positional.next().map(|arg| arg.value);
        let (named_a, named_b) = (instance_of(ctx, "a"), instance_of(ctx, "b"));
        let (Some(a), Some(b)) = (first.or(named_a), second.or(named_b)) else {
            return Ok(false);
        };
        let others = written.iter().any(|arg| {
            arg.name.is_some_and(|given| {
                let given = ctx.text(given.sym);
                given != "a" && given != "b" && given != binder.name
            })
        });
        if others {
            return Ok(false);
        }
        if !binder.written || binder.is_the_table {
            let text = written_as(ctx, call, op, (a, b), [None, None]);
            spelled(ctx, call, op.written(), &text);
            return Ok(true);
        }
        let Some(instance) = instance_of(ctx, &binder.name) else {
            return Ok(false);
        };
        let operation = format!("{}.{field}", operand_text(ctx, instance, BinOp::Mul, false));
        let replacement = format!("{operation}({}, {})", text_of(ctx, a), text_of(ctx, b));
        spelled(ctx, call, &operation, &replacement);
        return Ok(true);
    }
    let Some(binder) = found
        .iter()
        .find(|binder| binder.written && binder.is_the_table)
    else {
        return Ok(false);
    };
    let Some(instance) = instance_of(ctx, &binder.name) else {
        return Ok(false);
    };
    let loc = ctx.expr_loc(call);
    let given = text_of(ctx, instance);
    let name = binder.name.clone();
    let mut diagnostic = Diagnostic::new(
        codes::WRITE_THE_OPERATOR,
        loc,
        format!("leave out `{name} = {given}`: the table gives `{name}` here"),
    )
    .with_data("binder", Data::str(name.as_str()))
    .with_data("instance", Data::str(given));
    // The fix takes the entry out of the call, with its comma.
    if let Some(place) = written
        .iter()
        .position(|arg| arg.name.is_some_and(|given| ctx.text(given.sym) == name))
        && let Some(edit) = crate::edits::without_entry(ctx, written, place)
    {
        diagnostic.edits.push(edit);
    }
    ctx.spell(diagnostic);
    Ok(true)
}

/// LUS2046 for `decide(P)` where the operator decides `P` (`lang.md` 2.12):
/// `decide(a < b)` and `decide(Less(a, b))` are `a < b`, which decides its
/// proposition where no sort is expected. A spelling noted for the whole of
/// `P` is this one. `decide(Not(a < b))` stays: no operator writes it.
///
/// # Called by
///
/// `crate::decide::form`, once the proposition is checked.
pub(crate) fn spelled_decide<'r>(ctx: &mut Ctx<'_, 'r>, call: ExprId, arg: ExprId) {
    let mut own = arg;
    for _ in 0..lus_core::error::MAX_DEPTH {
        match ctx.expr(own) {
            Expr::Block {
                stmts,
                tail: Some(tail),
            } if ctx.stmt_list(stmts).is_empty() => own = tail,
            _ => break,
        }
    }
    let replacement = match ctx.expr(own) {
        Expr::Binary { op, .. } if op.compares() => {
            Some((op.written().to_string(), text_of(ctx, own)))
        }
        Expr::Call { .. } => {
            let at = ctx.expr_loc(own);
            ctx.take_spelling_at(at).and_then(|noted| {
                let text = |key: &str| {
                    noted.data.iter().find_map(|(name, data)| match data {
                        Data::Str(text) if *name == key => Some(text.clone()),
                        _ => None,
                    })
                };
                Some((text("operator")?, text("replacement")?))
            })
        }
        _ => None,
    };
    if let Some((operator, replacement)) = replacement {
        spelled(ctx, call, &operator, &replacement);
    }
}

/// Whether an expression names, unapplied, an operation of the prelude that
/// reads an instance of its trait: `Less`, `sum` and their kin.
///
/// # Called by
///
/// `crate::call::waits`.
pub(crate) fn is_operation<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId) -> bool {
    if !matches!(ctx.expr(expr), Expr::Name(_) | Expr::Path { .. }) {
        return false;
    }
    let Some(global) = crate::names::global_named(ctx, expr) else {
        return false;
    };
    let builtins = ctx.cx().signature().builtins();
    GENERIC
        .iter()
        .any(|(known, _, _)| builtins.global(*known) == Some(global))
}

/// The number's own definition that an operation of the prelude, named
/// unapplied where a function of that number is expected, stands for:
/// `Less` where a function of two `Natural` is expected is `NaturalLess`, as
/// `a < b` is (`lang.md` 2.12). So `Accessible(Less, m)` names the head 3.1,
/// unification and the check of a recursion know. At the integer types the
/// orders are their own claims; their arithmetic and that of floats gives
/// a value with its equation, so there the operation stays the field of the
/// table's instance. `None` for any other name or type.
///
/// # Cost
///
/// A force of the expected type and of its first binder's type.
///
/// # Called by
///
/// `crate::lambda::unapplied`.
pub(crate) fn own_definition<'r>(
    ctx: &mut Ctx<'_, 'r>,
    global: lus_core::ids::GlobalId,
    expected: &Value<'r>,
) -> Elab<'r, Option<lus_core::ids::GlobalId>> {
    let builtins = *ctx.cx().signature().builtins();
    let Some(operation) = [
        Known::PreludeLess,
        Known::PreludeLessOrEqual,
        Known::PreludeSum,
        Known::PreludeDifference,
        Known::PreludeProduct,
        Known::PreludeQuotientOf,
        Known::PreludeRemainderOf,
    ]
    .into_iter()
    .find(|known| builtins.global(*known) == Some(global)) else {
        return Ok(None);
    };
    let Value::Pi(closure, _) = ctx.force(expected)? else {
        return Ok(None);
    };
    let Some(binder) = ctx
        .cx()
        .store()
        .telescope(closure.telescope)
        .and_then(|list| list.first().copied())
    else {
        return Ok(None);
    };
    let ty = ctx.eval_in(&closure.env, binder.ty)?;
    let ty = ctx.force(&ty)?;
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Of {
        Nat,
        Int,
        Part,
        Machine,
    }
    let of = match number_of(ctx, &ty)? {
        Some(Number::Nat) => Of::Nat,
        Some(Number::Int) => Of::Int,
        None if is_part(ctx, &ty) => Of::Part,
        None if lus_core::integer::keys_at(ctx.cx(), &ty, 0)?.is_some() => Of::Machine,
        None => return Ok(None),
    };
    let own = match (operation, of) {
        (Known::PreludeLess, Of::Nat) => Known::PreludeLt,
        (Known::PreludeLess, Of::Int) => Known::PreludeIntLt,
        (Known::PreludeLess, Of::Part) => Known::MemoryPartLt,
        (Known::PreludeLess, Of::Machine) => Known::MachineLess,
        (Known::PreludeLessOrEqual, Of::Nat) => Known::PreludeLe,
        (Known::PreludeLessOrEqual, Of::Int) => Known::PreludeIntLe,
        (Known::PreludeLessOrEqual, Of::Part) => Known::MemoryPartLe,
        (Known::PreludeLessOrEqual, Of::Machine) => Known::MachineLessEqual,
        (Known::PreludeSum, Of::Nat) => Known::PreludeAdd,
        (Known::PreludeSum, Of::Int) => Known::PreludeIntAdd,
        (Known::PreludeSum, Of::Part) => Known::MemoryPartSum,
        (Known::PreludeDifference, Of::Nat) => Known::PreludeExactSub,
        (Known::PreludeDifference, Of::Int) => Known::PreludeIntSub,
        (Known::PreludeProduct, Of::Nat) => Known::PreludeMul,
        (Known::PreludeProduct, Of::Int) => Known::PreludeIntMul,
        (Known::PreludeProduct, Of::Part) => Known::MemoryPartOf,
        (Known::PreludeQuotientOf, Of::Nat) => Known::PreludeExactDiv,
        (Known::PreludeQuotientOf, Of::Int) => Known::PreludeIntExactDiv,
        (Known::PreludeRemainderOf, Of::Nat) => Known::PreludeExactRem,
        (Known::PreludeRemainderOf, Of::Int) => Known::PreludeIntExactRem,
        _ => return Ok(None),
    };
    Ok(builtins.global(own))
}

/// The text of an expression as the source wrote it.
///
/// # Called by
///
/// `crate::lambda::unapplied`.
pub(crate) fn source_text<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId) -> String {
    text_of(ctx, expr)
}

/// LUS2046 for a lambda that applies an operator to its two binders in
/// order, where the name of the operation has its type and the table fills
/// its instance (`lang.md` 2.12): `function (a, b) { a < b }` is `Less`, and
/// `function (a, b) { a + b }` at `Natural` is `sum`. `function (a, b) { b < a
/// }` and `function (a, b) { a < b + 1 }` name nothing.
///
/// # Called by
///
/// `crate::lambda::check_lambda`, once the lambda is checked.
pub(crate) fn spelled_lambda<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    params: lus_syntax::ast::Range<lus_syntax::ast::FieldPat>,
    body: ExprId,
    expected: &Value<'r>,
) -> Elab<'r, ()> {
    let Some(ast) = ctx.ast() else {
        return Ok(());
    };
    let written = ast.field_pats(params).to_vec();
    let [first, second] = written.as_slice() else {
        return Ok(());
    };
    if first.name.is_some() || second.name.is_some() {
        return Ok(());
    }
    let (lus_syntax::ast::Pat::Name(one), lus_syntax::ast::Pat::Name(other)) =
        (ctx.pat(first.pat), ctx.pat(second.pat))
    else {
        return Ok(());
    };
    let mut own = body;
    for _ in 0..lus_core::error::MAX_DEPTH {
        match ctx.expr(own) {
            Expr::Block {
                stmts,
                tail: Some(tail),
            } if ctx.stmt_list(stmts).is_empty() => own = tail,
            _ => break,
        }
    }
    let Expr::Binary { op, lhs, rhs } = ctx.expr(own) else {
        return Ok(());
    };
    let names = |expr: ExprId, wanted: lus_syntax::ast::Ident| matches!(ctx.expr(expr), Expr::Name(name) if name.sym == wanted.sym);
    if !names(lhs, one) || !names(rhs, other) {
        return Ok(());
    }
    let (known, trait_known) = match op {
        BinOp::Lt => (Known::PreludeLess, Known::PreludeOrder),
        BinOp::Le => (Known::PreludeLessOrEqual, Known::PreludeOrder),
        BinOp::Add => (Known::PreludeSum, Known::PreludeAddition),
        BinOp::Sub => (Known::PreludeDifference, Known::PreludeSubtraction),
        BinOp::Mul => (Known::PreludeProduct, Known::PreludeMultiplication),
        BinOp::Div => (Known::PreludeQuotientOf, Known::PreludeDivision),
        BinOp::Rem => (Known::PreludeRemainderOf, Known::PreludeRemainder),
        _ => return Ok(()),
    };
    let builtins = *ctx.cx().signature().builtins();
    let (Some(global), Some(trait_id)) = (builtins.global(known), builtins.type_con(trait_known))
    else {
        return Ok(());
    };
    // The type of the binders, where the table fills the instance.
    let Value::Pi(closure, _) = ctx.force(expected)? else {
        return Ok(());
    };
    let Some(binder) = ctx
        .cx()
        .store()
        .telescope(closure.telescope)
        .and_then(|list| list.first().copied())
    else {
        return Ok(());
    };
    let ty = ctx.eval_in(&closure.env, binder.ty)?;
    let instance_ty = Value::TypeCon(trait_id, ctx.cx().region().run(vec![ty]));
    if crate::table::instance(ctx, &instance_ty)?.is_none() {
        return Ok(());
    }
    // The name has the type of the lambda where its call through the
    // expected type checks, what it owes included.
    let origin = ctx.origin_of_expr(expr);
    let checkpoint = ctx.checkpoint();
    let fits = matches!(
        crate::lambda::unapplied_global(ctx, (global, known.name()), expected, origin),
        Ok(Some(_))
    );
    ctx.rewind(checkpoint);
    if fits {
        spelled(ctx, expr, known.name(), known.name());
    }
    Ok(())
}
/// The sign and the width of a fixed integer, each `None` where it is not known.
type Keys = (Option<Sign>, Option<lus_core::integer::Width>);

/// The number two or more arguments meet in where they go to binders of one
/// type that is still an unknown, by the rule of mixed operands (`lang.md`
/// 2.12): a `Natural` beside a word, or two words of two types, meet in
/// `Natural`, or in `Integer` where one is an `Integer`, a signed word or a word
/// whose sign is not known. So `Equal(len, length(items))` with `len: u64`
/// is over `Natural`, as `Equal(length(items), len)` is, whichever comes first.
/// `None` where they need no meeting, all of one type, and where a `Natural`
/// would meet an `Integer`, whose `.NonNegative` a binder does not write.
/// Each argument with a type of its own is read once and the reading
/// undone: the call reads it again against the type found.
///
/// # Cost
///
/// One inference of each argument with a type of its own, undone.
///
/// # Called by
///
/// `crate::call::match_with`.
pub(crate) fn meeting_number<'r>(
    ctx: &mut Ctx<'_, 'r>,
    exprs: &[ExprId],
) -> Elab<'r, Option<Value<'r>>> {
    let mut strong: Vec<Number> = Vec::new();
    let mut words: Vec<(Number, Option<Keys>)> = Vec::new();
    for expr in exprs {
        if !typed_alone(ctx, *expr) {
            continue;
        }
        let checkpoint = ctx.checkpoint();
        let read = crate::expr::infer(ctx, *expr);
        let found = match read {
            Ok((_, ty)) => Some(ctx.force(&ty)?),
            Err(_) => None,
        };
        let kind = match found {
            Some(ty) => match number_of(ctx, &ty)? {
                Some(number) => Some(Ok(number)),
                None => match lus_core::integer::keys_at(ctx.cx(), &ty, 0)? {
                    Some((sign, width)) => {
                        let sign = lus_core::integer::sign_at(ctx.cx(), &sign, 0)?;
                        let width = lus_core::integer::width_at(ctx.cx(), &width, 0)?;
                        let number = match sign {
                            Some(Sign::Unsigned) => Number::Nat,
                            _ => Number::Int,
                        };
                        let keys = match (sign, width) {
                            (Some(sign), Some(width)) => Some((Some(sign), Some(width))),
                            _ => None,
                        };
                        Some(Err((number, keys)))
                    }
                    None => None,
                },
            },
            None => None,
        };
        ctx.rewind(checkpoint);
        match kind {
            Some(Ok(number)) => strong.push(number),
            Some(Err(word)) => words.push(word),
            None => {}
        }
    }
    let apart = match words.as_slice() {
        [] | [_] => false,
        [first, rest @ ..] => rest
            .iter()
            .any(|(_, keys)| keys.is_none() || first.1.is_none() || *keys != first.1),
    };
    if words.is_empty() || (strong.is_empty() && !apart) {
        return Ok(None);
    }
    let int =
        strong.contains(&Number::Int) || words.iter().any(|(number, _)| *number == Number::Int);
    if int && strong.contains(&Number::Nat) {
        return Ok(None);
    }
    let known = match int {
        true => Known::PreludeInt,
        false => Known::PreludeNat,
    };
    let Some(id) = ctx.cx().signature().builtins().type_con(known) else {
        return Ok(None);
    };
    Ok(Some(Value::TypeCon(id, lus_core::region::Thin::empty())))
}

/// Whether an argument of a function or a claim of numbers is a number by
/// its own type: a `Natural` or an `Integer`, or `natural(x)` and `integer(x)` written, and
/// not a word that its binder reads by `natural` or `integer`.
fn number_of_itself<'r>(ctx: &Ctx<'_, 'r>, matched: &Matched<'r>, arg: ExprId) -> bool {
    typed_alone(ctx, arg)
        && (reading(ctx, arg).is_some() || implicit_reading(ctx, matched, arg).is_none())
}

/// The number a word given to a binder of a number is read as there, by
/// `natural` or `integer` that the call does not write.
fn implicit_reading<'r>(ctx: &Ctx<'_, 'r>, matched: &Matched<'r>, arg: ExprId) -> Option<Number> {
    if !typed_alone(ctx, arg) || reading(ctx, arg).is_some() {
        return None;
    }
    let at = matched.given.iter().position(|given| *given == Some(arg))?;
    let term = *matched.terms.get(at)?;
    let Some(Term::App(head, _)) = ctx.cx().store().term(term) else {
        return None;
    };
    let Some(Term::Global(global)) = ctx.cx().store().term(head) else {
        return None;
    };
    let builtins = ctx.cx().signature().builtins();
    match () {
        () if builtins.global(Known::MachineNat) == Some(global) => Some(Number::Nat),
        () if builtins.global(Known::MachineInt) == Some(global) => Some(Number::Int),
        () => None,
    }
}

/// Whether an operand has a type an operator reads before anything else
/// fixes it: an operator of arithmetic, or a form with a type of its own
/// that is no name of a local whose type is still to be found, such as the
/// parameter of a lambda with none written.
fn typed_alone<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId) -> bool {
    match shape(ctx, expr, 0) {
        Shape::Arithmetic => true,
        Shape::Untyped => false,
        Shape::Typed => match ctx.expr(expr) {
            Expr::Name(name) => match ctx.lookup_local(name.sym).and_then(|at| ctx.local(at)) {
                Some(local) => !matches!(local.ty, Value::Flex(..)),
                None => true,
            },
            _ => true,
        },
    }
}

/// Whether `Equal(a, b)` is what `a == b` makes: `==` of two floats and of two
/// addresses makes another claim (`lang.md` 2.12).
fn plain_equation<'r>(ctx: &mut Ctx<'_, 'r>, matched: &Matched<'r>) -> Elab<'r, bool> {
    let Some(ty) = matched.values.first() else {
        return Ok(false);
    };
    let forced = ctx.force(ty)?;
    Ok(precision_of(ctx, &forced)?.is_none() && pointee_of(ctx, &forced)?.is_none())
}

/// The two sides of `Equal(a, b)`, `Same(a, b)` or `a == b` written as the
/// argument of `Not`, when it is one whose equation `==` makes.
fn spelled_equation<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId) -> Option<(ExprId, ExprId)> {
    match ctx.expr(expr) {
        Expr::Binary {
            op: BinOp::EqEq,
            lhs,
            rhs,
        } => Some((lhs, rhs)),
        Expr::Call { head, args } => {
            let global = crate::names::global_named(ctx, head);
            let builtins = *ctx.cx().signature().builtins();
            let same = global.is_some() && builtins.global(Known::FloatsSame) == global;
            let eq = global.is_some_and(|global| {
                let former = former_of(ctx, global);
                former.is_some() && former == builtins.type_con(Known::PreludeEq)
            });
            if !same && !eq {
                return None;
            }
            let written = ctx.args(args);
            if written.iter().any(|arg| arg.name.is_some()) {
                return None;
            }
            let [a, b] = written.as_slice() else {
                return None;
            };
            // `Equal` of two floats or two addresses is no `==`: its own
            // spelling was not noted where it stands.
            let at = ctx.expr_loc(expr);
            if eq && !ctx.spelled_at(at, false) {
                return None;
            }
            Some((a.value, b.value))
        }
        _ => None,
    }
}
