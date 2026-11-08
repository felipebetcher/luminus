//! Operators and string literals (`lang.md` 2.11 and 2.12).
//!
//! An operator of the machine is sugar for a call of an extern of
//! `fixed_integers`, and that call leaves an equation behind, so it cannot stand
//! inside an expression: `hoist.rs` binds it in front of the statement it is
//! written in and writes down which local holds its value. What is left here
//! is the use of that local; an operator with nothing bound in front of it
//! is `numbers.rs`'s.
//!
//! Each entry point takes the expected type when the place has one, because
//! `check` and `infer` both call it. An operator has the type its extern
//! gives and a string literal has `Text`, and `expr.rs` unifies afterwards.
//! The expected type says what an operator that no binding stands in front
//! of is (`numbers.rs`), and gives `m/n` of two literals its sign and its
//! width.

use lus_core::error::CoreError;
use lus_core::ids::{Lvl, TermId};
use lus_core::library::Known;
use lus_core::term::Term;
use lus_core::value::Value;
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::{Loc, Span};
use lus_syntax::ast::{Expr, ExprId};

use crate::ctx::{Ctx, InFront, Position};
use crate::error::{Elab, ElabError};

/// Why an operator cannot be used: there is no statement to hoist it in front
/// of (`lang.md` 2.12).
const NO_STATEMENT: &str =
    "in an erased position, with no statement of its own to put it in front of";

/// `a + b` and the other operators of `lang.md` 2.12. Its value is the
/// local that `hoist::point` bound in front of the statement.
pub fn binary<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    expected: Option<&Value<'r>>,
) -> Elab<'r, (TermId, Value<'r>)> {
    // An operator in an erased position is bound in front of a statement of
    // that position, a statement of a block there, which is erased too. One
    // bound in front of a statement that runs would run, and a type or an
    // erased argument holds no statement of its own.
    let erased = ctx.position() == Position::Erased;
    // A binding in front of a statement that runs, of an operator in an
    // erased position, would run for a value nothing uses: the point is read
    // again with the operator where it stands (`lang.md` 2.12).
    let level = match ctx.in_front(expr) {
        Some(InFront::Operator(level, bound_erased)) if bound_erased || !erased => Some(level),
        Some(InFront::Operator(..)) => return Err(read_again(ctx, expr)),
        _ => None,
    };
    // Where a number or a type is expected, an operator is no operator of
    // the machine, whatever a hoist point bound (`lang.md` 2.12).
    let machine = match expected {
        Some(expected) => !crate::numbers::expects_no_machine(ctx, expected)?,
        None => true,
    };
    // A binding of the function of a number serves where a number is
    // expected; one of the machine's is elaborated again where it stands.
    let of_numbers = match level
        .and_then(|level| ctx.local_at(level))
        .map(|local| local.ty)
    {
        Some(ty) => crate::numbers::number_of(ctx, &ty)?.is_some(),
        None => false,
    };
    // A binding of the function of a number where a word is expected: the
    // operator there is the machine's, and an operand of a number is no
    // integer type.
    if of_numbers
        && let Some(expected) = expected
        && crate::numbers::of_the_machine(ctx, expected)?
    {
        return Err(crate::hoist::number_where_a_word_is_expected(ctx, expr));
    }
    let machine = machine || of_numbers;
    if level.is_some() && !machine {
        return Err(read_again(ctx, expr));
    }
    let Some(level) = level else {
        // `m/n` of two literals is bound by no hoist point: it may be a
        // literal of `Part` (`lang.md` 2.11), and where nothing runs its
        // type may still be to come.
        if crate::memory::is_fraction(ctx, expr) {
            return fraction(ctx, expr, expected);
        }
        // A claim, a function of a number, or the machine's operator erased
        // where it stands.
        return crate::numbers::unbound(ctx, expr, expected);
    };
    bound_use(ctx, expr, level)
}

/// The use of the local a hoist point bound in front of the statement for
/// an operator, or for a call of `minimum` or `maximum` of an integer type,
/// with its type (`lang.md` 2.12).
///
/// # Called by
///
/// [`binary`], `crate::extremes::call`.
pub(crate) fn bound_use<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    level: Lvl,
) -> Elab<'r, (TermId, Value<'r>)> {
    let at = ctx
        .locals()
        .iter()
        .position(|local| local.kind.binds() && local.level == level);
    let Some(at) = at else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let Some(ty) = ctx.local(at).map(|local| local.ty) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let origin = ctx.origin_of_expr(expr);
    let (term, _) = ctx.local_use(at, origin)?;
    Ok((term, ty))
}

/// `m/n` of two digits that no hoist point bound. Where nothing runs and
/// nothing gives its type yet, it waits to the end of its definition: a
/// `Part` where anything ties it to one, and otherwise the quotient of
/// `Natural` (`lang.md` 2.11). Where a `Natural` or an `Integer` is expected it
/// is the quotient of that number, and anywhere else the integer of the type
/// the place asks for.
fn fraction<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    expected: Option<&Value<'r>>,
) -> Elab<'r, (TermId, Value<'r>)> {
    let open = match expected {
        Some(expected) => matches!(ctx.force(expected)?, Value::Flex(..)),
        None => true,
    };
    if open && ctx.stands_erased() {
        let ty = match expected {
            Some(expected) => *expected,
            None => {
                let origin = ctx.origin_of_expr(expr);
                ctx.fresh_type_meta(origin)?.1
            }
        };
        let term = crate::literal::deferred_quotient(ctx, expr, &ty)?;
        return Ok((term, ty));
    }
    if let Some(asked) = expected
        && crate::numbers::number_of(ctx, asked)?.is_some()
    {
        return crate::numbers::unbound(ctx, expr, expected);
    }
    crate::hoist::literal_quotient(ctx, expr, expected)
}

/// A string literal, whose type is the `Text` of the module `effects`.
pub fn string<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    expected: Option<&Value<'r>>,
) -> Elab<'r, (TermId, Value<'r>)> {
    let _ = expected;
    let Expr::Str(span) = ctx.expr(expr) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let Some(global) = ctx.cx().signature().builtins().global(Known::EffectsText) else {
        return Err(unknown_builtin(
            ctx.expr_loc(expr),
            "Text",
            "effects",
            "a string literal has the type `Text` of the module `effects`",
        ));
    };
    let bytes = bytes_of(ctx, span);
    let id = ctx.cx_mut().store_mut().add_str(&bytes);
    let origin = ctx.origin_of_expr(expr);
    let term = ctx.add(Term::Str(id), origin);
    // The type is read from the name, so a `Text` with a body is the value its
    // body gives and not a stuck global.
    let named = ctx.add_mention(lus_core::make::Head::Global(global), origin);
    let ty = ctx.eval(named)?;
    // A string literal is a `Pointer(Text)`, the address of its bytes, and in an
    // erased position it is those bytes, a `Text` (`lang.md` 2.11).
    if !crate::memory::addresses_are_values(ctx) {
        return Err(unknown_builtin(
            ctx.expr_loc(expr),
            "Pointer",
            "memory",
            "a string literal has the type `Pointer(Text)`, and `Pointer` is of the module `memory`",
        ));
    }
    if ctx.position() == Position::Erased {
        let form = ctx
            .cx_mut()
            .store_mut()
            .add_form(lus_core::term::Form::Bytes(id));
        return Ok((ctx.add(Term::Form(form), origin), ty));
    }
    let address = lus_core::check::tokens::ref_of(ctx.cx(), ty, 0)?;
    Ok((term, address))
}

/// The bytes of a string literal, as the store holds them.
pub(crate) fn literal<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId) -> Option<lus_core::ids::StrId> {
    let Expr::Str(span) = ctx.expr(expr) else {
        return None;
    };
    let bytes = bytes_of(ctx, span);
    Some(ctx.cx_mut().store_mut().add_str(&bytes))
}

/// LUS2016: an operator in a place that no binding stands in front of.
pub(crate) fn no_statement<'r>(at: Loc) -> ElabError<'r> {
    cannot_be_used(at, NO_STATEMENT.to_string(), NO_STATEMENT)
}

/// What makes the point that bound an operator in front read it again
/// where it stands. Where no point does, it is LUS2016.
///
/// # Called by
///
/// [`binary`], `crate::hoist::one_operator`.
pub(crate) fn read_again<'r>(ctx: &Ctx<'_, 'r>, expr: ExprId) -> ElabError<'r> {
    let at = ctx.expr_loc(expr);
    ElabError::Bind(Box::new(crate::error::Unbound {
        call: expr,
        otherwise: no_statement_diagnostic(at),
        failed: None,
        owned: false,
        operator: true,
    }))
}

/// The same, as a diagnostic.
fn no_statement_diagnostic(at: Loc) -> Diagnostic {
    Diagnostic::new(
        codes::OPERATOR_CANNOT_BE_USED_HERE,
        at,
        NO_STATEMENT.to_string(),
    )
    .with_data("reason", Data::str(NO_STATEMENT))
}

/// LUS2016 with its reason, which is what a reader repairs the program by.
fn cannot_be_used<'r>(at: Loc, message: String, reason: &str) -> ElabError<'r> {
    ElabError::of(
        Diagnostic::new(codes::OPERATOR_CANNOT_BE_USED_HERE, at, message)
            .with_data("reason", Data::str(reason)),
    )
}

/// LUS1004: a name of the library that a form stands for is not in the run,
/// so the form cannot be elaborated (`lang.md` section 8): the extern of an
/// operator, `Pointer` for `.pointer` and a write through an index, `List` for a list
/// literal, `cast` for a token found by a proof of its argument.
pub(crate) fn unknown_builtin<'r>(at: Loc, name: &str, module: &str, note: &str) -> ElabError<'r> {
    ElabError::of(
        Diagnostic::new(
            codes::UNKNOWN_NAME,
            at,
            format!("`{name}` is not a name in scope"),
        )
        .with_data("name", Data::str(name))
        .with_data("where", Data::str(module))
        .with_note(at, note),
    )
}

/// The bytes a string literal stands for: what is between the quotes, with the
/// escapes of `lang.md` 2.1 resolved.
fn bytes_of<'r>(ctx: &Ctx<'_, 'r>, span: Span) -> Vec<u8> {
    let Some(module) = ctx.session().module(ctx.module()) else {
        return Vec::new();
    };
    let text = ctx.session().sources.text(module.file);
    let literal = text.get(span.range()).unwrap_or("");
    let inner = literal.strip_prefix('"').unwrap_or(literal);
    let inner = inner.strip_suffix('"').unwrap_or(inner);
    resolved(inner)
}

/// The six escapes of `lang.md` 2.1. Anything else was reported by the lexer
/// as LUS0004, and a file with that error is not checked, so the characters
/// are kept as they were written.
fn resolved(text: &str) -> Vec<u8> {
    let bytes = text.as_bytes();
    let mut out: Vec<u8> = Vec::with_capacity(bytes.len());
    let mut at = 0usize;
    while let Some(&byte) = bytes.get(at) {
        at = at.saturating_add(1);
        if byte != b'\\' {
            out.push(byte);
            continue;
        }
        let Some(&next) = bytes.get(at) else {
            out.push(byte);
            break;
        };
        at = at.saturating_add(1);
        match next {
            b'n' => out.push(b'\n'),
            b't' => out.push(b'\t'),
            b'\\' => out.push(b'\\'),
            b'"' => out.push(b'"'),
            b'0' => out.push(0),
            b'x' => match (digit(bytes.get(at)), digit(bytes.get(at.saturating_add(1)))) {
                (Some(high), Some(low)) => {
                    out.push((high << 4) | low);
                    at = at.saturating_add(2);
                }
                _ => {
                    out.push(byte);
                    out.push(next);
                }
            },
            other => {
                out.push(byte);
                out.push(other);
            }
        }
    }
    out
}

/// One hexadecimal digit of a `\xHH` escape.
fn digit(byte: Option<&u8>) -> Option<u8> {
    let found = char::from(*byte?);
    let value = found.to_digit(16)?;
    u8::try_from(value).ok()
}
