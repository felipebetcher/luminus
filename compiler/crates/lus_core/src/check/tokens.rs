//! The forms of memory the checker has built in (`lang.md` 0 and 2.10): the
//! cell of a local, the address of a field, and the cut of the access to a
//! record by field with its mend. Everything else of memory is a declaration
//! of the library, typed as any call is.
//!
//! An address is a value of type `Pointer(T)`, and the right to use it is a
//! token, `Access(T, at, content, part)`. The names are those of
//! `memory.lus`, which the signature holds; a form whose names are not set
//! is `CoreError::BadId`, a declaration the core does not hold.
//!
//! **The cell of a local.** `Cell(T)` gives the tuple `(at: Pointer(T), access:
//! Access(T, at, .Uninitialized, 1), frame: Frame(at))`, with no mark written: the address of a new cell
//! of `T`, the whole access to it, empty, and its frame mark. `End(frame,
//! access)` takes the frame mark of the cell at `at` and an `Access(T, at,
//! content, 1)` whose content may die: it is `.Uninitialized`, or `T` is of class
//! `free`. The usage pass says where a `Cell` and its frame mark may stand
//! (`check::usage`).
//!
//! **A record in a cell.** A cell of a `type` of one constructor, or of a
//! tuple type, is the cells of its fields. The fields of a constructor stand
//! under the parameters of its type, whatever index it refines. A tuple
//! type whose last field is named `self`, with every other field erased, is
//! a value with the parameters of its type left out (`lang.md` 2.3 and
//! 2.13), a some-type: its cell is the cell of
//! that value, so its fields are those of the type of the value, when that
//! is a record, and it is no record when that is none. The parameters left
//! out on the way stand before the fields, as variables their types name.
//!
//! **The address of a field.** `Field(at, i)` with `at: Pointer(R)` and `R` a
//! record is the address of the cell of field `i`, which has to be in the
//! program. It has the type `Pointer` of the type of that cell.
//!
//! **The type of the cell of a field** is the type of the field when that
//! type names no other field and no parameter left out. When it does, it is
//! the some-type of what it names, erased, in the order it is declared, and
//! then of the field itself as its value: `(capacity: ghost u64, self:
//! Pointer(Array(T, natural(cap))))`.
//! What one of those names is among them. A type names a field or a
//! parameter that occurs in it as it stands under them, with no call of a
//! definition unfolded.
//!
//! **The cut.** `Cut(access)` with `access: Access(R, at, content, part)`
//! gives the tuple of the shell, `Shell(R, at, content, part)`, and then of
//! one token for each field of `R` that is not erased, in order:
//!
//! - for a field in the program, the access to its cell at the same part,
//!   `Access(F, Field(at, i), c, part)`, where `c` is `.Uninitialized` when the
//!   content is `.Uninitialized`, and `.Initialized` of the field of the value when the
//!   content is `.Initialized(v)`: `v.i`, or the tuple of what the type of the cell
//!   leaves out, as `v` has it, and of `v.i`;
//! - for a field held `tracked`, when the content is `.Initialized(v)`, the token
//!   it is: at part 1 a value of the type of the field at `v`, and at any
//!   other part an `Access`, an `Allocation`, a `Device`, a `Stake` or a `Seen`
//!   at its own part scaled, `part_product(part, q)`. A token of any other type
//!   has no part, and the content is not cut.
//!
//! A content that is neither `.Uninitialized` nor `.Initialized(v)` is not cut. A field
//! of `v` is a projection, which computes on a constructor and is stuck on
//! anything else, so the record need not be a constructor that is written.
//!
//! **The mend.** `Mend(content, shell, fields)` with `shell: Shell(R, at,
//! held, part)` gives `Access(R, at, content, part)`. The fields are what
//! the cut of an `Access(R, at, content, part)` gives, each compared with
//! what stands for it: an access at the address of the field, at the part
//! of the shell, whose content is the field of `content`, compared field by
//! field; a token of the type the cut gives. And either `content` is the
//! content of the shell, by conversion, or the part is 1: below part 1 the
//! erased fields of a record are not chosen again.
//!
//! A part is 1 when it converts with the literal, and two parts are the same
//! when they convert. Nothing here decides an equation between parts
//! (`lang.md` 3.1): whoever writes a form where that takes a proof casts the
//! token first.

use crate::region::Region;
use crate::value::Spine;
use std::collections::BTreeSet;

use super::typing::{Locals, class_above, type_of_at, typed_against};
use super::{CheckCode, CheckError, Datum};
use crate::class::{self, Class4, class_of, fits};
use crate::conv::{ConvAt, ConvMode, NoSolving, convert_at};
use crate::count;
use crate::eval::{Cx, apply_at, eval_at, force_at, form_value, project_at};
use crate::level::LevelGraph;
use crate::nat::BigUint;
use crate::quote::{QuoteMode, quote_at};
use crate::strict;
use crate::value::{Args, Closure, Elim, Env, FormValue, Former, Head, Lazy, Value};
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{Class, CtorId, GlobalId, Ix, Lvl, Name, Origin, TermId, TypeConId};
use lus_term::library::Known;
use lus_term::signature::GlobalKind;
use lus_term::term::{Binder, CELL_FRAME, Form, SortClass, Term, Written};

/// The name of a field the checker made, which the source never writes.
const NO_NAME: Name = Name(0);

/// Why a built-in form of memory is refused where it stands. A form that is
/// built wrong, with a part that is no token or a field its record does not
/// have, is `CoreError::Malformed` and none of these.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Refused {
    /// The type of the cell of a local is not in the program: a value of it
    /// has no address.
    NotInProgram,
    /// The field is erased or a token: it occupies no cell, so it has no
    /// address (`lang.md` 2.10).
    NoCell(u32),
    /// The end of a cell, or a mend to another content than the shell has,
    /// with a part that is not 1.
    NotWhole,
    /// The end of a cell whose content may not die: it is not `.Uninitialized`,
    /// and its type is not of class `free`.
    CannotDie,
    /// A cut of a content that is neither `.Uninitialized` nor `.Initialized` of a value.
    ContentNotKnown,
    /// A cut below part 1 of a content that holds, in that field, a token
    /// with no part.
    HoldsNoPart(u32),
    /// A mend with the access to that field at another part than the shell.
    AnotherPart(u32),
    /// A mend with the access to that field holding another content than
    /// the content of the mend has there.
    AnotherContent(u32),
    /// A mend with a token for that field of another type than the content
    /// of the mend gives it.
    AnotherToken(u32),
    /// A cut or a mend of a record whose constructor the definition does not
    /// see (`lang.md` 2.9 and 2.10).
    NotVisible,
    /// A mend of a variant to another constructor than its shell keeps:
    /// another constructor is written whole, into the empty cell (`lang.md`
    /// 2.10).
    AnotherArm,
}

impl Refused {
    /// The row of `lang.md` section 8 the refusal is.
    ///
    /// # Cost
    ///
    /// Constant: one `match` on the refusal.
    pub fn code(self) -> CheckCode {
        match self {
            Refused::NotInProgram | Refused::NoCell(_) => CheckCode::NoPlace,
            Refused::NotWhole | Refused::HoldsNoPart(_) | Refused::AnotherPart(_) => {
                CheckCode::AccessNotWhole
            }
            Refused::CannotDie => CheckCode::CellCannotDie,
            Refused::ContentNotKnown => CheckCode::CellNotFull,
            Refused::AnotherContent(_) | Refused::AnotherToken(_) | Refused::AnotherArm => {
                CheckCode::ContentDiffers
            }
            Refused::NotVisible => CheckCode::OpenedOutsideItsModule,
        }
    }

    /// What the refusal says.
    ///
    /// # Cost
    ///
    /// Constant: one `match` on the refusal, giving a fixed text.
    ///
    /// # Called by
    ///
    /// `lus_elab::memory::field_has_a_cell`.
    pub fn text(self) -> &'static str {
        match self {
            Refused::NotInProgram => {
                "a value of a type that is not in the program has no cell, and no address"
            }
            Refused::NoCell(_) => {
                "an erased field and a token occupy no cell: a path to one is a projection of \
                 the content, and it has no address"
            }
            Refused::NotWhole => "this asks the whole access, part 1",
            Refused::CannotDie => {
                "the cell holds a value used once: it ends empty, or holding a value of class `free`"
            }
            Refused::ContentNotKnown => {
                "the content is not known to be a value or `.Uninitialized`, so the access to the \
                 record is not cut into its fields"
            }
            Refused::HoldsNoPart(_) => {
                "the content holds a token that has no part, so its access is cut at part 1 only"
            }
            Refused::AnotherPart(_) => {
                "a record is mended from its shell and its fields at one part"
            }
            Refused::AnotherContent(_) => {
                "the cell of the field does not hold what the content of the record has there"
            }
            Refused::AnotherToken(_) => {
                "the token is not of the type the content of the record gives its field"
            }
            Refused::NotVisible => {
                "the constructor of the record is not visible here, so its access is not cut \
                 into its fields, nor mended from them"
            }
            Refused::AnotherArm => {
                "the cell is mended at the constructor its shell keeps: another constructor is \
                 written whole, into the empty cell"
            }
        }
    }

    /// The field the refusal is about, when it is about one.
    ///
    /// # Cost
    ///
    /// Constant: one `match` on the refusal.
    pub fn field(self) -> Option<u32> {
        match self {
            Refused::NoCell(field)
            | Refused::HoldsNoPart(field)
            | Refused::AnotherPart(field)
            | Refused::AnotherContent(field)
            | Refused::AnotherToken(field) => Some(field),
            _ => None,
        }
    }

    /// The refusal as the error of a pass, at the place the form stands.
    ///
    /// # Cost
    ///
    /// Constant: it builds one [`CheckError`] with at most one datum and the
    /// note.
    ///
    /// # Called by
    ///
    /// `crate::check::usage::Walk::judge`.
    pub fn error(self, origin: Origin) -> CheckError {
        let error = CheckError::new(origin, self.code());
        let error = match self.field() {
            Some(field) => error.with("field", Datum::Count(u64::from(field))),
            None => error,
        };
        error.note(self.text())
    }
}

/// A type, or why the form is refused.
pub type Judged<'r> = Result<Value<'r>, Refused>;

// ---- the names -------------------------------------------------------------------

/// The declarations of `memory.lus` and of the prelude the forms are typed
/// with.
#[derive(Clone, Copy)]
struct Names {
    ref_type: GlobalId,
    access: GlobalId,
    shell: GlobalId,
    content: TypeConId,
    uninit: CtorId,
    init: CtorId,
    /// What names the tokens a cut gave out in its shell, a `List` of
    /// `Piece` of `memory.lus`; `None` in a signature without them.
    pieces: Option<Pieces>,
}

/// The prelude's `Option` and `Natural`, which write the constructor a
/// shell keeps beside a content `.Uninitialized`: `.Some(n)`, with `n` its
/// number in its declaration, or `.None` (`lang.md` 2.10).
#[derive(Clone, Copy)]
struct Kept {
    none: CtorId,
    some: CtorId,
    natural: TypeConId,
}

impl Kept {
    fn of(builtins: &lus_term::signature::Builtins) -> Option<Kept> {
        Some(Kept {
            none: builtins.ctor(Known::PreludeOptionNone)?,
            some: builtins.ctor(Known::PreludeOptionSome)?,
            natural: builtins.type_con(Known::PreludeNatural)?,
        })
    }
}

/// The `Piece` of `memory.lus`, its constructor, and the two constructors of
/// the prelude's `List`, which together write the `taken` of a shell
/// (`lang.md` 2.10).
#[derive(Clone, Copy)]
struct Pieces {
    piece: TypeConId,
    one: CtorId,
    nil: CtorId,
    cons: CtorId,
}

impl Pieces {
    fn of(builtins: &lus_term::signature::Builtins) -> Option<Pieces> {
        Some(Pieces {
            piece: builtins.type_con(Known::MemoryPiece)?,
            one: builtins.ctor(Known::MemoryPiecePiece)?,
            nil: builtins.ctor(Known::PreludeListNil)?,
            cons: builtins.ctor(Known::PreludeListPrepend)?,
        })
    }
}

impl Names {
    fn of<'r>(cx: &Cx<'r>) -> Result<Names, CoreError> {
        let builtins = cx.signature().builtins();
        Ok(Names {
            ref_type: builtins
                .global(Known::MemoryPointer)
                .ok_or(CoreError::BadId)?,
            access: builtins
                .global(Known::MemoryAccess)
                .ok_or(CoreError::BadId)?,
            shell: builtins
                .global(Known::MemoryShell)
                .ok_or(CoreError::BadId)?,
            content: builtins
                .type_con(Known::PreludeContent)
                .ok_or(CoreError::BadId)?,
            uninit: builtins
                .ctor(Known::PreludeContentUninitialized)
                .ok_or(CoreError::BadId)?,
            init: builtins
                .ctor(Known::PreludeContentInitialized)
                .ok_or(CoreError::BadId)?,
            pieces: Pieces::of(builtins),
        })
    }
}

/// A former applied to these arguments: a declared one through its global,
/// and a `type` as it stands.
fn applied<'r>(
    cx: &Cx<'r>,
    former: impl Into<Former>,
    args: Vec<Value<'r>>,
    rec: u32,
) -> Result<Value<'r>, CoreError> {
    match former.into() {
        Former::Global(id) => apply_at(
            cx,
            crate::make::global_value(cx, id)?,
            cx.region().run(args),
            rec,
        ),
        former @ Former::Type(_) => Ok(former.applied(cx, cx.region().run(args))),
    }
}

/// The arguments of a former when a type is that former applied to as many.
fn arguments<'r>(
    cx: &Cx<'r>,
    ty: &Value<'r>,
    former: impl Into<Former>,
    arity: usize,
    rec: u32,
) -> Result<Option<Args<'r>>, CoreError> {
    let forced = force_at(cx, *ty, rec)?;
    Ok(former
        .into()
        .arguments(&forced)
        .filter(|args| args.len() == arity))
}

/// `Pointer(ty)`, the type of the address of a cell of `ty`.
///
/// # Cost
///
/// One [`apply_at`] of the global `Pointer` to the type. The type is shared, not
/// copied, so the cost does not grow with its size.
///
/// # Called by
///
/// [`crate::check::typing::type_of_at`], `lus_elab::memory::ref_of`,
/// `lus_elab::operator::string`.
pub fn ref_of<'r>(cx: &Cx<'r>, ty: Value<'r>, rec: u32) -> Result<Value<'r>, CoreError> {
    let former = cx
        .signature()
        .builtins()
        .global(Known::MemoryPointer)
        .ok_or(CoreError::BadId)?;
    applied(cx, former, vec![ty], rec)
}

/// What an address of this type points to: `T` for a `Pointer(T)`, and `None`
/// for any other type.
///
/// # Cost
///
/// One [`force_at`] of the type, and a match on the head against `Pointer`.
///
/// # Called by
///
/// `crate::check::tokens::At::frame`, `crate::check::tokens::At::field`,
/// `crate::check::tokens::At::mend`, `lus_elab::memory::pointee`.
pub fn pointee<'r>(cx: &Cx<'r>, ty: &Value<'r>, rec: u32) -> Result<Option<Value<'r>>, CoreError> {
    let Some(former) = cx.signature().builtins().global(Known::MemoryPointer) else {
        return Ok(None);
    };
    Ok(arguments(cx, ty, former, 1, rec)?.and_then(|args| args.first().cloned()))
}

/// The arguments of an `Access` or of a `Shell`: the type of the cell, its
/// address, its content and the part, and for a shell the tokens its cut
/// gave out (`lang.md` 2.10).
#[derive(Clone)]
struct Token<'r> {
    ty: Value<'r>,
    at: Value<'r>,
    content: Value<'r>,
    part: Value<'r>,
    /// The `taken` of a shell; `None` for an access.
    taken: Option<Value<'r>>,
    /// The `kept` of a shell, the constructor it keeps where its content
    /// states none; `None` for an access.
    kept: Option<Value<'r>>,
}

/// The parts of a type that is `former` applied to a type, an address, a
/// content and a part, and for a shell what its cut gave out. Anything else
/// is a form built wrong.
fn token<'r>(
    cx: &Cx<'r>,
    ty: &Value<'r>,
    former: GlobalId,
    rec: u32,
) -> Result<Token<'r>, CoreError> {
    let forced = force_at(cx, *ty, rec)?;
    let args = Former::from(former)
        .arguments(&forced)
        .ok_or(CoreError::Malformed)?;
    let (ty, at, content, part, taken, kept) = match args.as_ref() {
        [ty, at, content, part] => (ty, at, content, part, None, None),
        [ty, at, content, part, taken, kept] => (ty, at, content, part, Some(*taken), Some(*kept)),
        _ => return Err(CoreError::Malformed),
    };
    Ok(Token {
        ty: *ty,
        at: *at,
        content: *content,
        part: *part,
        taken,
        kept,
    })
}

/// The tokens a shell names, in order: its `taken` written out as a `List`
/// of `.Piece(T, token)` down to `.Nil` (`lang.md` 2.10). `None` where it
/// is not written out, so it names none.
///
/// # Cost
///
/// One force of each link of the chain: linear in the number of tokens, at
/// most [`MAX_DEPTH`].
///
/// # Called by
///
/// [`At::mend`], `lus_elab::moves::mend`.
pub fn shell_taken<'r>(
    cx: &Cx<'r>,
    taken: &Value<'r>,
    rec: u32,
) -> Result<Option<Vec<Value<'r>>>, CoreError> {
    let Some(pieces) = Pieces::of(cx.signature().builtins()) else {
        return Ok(None);
    };
    let mut tokens = Vec::new();
    let mut chain = *taken;
    for _ in 0..MAX_DEPTH {
        match force_at(cx, chain, rec)? {
            Value::Ctor(id, ..) if id == pieces.nil => return Ok(Some(tokens)),
            Value::Ctor(id, args, ..) if id == pieces.cons => {
                let [_, head, rest] = args.as_ref() else {
                    return Err(CoreError::Malformed);
                };
                let Value::Ctor(one, fields, ..) = force_at(cx, *head, rec)? else {
                    return Ok(None);
                };
                let ([_, token], true) = (fields.as_ref(), one == pieces.one) else {
                    return Ok(None);
                };
                tokens.push(*token);
                chain = *rest;
            }
            _ => return Ok(None),
        }
    }
    Err(CoreError::TooDeep)
}

/// Whether any token of this type is the one a content names: two tokens
/// of a type that is all there is of them are one value (`lang.md` 1.5,
/// 2.10), and the mend reads that rule of conversion. A variable, a
/// projection of one, and anything else a later instance fills in is no
/// such type. `depth` is where the type stands.
///
/// # Cost
///
/// One [`crate::class::all_there_is`] of the type.
///
/// # Called by
///
/// [`At::mend`], [`At::cut_tuple`], `lus_elab::moves::holds_every_piece`.
pub fn whole_by_type<'r>(
    cx: &Cx<'r>,
    depth: Lvl,
    ty: &Value<'r>,
    rec: u32,
) -> Result<bool, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let none = |_: Lvl| None;
    crate::class::all_there_is(cx, crate::class::Locals::Lookup(depth, &none), ty)
}

impl<'r> Token<'r> {
    /// The type of the token of that former: an access takes no `taken`.
    fn ty(&self, cx: &Cx<'r>, former: GlobalId, rec: u32) -> Result<Value<'r>, CoreError> {
        let mut args = vec![self.ty, self.at, self.content, self.part];
        args.extend(self.taken);
        args.extend(self.kept);
        applied(cx, former, args, rec)
    }

    /// The same token as an access: what a shell is mended into.
    fn access(self) -> Token<'r> {
        Token {
            taken: None,
            kept: None,
            ..self
        }
    }
}

/// The part 1, the whole: `.Whole(0)` (`lang.md` 2.10).
///
/// # Cost
///
/// Constant: it builds the constructor `.Whole(0)`, with one lookup in the
/// signature.
///
/// # Called by
///
/// `crate::valid::kept`, `lus_elab::memory::ends`,
/// `lus_elab::memory::is_whole`, `lus_elab::moves::mend`,
/// `lus_elab::facts::asked_of_pair`.
pub fn whole<'r>(cx: &Cx<'r>) -> Result<Value<'r>, CoreError> {
    let whole = cx
        .signature()
        .builtins()
        .ctor(Known::MemoryPartWhole)
        .ok_or(CoreError::BadId)?;
    Ok(crate::make::ctor_value(
        cx,
        whole,
        cx.region()
            .run([Value::Nat(cx.region().nat(BigUint::ZERO))]),
    ))
}

/// What a content is, as far as a cut reads it.
enum Held<'r> {
    /// `.Uninitialized`.
    Empty,
    /// `.Initialized(v)`, with `v`.
    Full(Value<'r>),
    /// Anything else: a variable, a `match` that does not reduce.
    Stuck,
}

/// A content in weak head normal form, read as a cut reads it.
fn held<'r>(
    cx: &Cx<'r>,
    names: &Names,
    content: &Value<'r>,
    rec: u32,
) -> Result<Held<'r>, CoreError> {
    Ok(match force_at(cx, *content, rec)? {
        Value::Ctor(id, ..) if id == names.uninit => Held::Empty,
        Value::Ctor(id, args, ..) if id == names.init => match args.as_ref() {
            [_, value] => Held::Full(*value),
            _ => Held::Stuck,
        },
        _ => Held::Stuck,
    })
}

/// Whether a value is the constructor `ctor` applied, in weak head normal
/// form.
fn is_ctor<'r>(cx: &Cx<'r>, value: &Value<'r>, ctor: CtorId, rec: u32) -> Result<bool, CoreError> {
    Ok(matches!(force_at(cx, *value, rec)?, Value::Ctor(id, ..) if id == ctor))
}

/// Whether a cell of this type holds a `type` of several constructors, none
/// of which refines an index: a variant, whose fields are those of the
/// constructor it holds (`lang.md` 2.10).
///
/// # Cost
///
/// One [`force_at`] of the type, and one lookup of each of its constructors.
///
/// # Called by
///
/// [`arm_of`], [`cut_pieces`], `lus_elab::memory::with_place`,
/// `lus_elab::matching::in_place`.
pub fn variant<'r>(cx: &Cx<'r>, ty: &Value<'r>, rec: u32) -> Result<bool, CoreError> {
    let Value::TypeCon(id, ..) = force_at(cx, *ty, rec)? else {
        return Ok(false);
    };
    let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
    if decl.ctors.len() < 2 {
        return Ok(false);
    }
    for ctor in &decl.ctors {
        let ctor = cx.signature().ctor(*ctor).ok_or(CoreError::BadId)?;
        if !ctor.own_result_indices.is_empty() {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Which record a cell of `ty` holding `content` is the cells of: `Some(None)`
/// for a record, `Some(Some(ctor))` for a variant whose content is `.Initialized`
/// of that constructor applied, and `None` for a variant whose content
/// states no constructor and for any other type (`lang.md` 2.10).
///
/// # Cost
///
/// [`variant`], then one [`force_at`] of the content and of its value.
///
/// # Called by
///
/// `At::pieces`, [`cut_pieces`], `lus_elab::moves::record_ctor`.
fn arm_of<'r>(
    cx: &Cx<'r>,
    names: &Names,
    ty: &Value<'r>,
    (content, kept): (&Value<'r>, Option<CtorId>),
    rec: u32,
) -> Result<Option<Option<CtorId>>, CoreError> {
    if !variant(cx, ty, rec)? {
        return Ok(Some(None));
    }
    let value = match held(cx, names, content, rec)? {
        Held::Full(value) => value,
        // A shell made by a write that left the fields empty keeps the
        // constructor beside `.Uninitialized` (`lang.md` 2.10).
        Held::Empty => return Ok(kept.map(Some)),
        Held::Stuck => return Ok(None),
    };
    let Value::Ctor(ctor, ..) = force_at(cx, value, rec)? else {
        return Ok(None);
    };
    Ok(Some(Some(ctor)))
}

/// The constructor of a cell of `ty` that the `kept` of a shell writes:
/// `.Some(n)` is the constructor numbered `n` in its declaration, from 0
/// (`lang.md` 2.10). `None` for `.None`, for a number past the constructors,
/// and where `kept` is not written out.
///
/// # Cost
///
/// One [`force_at`] of the type and of `kept`, and one of the number.
///
/// # Called by
///
/// `At::kept_of`, `lus_elab::moves::record_ctor`, `lus_elab::memory::stated_constructor`.
pub fn kept_arm<'r>(
    cx: &Cx<'r>,
    ty: &Value<'r>,
    kept: &Value<'r>,
    rec: u32,
) -> Result<Option<CtorId>, CoreError> {
    let Some(names) = Kept::of(cx.signature().builtins()) else {
        return Ok(None);
    };
    let Value::Ctor(id, args, ..) = force_at(cx, *kept, rec)? else {
        return Ok(None);
    };
    let [_, number] = args.as_ref() else {
        return Ok(None);
    };
    if id != names.some {
        return Ok(None);
    }
    let Value::Nat(number) = force_at(cx, *number, rec)? else {
        return Ok(None);
    };
    let Value::TypeCon(type_con, ..) = force_at(cx, *ty, rec)? else {
        return Ok(None);
    };
    let decl = cx.signature().type_con(type_con).ok_or(CoreError::BadId)?;
    let Some(at) = usize::try_from(number.get()).ok() else {
        return Ok(None);
    };
    Ok(decl.ctors.get(at).copied())
}

/// The `kept` of a shell of a cell of `ty` that keeps `ctor`: `.Some(n)`,
/// `n` its number in the declaration, and `.None` where `ctor` is `None`,
/// as the content states the constructor (`lang.md` 2.10).
///
/// # Cost
///
/// One [`force_at`] of the type and a scan of its constructors.
///
/// # Called by
///
/// `At::cut_tuple`, `lus_elab::moves::begin`.
pub fn kept_value<'r>(
    cx: &Cx<'r>,
    ty: &Value<'r>,
    ctor: Option<CtorId>,
    rec: u32,
) -> Result<Value<'r>, CoreError> {
    let names = Kept::of(cx.signature().builtins()).ok_or(CoreError::BadId)?;
    let natural = crate::make::type_con_value(cx, names.natural, cx.region().run(Vec::new()));
    let Some(ctor) = ctor else {
        return Ok(crate::make::ctor_value(
            cx,
            names.none,
            cx.region().run(vec![natural]),
        ));
    };
    let Value::TypeCon(type_con, ..) = force_at(cx, *ty, rec)? else {
        return Err(CoreError::Malformed);
    };
    let decl = cx.signature().type_con(type_con).ok_or(CoreError::BadId)?;
    let at = decl
        .ctors
        .iter()
        .position(|found| *found == ctor)
        .ok_or(CoreError::Malformed)?;
    let number = Value::Nat(cx.region().nat(num_bigint::BigUint::from(at)));
    Ok(crate::make::ctor_value(
        cx,
        names.some,
        cx.region().run(vec![natural, number]),
    ))
}

/// The constructor the content of a cell of `ty` states, where the cell
/// holds a variant (`lang.md` 2.10): `Some(None)` for a cell of a record,
/// `Some(Some(ctor))` for a variant whose content is `.Initialized` of `ctor`
/// applied, and `None` where the content states no constructor.
///
/// # Cost
///
/// As [`arm_of`].
///
/// # Called by
///
/// `lus_elab::memory::with_place`, `lus_elab::moves::record_ctor`.
pub fn stated_arm<'r>(
    cx: &Cx<'r>,
    ty: &Value<'r>,
    (content, kept): (&Value<'r>, Option<CtorId>),
    rec: u32,
) -> Result<Option<Option<CtorId>>, CoreError> {
    let names = Names::of(cx)?;
    arm_of(cx, &names, ty, (content, kept), rec)
}

/// Whether two values at `depth` convert, with nothing unknown solved by the
/// question.
fn same<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    depth: Lvl,
    one: &Value<'r>,
    other: &Value<'r>,
    rec: u32,
) -> Result<bool, CoreError> {
    let at = ConvAt {
        depth,
        mode: ConvMode::Full,
        origin: Origin::CHECKER,
    };
    Ok(convert_at(cx, levels, at, one, other, &mut NoSolving, rec)?.is_equal())
}

// ---- records ----------------------------------------------------------------------

/// What stands for the parameters left out and the fields of a record while
/// their types are read.
#[derive(Clone, Copy)]
enum Under<'a, 'r> {
    /// Each is the variable at its own level, the first at this one.
    Fresh(Lvl),
    /// The ones of this list are the variables at their place in it, the
    /// first at this level. No type that is asked for names another.
    Among(Lvl, &'a [usize]),
    /// Each is what this value has there.
    Value(&'a Value<'r>),
}

/// One parameter a type leaves out, or one field of a record.
struct Entry<'r> {
    name: Name,
    written: Written,
    /// Its type, under what stands for the ones before it.
    ty: Value<'r>,
    /// What stands for it.
    value: Value<'r>,
}

/// The record a cell holds (`lang.md` 2.10): the parameters its type leaves
/// out, in order, and then its fields.
struct Record<'r> {
    entries: Vec<Entry<'r>>,
    /// How many of them are parameters left out.
    params: usize,
}

/// True for the binders of a some-type, a value with parameters of its
/// type left out (`lang.md` 2.3 and 2.13): its last field is the value,
/// named `self`, and every other field is erased. No field of the source
/// has that name, so a tuple type written by hand, `(k: ghost u64, v: Point)`,
/// is a record whatever its marks.
///
/// # Cost
///
/// Constant: the name of the last binder against the name the signature keeps
/// for a some-type, then [`leaves_out`].
///
/// # Mirrors
///
/// `lus_kernel::forms::is_some_type` checks this again: the binders of a tuple
/// type are those of a some-type (`lang.md` 2.13).
///
/// # Called by
///
/// `crate::conv::Conversion::shapes`, `crate::check::tokens::record_of`,
/// `lus_elab::memory::value_written`, `lus_elab::memory::params_asked`,
/// `lus_elab::moves::packed_as_asked`, `lus_elab::moves::constructed`,
/// `lus_elab::names::some_type_former`.
pub fn is_some_type<'r>(cx: &Cx<'r>, binders: &[Binder]) -> bool {
    let Some(value) = cx.signature().some_value() else {
        return false;
    };
    binders.last().is_some_and(|last| last.name == value) && leaves_out(binders)
}

/// True for binders that have the marks of a some-type: every field is
/// written `ghost` but the last. The marks alone do not tell one: a tuple type
/// written by hand may have them, and [`is_some_type`] reads the name.
///
/// # Cost
///
/// One scan of the binders, linear in their number; it reads marks only.
///
/// # Called by
///
/// [`is_some_type`].
pub fn leaves_out(binders: &[Binder]) -> bool {
    match binders.split_last() {
        Some((last, left)) => {
            !left.is_empty()
                && last.written != Written::Ghost
                && left.iter().all(|binder| binder.written == Written::Ghost)
        }
        None => false,
    }
}

/// The one constructor of the record a cell of this type holds, read
/// through a some-type, or `None` when it holds no record.
///
/// # Cost
///
/// One loop turn for each some-type the cell's type is read through, at most
/// [`MAX_DEPTH`]. A turn forces the type with [`force_at`], copies the binders
/// of its tuple type, pushes one variable for each binder left out, and
/// evaluates the type of the last binder once with [`eval_at`]. It is linear in
/// the number of binders over the some-types nested.
///
/// # Called by
///
/// `crate::check::tokens::At::sees_record`.
pub fn record_ctor<'r>(cx: &Cx<'r>, ty: &Value<'r>, rec: u32) -> Result<Option<CtorId>, CoreError> {
    let mut current = *ty;
    for _ in 0..MAX_DEPTH {
        match force_at(cx, current, rec)? {
            Value::TupleTy(closure, _) => {
                let binders = cx
                    .store()
                    .telescope(closure.telescope)
                    .ok_or(CoreError::BadId)?
                    .to_vec();
                if !is_some_type(cx, &binders) {
                    return Ok(None);
                }
                // Which record the value is does not depend on what is left
                // out: a variable no scope holds stands for each.
                let (last, left) = binders.split_last().ok_or(CoreError::Malformed)?;
                let mut env = closure.env;
                for _ in left {
                    env = env.push(cx.region(), Value::var(Lvl(u32::MAX)));
                }
                current = eval_at(cx, &env, last.ty, rec)?;
            }
            Value::TypeCon(id, ..) => {
                let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
                return Ok(match decl.ctors.as_slice() {
                    [only] => Some(*only),
                    _ => None,
                });
            }
            _ => return Ok(None),
        }
    }
    Err(CoreError::TooDeep)
}

/// The record a cell of this type holds, or `None` when it holds none.
/// `arm` is the constructor of a type of several whose fields are meant: a
/// cell of such a type holds the record of the constructor its content
/// states (`lang.md` 2.10). `None` asks a record of one constructor.
fn record_of<'r>(
    cx: &Cx<'r>,
    ty: &Value<'r>,
    under: Under<'_, 'r>,
    arm: Option<CtorId>,
    rec: u32,
) -> Result<Option<Record<'r>>, CoreError> {
    let telescope = |id| cx.store().telescope(id).map(<[Binder]>::to_vec);
    let mut entries: Vec<Entry> = Vec::new();
    let mut current = *ty;
    // What the cell holds, as far as the walk has gone into it.
    let mut held = match under {
        Under::Value(value) => Some(*value),
        _ => None,
    };
    for _ in 0..MAX_DEPTH {
        let (env, binders) = match force_at(cx, current, rec)? {
            Value::TupleTy(closure, _) => {
                let binders = telescope(closure.telescope).ok_or(CoreError::BadId)?;
                if is_some_type(cx, &binders) {
                    // The cell is the cell of the value: its fields are
                    // those of the type of the value.
                    let mut env = closure.env;
                    let (last, left) = binders.split_last().ok_or(CoreError::Malformed)?;
                    for (place, binder) in left.iter().enumerate() {
                        let entry =
                            entry(cx, &env, binder, entries.len(), place, under, &held, rec)?;
                        env = env.push(cx.region(), entry.value);
                        entries.push(entry);
                    }
                    current = eval_at(cx, &env, last.ty, rec)?;
                    held = match held {
                        Some(value) => {
                            Some(project_at(cx, value, count(left.len()), last.name, rec)?)
                        }
                        None => None,
                    };
                    continue;
                }
                (closure.env, binders)
            }
            Value::TypeCon(id, args, levels) => {
                let decl = cx.signature().type_con(id).ok_or(CoreError::BadId)?;
                let chosen = match (arm, decl.ctors.as_slice()) {
                    (None, [only]) => *only,
                    (Some(arm), ctors) if ctors.len() > 1 && ctors.contains(&arm) => arm,
                    _ => return Ok(None),
                };
                let params = cx.store().telescope_len(decl.own_params) as usize;
                let ctor = *cx.signature().ctor(chosen).ok_or(CoreError::BadId)?;
                // The fields stand under the parameters, which come first in
                // the arguments, and never under an index: a constructor that
                // refines one is cut as any other (`lang.md` 2.10).
                let Some(given) = args.get(..params) else {
                    return Ok(None);
                };
                let env = crate::eval::former_env(cx, id, levels)
                    .extend(cx.region(), given.iter().cloned());
                (env, telescope(ctor.own_fields).ok_or(CoreError::BadId)?)
            }
            _ => return Ok(None),
        };
        let params = entries.len();
        let mut env = env;
        for (place, binder) in binders.iter().enumerate() {
            let entry = entry(cx, &env, binder, entries.len(), place, under, &held, rec)?;
            env = env.push(cx.region(), entry.value);
            entries.push(entry);
        }
        return Ok(Some(Record { entries, params }));
    }
    Err(CoreError::TooDeep)
}

/// One entry of a record: its type under `env`, and what stands for it.
/// `index` is its place among the entries, and `place` its number in the
/// constructor or the tuple that `held` is.
#[allow(clippy::too_many_arguments)]
fn entry<'r>(
    cx: &Cx<'r>,
    env: &Env<'r>,
    binder: &Binder,
    index: usize,
    place: usize,
    under: Under<'_, 'r>,
    held: &Option<Value<'r>>,
    rec: u32,
) -> Result<Entry<'r>, CoreError> {
    let ty = eval_at(cx, env, binder.ty, rec)?;
    let level = |base: Lvl, at: usize| Lvl(base.0.saturating_add(count(at)));
    let value = match (under, held) {
        (Under::Fresh(base), _) => Value::var(level(base, index)),
        // An entry that no type asked for names is never read.
        (Under::Among(base, named), _) => match named.iter().position(|one| *one == index) {
            Some(at) => Value::var(level(base, at)),
            None => Value::var(Lvl(u32::MAX)),
        },
        (Under::Value(_), Some(held)) => project_at(cx, *held, count(place), binder.name, rec)?,
        (Under::Value(_), None) => return Err(CoreError::Malformed),
    };
    Ok(Entry {
        name: binder.name,
        written: binder.written,
        ty,
        value,
    })
}

impl<'r> Record<'r> {
    /// How many fields the record has.
    fn fields(&self) -> usize {
        self.entries.len().saturating_sub(self.params)
    }

    /// The entry of a field, by its number.
    fn field(&self, field: usize) -> Result<&Entry<'r>, CoreError> {
        self.entries
            .get(self.params.saturating_add(field))
            .ok_or(CoreError::Malformed)
    }

    /// The class each field is declared of. The record is read under fresh
    /// variables, the first at the depth of `locals`: a layout does not
    /// depend on a value. A field of class `linear` or `free` is in the program and
    /// has a cell, one of class `tracked` is a token the content holds, and
    /// one of class `ghost` is kept by the shell.
    fn classes(&self, cx: &Cx<'r>, locals: &Locals<'r>) -> Result<Vec<Class>, CoreError> {
        let mut above = Vec::with_capacity(self.entries.len());
        let mut classes = Vec::with_capacity(self.fields());
        for (index, entry) in self.entries.iter().enumerate() {
            if index >= self.params {
                classes.push(class_above(cx, locals, &above, entry.written, &entry.ty)?);
            }
            above.push(entry.ty);
        }
        Ok(classes)
    }

    /// The entries the type of a field names, and the ones those name, in
    /// order: what the type of its cell leaves out. The record is read
    /// under fresh variables, the first at `depth`.
    fn left_out(
        &self,
        cx: &mut Cx<'r>,
        depth: Lvl,
        field: usize,
        rec: u32,
    ) -> Result<Vec<usize>, CoreError> {
        let mut found = BTreeSet::new();
        let mut todo = vec![self.params.saturating_add(field)];
        while let Some(at) = todo.pop() {
            let entry = self.entries.get(at).ok_or(CoreError::Malformed)?;
            // Written back under the entries before it, the type names
            // each of them by its index, the last at 0.
            let under = Lvl(depth.0.saturating_add(count(at)));
            let written = quote_at(cx, under, &entry.ty, QuoteMode::Folded, rec)?;
            for ix in strict::names(cx, written)? {
                let named = at
                    .checked_sub(1)
                    .and_then(|last| last.checked_sub(ix as usize));
                if let Some(named) = named
                    && found.insert(named)
                {
                    todo.push(named);
                }
            }
        }
        Ok(found.into_iter().collect())
    }
}

/// What the type of the cell of a field of a record is made of: the entries
/// it leaves out, and the type itself, under `depth` variables.
struct CellType<'r> {
    left_out: Vec<usize>,
    ty: Value<'r>,
}

/// The type of the cell of a field of the record a cell of `cell` holds.
fn cell_of<'r>(
    cx: &mut Cx<'r>,
    depth: Lvl,
    cell: &Value<'r>,
    field: usize,
    arm: Option<CtorId>,
    rec: u32,
) -> Result<CellType<'r>, CoreError> {
    let fresh = record_of(cx, cell, Under::Fresh(depth), arm, rec)?.ok_or(CoreError::Malformed)?;
    let left_out = fresh.left_out(cx, depth, field, rec)?;
    // The types again, with what the cell leaves out standing at the place
    // it has among the binders of the tuple type.
    let named = record_of(cx, cell, Under::Among(depth, &left_out), arm, rec)?
        .ok_or(CoreError::Malformed)?;
    let own = named.params.saturating_add(field);
    if left_out.is_empty() {
        let ty = named.field(field)?.ty;
        return Ok(CellType { left_out, ty });
    }
    let value = cx.signature().some_value().ok_or(CoreError::BadId)?;
    let mut binders = Vec::with_capacity(left_out.len().saturating_add(1));
    for (place, at) in left_out.iter().copied().chain([own]).enumerate() {
        let entry = named.entries.get(at).ok_or(CoreError::Malformed)?;
        let under = Lvl(depth.0.saturating_add(count(place)));
        let ty = quote_at(cx, under, &entry.ty, QuoteMode::Folded, rec)?;
        // The field is the value of the some-type, under the name every
        // some-type has for it.
        let (name, written) = match at == own {
            true => (value, entry.written),
            false => (entry.name, Written::Ghost),
        };
        binders.push(Binder::new(name, ty, written, false));
    }
    let telescope = cx.store_mut().add_telescope(&binders);
    let term = cx
        .store_mut()
        .add(Term::TupleTy(telescope, None), Origin::CHECKER);
    let env = Env::identity(cx.region(), depth);
    let ty = eval_at(cx, &env, term, rec)?;
    Ok(CellType { left_out, ty })
}

// ---- the pieces of a cut -----------------------------------------------------------

/// What a cut gives for one field that is not erased.
enum Piece<'r> {
    /// The access to the cell of a field in the program: the type of the
    /// cell, its address, and what it holds, `None` for `.Uninitialized`: the
    /// value of each entry the type leaves out, and then of the field.
    Cell {
        field: usize,
        name: Name,
        ty: Value<'r>,
        at: Value<'r>,
        holds: Option<Vec<Value<'r>>>,
        /// How many entries the type of the cell leaves out.
        left_out: usize,
    },
    /// A token the content holds: its type, its value in that content, and
    /// its value in the content that states the record, where it is full.
    Token {
        field: usize,
        name: Name,
        ty: Value<'r>,
        value: Value<'r>,
        stated: Option<Value<'r>>,
    },
}

/// Where a judgment stands.
struct At<'a, 'r> {
    cx: &'a mut Cx<'r>,
    levels: &'a mut LevelGraph,
    locals: &'a mut Locals<'r>,
    names: Names,
    rec: u32,
}

impl<'r> At<'_, 'r> {
    fn depth(&self) -> Lvl {
        self.locals.depth()
    }

    fn type_of(&mut self, term: TermId) -> Result<Value<'r>, CoreError> {
        type_of_at(self.cx, self.levels, self.locals, term, self.rec)
    }

    fn value(&mut self, term: TermId) -> Result<Value<'r>, CoreError> {
        let env = *self.locals.env();
        eval_at(self.cx, &env, term, self.rec)
    }

    fn same(&mut self, one: &Value<'r>, other: &Value<'r>) -> Result<bool, CoreError> {
        let depth = self.depth();
        same(self.cx, self.levels, depth, one, other, self.rec)
    }

    fn is_whole(&mut self, part: &Value<'r>) -> Result<bool, CoreError> {
        self.same(part, &whole(self.cx)?)
    }

    /// The class of a type that stands where the judgment does.
    fn class(&self, ty: &Value<'r>) -> Result<Class4, CoreError> {
        let depth = self.depth();
        let lookup = |level: Lvl| self.locals.ty(level).cloned();
        class_of(self.cx, class::Locals::Lookup(depth, &lookup), ty)
    }

    /// The address of a field of the record at `at`, or of the constructor
    /// `arm` in the cell there.
    fn field_at(
        region: &'r Region,
        at: &Value<'r>,
        arm: Option<CtorId>,
        field: usize,
        name: Name,
    ) -> Value<'r> {
        match arm {
            Some(ctor) => form_value(region, FormValue::Arm(*at, ctor, count(field))),
            None => form_value(region, FormValue::Field(*at, count(field), name)),
        }
    }

    /// A value written out as a type names it (`lang.md` 2.10): an array
    /// written as a list of its values is the list of the contents of its
    /// cells, every one full, `contents` of those values. The rule reaches
    /// into the fields in the program of a record and of a tuple written
    /// out, and into the elements of a list written out, at any depth. A
    /// list of contents, a name, and any value not written out stand as
    /// they are.
    fn named(
        &mut self,
        ty: &Value<'r>,
        value: Value<'r>,
        rec: u32,
    ) -> Result<Value<'r>, CoreError> {
        if rec >= MAX_DEPTH {
            return Err(CoreError::TooDeep);
        }
        let next = rec.saturating_add(1);
        let builtins = *self.cx.signature().builtins();
        match force_at(self.cx, *ty, next)? {
            Value::Array(parts) => {
                let items = force_at(self.cx, value, next)?;
                let of = match &items {
                    Value::Ctor(id, args, ..)
                        if Some(*id) == builtins.ctor(Known::PreludeListPrepend)
                            || Some(*id) == builtins.ctor(Known::PreludeListNil) =>
                    {
                        args.first().cloned()
                    }
                    _ => None,
                };
                let of_contents = match of.map(|of| force_at(self.cx, of, next)).transpose()? {
                    Some(Value::TypeCon(id, ..)) => {
                        Some(id) == builtins.type_con(Known::PreludeContent)
                    }
                    Some(_) => false,
                    None => true,
                };
                if of_contents {
                    return Ok(value);
                }
                let elem = parts.0;
                let items = self.named_items(&elem, items, next)?;
                let contents = builtins
                    .global(Known::PreludeContents)
                    .ok_or(CoreError::BadId)?;
                applied(self.cx, contents, vec![elem, items], next)
            }
            Value::TypeCon(id, args, levels) => {
                let Value::Ctor(ctor, values, ..) = force_at(self.cx, value, next)? else {
                    return Ok(value);
                };
                let decl = self.cx.signature().type_con(id).ok_or(CoreError::BadId)?;
                let params = self.cx.store().telescope_len(decl.own_params) as usize;
                let fields = self
                    .cx
                    .signature()
                    .ctor(ctor)
                    .and_then(|decl| self.cx.store().telescope(decl.own_fields))
                    .ok_or(CoreError::BadId)?
                    .to_vec();
                let (Some(given), Some(written)) = (args.get(..params), values.get(params..))
                else {
                    return Ok(value);
                };
                if written.len() != fields.len() {
                    return Ok(value);
                }
                let mut env = crate::eval::former_env(self.cx, id, levels)
                    .extend(self.cx.region(), given.iter().cloned());
                let mut made: Vec<Value> = values.get(..params).unwrap_or_default().to_vec();
                for (binder, field) in fields.iter().zip(written) {
                    let field_ty = eval_at(self.cx, &env, binder.ty, next)?;
                    made.push(self.named_field(binder.written, &field_ty, field, next)?);
                    env = env.push(self.cx.region(), *field);
                }
                Ok(crate::make::ctor_value(
                    self.cx,
                    ctor,
                    self.cx.region().run(made),
                ))
            }
            Value::TupleTy(closure, _) => {
                let Value::Tuple(written_ty, fields) = force_at(self.cx, value, next)? else {
                    return Ok(value);
                };
                let opened = crate::eval::open_telescope(self.cx, &closure, &fields, next)?;
                let mut made = Vec::with_capacity(fields.len());
                for (binder, field) in opened.iter().zip(fields.iter()) {
                    made.push(self.named_field(binder.written, &binder.ty, field, next)?);
                }
                Ok(Value::Tuple(written_ty, self.cx.region().run(made)))
            }
            _ => Ok(value),
        }
    }

    /// A field of a value written out, named at its type where it is in the
    /// program: an erased field is no value the program has.
    fn named_field(
        &mut self,
        written: Written,
        ty: &Value<'r>,
        field: &Value<'r>,
        rec: u32,
    ) -> Result<Value<'r>, CoreError> {
        if written == Written::Ghost || self.class(ty)? == Class4::Zero {
            return Ok(*field);
        }
        self.named(ty, *field, rec)
    }

    /// The elements of a list written out, each named at `elem`. A list
    /// whose end is not written out stands as it is.
    fn named_items(
        &mut self,
        elem: &Value<'r>,
        items: Value<'r>,
        rec: u32,
    ) -> Result<Value<'r>, CoreError> {
        let builtins = *self.cx.signature().builtins();
        let (Some(cons), Some(nil)) = (
            builtins.ctor(Known::PreludeListPrepend),
            builtins.ctor(Known::PreludeListNil),
        ) else {
            return Ok(items);
        };
        let mut read = Vec::new();
        let mut rest = items;
        let end = loop {
            if read.len() >= MAX_DEPTH as usize {
                return Ok(items);
            }
            match force_at(self.cx, rest, rec)? {
                Value::Ctor(id, args, ..) if id == cons => {
                    let [of, head, tail] = args.as_ref() else {
                        return Ok(items);
                    };
                    read.push((*of, *head));
                    rest = *tail;
                }
                end @ Value::Ctor(id, ..) if id == nil => break end,
                _ => return Ok(items),
            }
        };
        let mut list = end;
        for (of, head) in read.into_iter().rev() {
            let head = self.named(elem, head, rec)?;
            list =
                crate::make::ctor_value(self.cx, cons, self.cx.region().run(vec![of, head, list]));
        }
        Ok(list)
    }

    /// `.Uninitialized` or `.Initialized(value)` at the type of a cell.
    fn content(&self, ty: &Value<'r>, value: Option<&Value<'r>>) -> Value<'r> {
        match value {
            Some(value) => crate::make::ctor_value(
                self.cx,
                self.names.init,
                self.cx.region().run(vec![*ty, *value]),
            ),
            None => {
                crate::make::ctor_value(self.cx, self.names.uninit, self.cx.region().run(vec![*ty]))
            }
        }
    }

    /// What the cut of an access to a record gives for each field that is
    /// not erased, in order.
    ///
    /// `stated` is the content that states the erased entries of the record:
    /// the content of the access for a cut, the content of the shell for a
    /// mend. Where it is `.Initialized`, the cell of a field whose type names erased
    /// entries only is of its type at the values `stated` has there, as the
    /// address of that field is (`lang.md` 2.10). Otherwise those entries
    /// are left out and the cell is of a some-type.
    fn pieces(
        &mut self,
        whole: &Token<'r>,
        (stated, kept): (&Value<'r>, Option<CtorId>),
    ) -> Result<Result<Vec<Piece<'r>>, Refused>, CoreError> {
        let depth = self.depth();
        // A cell of a type of several constructors is the record of the one
        // `stated` holds, or of the one the shell keeps (`lang.md` 2.10).
        let Some(arm) = arm_of(self.cx, &self.names, &whole.ty, (stated, kept), self.rec)? else {
            return Ok(Err(Refused::ContentNotKnown));
        };
        if let Some(ctor) = arm
            && !self.cx.sees(ctor)
        {
            return Ok(Err(Refused::NotVisible));
        }
        let fresh = record_of(self.cx, &whole.ty, Under::Fresh(depth), arm, self.rec)?
            .ok_or(CoreError::Malformed)?;
        let full = match held(self.cx, &self.names, &whole.content, self.rec)? {
            Held::Stuck => return Ok(Err(Refused::ContentNotKnown)),
            Held::Empty => None,
            Held::Full(value) => {
                // The content of a variant is of the constructor that is
                // cut: the shell keeps its tag (`lang.md` 2.10). Its fields
                // are read off that constructor, not projected from the
                // name it is written as.
                let value = match arm {
                    Some(ctor) => {
                        if !is_ctor(self.cx, &value, ctor, self.rec)? {
                            return Ok(Err(Refused::AnotherArm));
                        }
                        force_at(self.cx, value, self.rec)?
                    }
                    None => value,
                };
                Some(
                    record_of(self.cx, &whole.ty, Under::Value(&value), arm, self.rec)?
                        .ok_or(CoreError::Malformed)?,
                )
            }
        };
        let fixed = match held(self.cx, &self.names, stated, self.rec)? {
            Held::Full(value) => {
                let value = match arm {
                    Some(_) => force_at(self.cx, value, self.rec)?,
                    None => value,
                };
                Some(
                    record_of(self.cx, &whole.ty, Under::Value(&value), arm, self.rec)?
                        .ok_or(CoreError::Malformed)?,
                )
            }
            Held::Empty | Held::Stuck => None,
        };
        let classes = fresh.classes(self.cx, self.locals)?;
        // An entry is erased when the type leaves it out or its field is of
        // class `ghost`: the shell keeps it, at the value the content states.
        let erased = |at: usize| {
            at < fresh.params || classes.get(at.saturating_sub(fresh.params)) == Some(&Class::Zero)
        };
        let erased: Vec<bool> = (0..fresh.entries.len()).map(erased).collect();
        let at_one = self.is_whole(&whole.part)?;
        let mut pieces = Vec::new();
        for (field, class) in classes.into_iter().enumerate() {
            let name = fresh.field(field)?.name;
            match (class, &full) {
                (Class::One | Class::Many, _) => {
                    let cell = cell_of(self.cx, depth, &whole.ty, field, arm, self.rec)?;
                    let names_erased_only = !cell.left_out.is_empty()
                        && cell
                            .left_out
                            .iter()
                            .all(|at| erased.get(*at) == Some(&true));
                    if let (true, Some(fixed)) = (names_erased_only, &fixed) {
                        let holds = match &full {
                            Some(full) => Some(vec![full.field(field)?.value]),
                            None => None,
                        };
                        // The address is at the values the content states:
                        // its type names them (`lang.md` 2.10).
                        let mut values = Vec::with_capacity(cell.left_out.len());
                        for at in &cell.left_out {
                            values.push(fixed.entries.get(*at).ok_or(CoreError::Malformed)?.value);
                        }
                        let bare = Self::field_at(self.cx.region(), &whole.at, arm, field, name);
                        let values = self.cx.region().run(values);
                        pieces.push(Piece::Cell {
                            field,
                            name,
                            ty: fixed.field(field)?.ty,
                            at: form_value(self.cx.region(), FormValue::At(bare, values)),
                            holds,
                            left_out: 0,
                        });
                        continue;
                    }
                    let holds = match &full {
                        Some(full) => {
                            let own = full.params.saturating_add(field);
                            let mut parts = Vec::with_capacity(cell.left_out.len() + 1);
                            for at in cell.left_out.iter().copied().chain([own]) {
                                let entry = full.entries.get(at).ok_or(CoreError::Malformed)?;
                                parts.push(entry.value);
                            }
                            Some(parts)
                        }
                        None => None,
                    };
                    pieces.push(Piece::Cell {
                        field,
                        name,
                        ty: cell.ty,
                        at: Self::field_at(self.cx.region(), &whole.at, arm, field, name),
                        holds,
                        left_out: cell.left_out.len(),
                    });
                }
                // An empty cell holds no token, and an erased field is kept
                // by the shell.
                (Class::Tracked, Some(full)) => {
                    let ty = full.field(field)?.ty;
                    let value = full.field(field)?.value;
                    let stated = match &fixed {
                        Some(fixed) => Some(fixed.field(field)?.value),
                        None => None,
                    };
                    let ty = match at_one {
                        true => ty,
                        false => match self.scaled(&ty, &whole.part)? {
                            Some(scaled) => scaled,
                            None => {
                                return Ok(Err(Refused::HoldsNoPart(count(field))));
                            }
                        },
                    };
                    pieces.push(Piece::Token {
                        field,
                        name,
                        ty,
                        value,
                        stated,
                    });
                }
                _ => {}
            }
        }
        Ok(Ok(pieces))
    }

    /// A token with a part, an `Access`, an `Allocation`, a `Device`, a `Stake`
    /// or a `Seen`, at its part scaled by the part of the cell that holds it
    /// (`lang.md` 2.10). `None` for a token of any other type: it has no
    /// part.
    fn scaled(
        &mut self,
        ty: &Value<'r>,
        outer: &Value<'r>,
    ) -> Result<Option<Value<'r>>, CoreError> {
        let builtins = *self.cx.signature().builtins();
        let part_of = builtins
            .global(Known::MemoryPartProduct)
            .ok_or(CoreError::BadId)?;
        // Each former with the number of its arguments.
        let parted = [
            (Some(Former::Global(self.names.access)), 4),
            (
                builtins.global(Known::MemoryAllocation).map(Former::Global),
                4,
            ),
            (builtins.type_con(Known::DeviceDevice).map(Former::Type), 3),
            (
                builtins.global(Known::InvariantStake).map(Former::Global),
                2,
            ),
            (builtins.global(Known::AtomicSeen).map(Former::Global), 3),
        ];
        for (former, arity) in parted {
            let Some(former) = former else {
                continue;
            };
            let Some(args) = arguments(self.cx, ty, former, arity, self.rec)? else {
                continue;
            };
            let mut args = args.to_vec();
            // The part is the last argument of each.
            let Some(inner) = args.pop() else {
                continue;
            };
            // The product of two literals is a literal (`lang.md` 2.10).
            let scaled = applied(self.cx, part_of, vec![*outer, inner], self.rec)?;
            args.push(crate::part::computed(self.cx, scaled, self.rec)?);
            return applied(self.cx, former, args, self.rec).map(Some);
        }
        // The token of an allocator has a part too, its last argument: the
        // record's `split` and `join` are its moves (`lang.md` 4.7).
        let lookup = |level: Lvl| self.locals.ty(level).cloned();
        if let Some((head, mut args)) = allocator_token(self.cx, &lookup, ty, self.rec)? {
            let Some(inner) = args.pop() else {
                return Ok(None);
            };
            let scaled = applied(self.cx, part_of, vec![*outer, inner], self.rec)?;
            args.push(crate::part::computed(self.cx, scaled, self.rec)?);
            return Ok(Some(head.with_args(self.cx.region(), args)));
        }
        Ok(None)
    }

    /// The type of what a cut gives for one field.
    fn piece_type(&self, piece: &Piece<'r>, part: &Value<'r>) -> Result<Value<'r>, CoreError> {
        match piece {
            Piece::Token { ty, .. } => Ok(*ty),
            Piece::Cell { ty, at, holds, .. } => {
                // The cell holds one value, or the tuple of what its type
                // leaves out and of the field.
                let held = holds.as_ref().map(|parts| match parts.as_slice() {
                    [only] => *only,
                    _ => Value::Tuple(
                        Lazy::ready(self.cx.region(), *ty),
                        self.cx.region().run(parts.clone()),
                    ),
                });
                Token {
                    ty: *ty,
                    at: *at,
                    content: self.content(ty, held.as_ref()),
                    part: *part,
                    taken: None,
                    kept: None,
                }
                .ty(self.cx, self.names.access, self.rec)
            }
        }
    }

    /// A tuple type of tokens whose types do not mention each other. Each
    /// type is a value the closure holds, and each binder names the one
    /// that stands for it. A field whose type is a token already writes no
    /// mark: `tracked` there would change nothing (`lang.md` 1.2). One of
    /// any other class is held `tracked`, and says so.
    fn tokens(&mut self, fields: Vec<(Name, Value<'r>)>) -> Result<Value<'r>, CoreError> {
        let last = count(fields.len()).saturating_sub(1);
        let add = |cx: &mut Cx<'r>, term| cx.store_mut().add(term, Origin::CHECKER);
        // Under the binders before it, the type of binder `i` is the value
        // `i` places past the first, which is always this index.
        let ty = add(self.cx, Term::Var(Ix(last)));
        let mut binders: Vec<Binder> = Vec::with_capacity(fields.len());
        for (name, field) in &fields {
            let written = match self.class(field)? {
                Class4::Tracked => Written::None,
                _ => Written::Tracked,
            };
            binders.push(Binder::new(*name, ty, written, false));
        }
        let telescope = self.cx.store_mut().add_telescope(&binders);
        let body = add(self.cx, Term::TupleTy(telescope, None));
        let env = Env::empty().extend(self.cx.region(), fields.into_iter().map(|(_, ty)| ty));
        Ok(Value::TupleTy(
            Closure {
                env,
                telescope,
                body,
            },
            None,
        ))
    }

    // ---- the rules ------------------------------------------------------------------

    /// `Cell(T)`: the address of a new cell of `T`, the whole access to
    /// it, empty, and its frame mark.
    fn cell(&mut self, ty: TermId) -> Result<Judged<'r>, CoreError> {
        let sort = self.type_of(ty)?;
        if !matches!(force_at(self.cx, sort, self.rec)?, Value::Sort(..)) {
            return Err(CoreError::Malformed);
        }
        let ty = self.value(ty)?;
        if !fits(self.class(&ty)?, SortClass::One) {
            return Ok(Err(Refused::NotInProgram));
        }
        let add = |cx: &mut Cx<'r>, term| cx.store_mut().add(term, Origin::CHECKER);
        let call = |cx: &mut Cx<'r>, head, args: &[TermId]| {
            let head = cx.store_mut().add(head, Origin::CHECKER);
            let args = cx.store_mut().add_terms(args);
            cx.store_mut().add(Term::App(head, args), Origin::CHECKER)
        };
        // The binders stand under the type of the cell, which the closure
        // holds: `at: Pointer(T)`, then `access: Access(T, at, .Uninitialized, 1)`,
        // then `frame: Frame(at)`.
        let cell = add(self.cx, Term::Var(Ix(0)));
        let at_ty = {
            let made = crate::make::global(self.cx, self.names.ref_type);
            call(self.cx, made, &[cell])
        };
        let (cell, at) = (
            add(self.cx, Term::Var(Ix(1))),
            add(self.cx, Term::Var(Ix(0))),
        );
        let empty = {
            let made = crate::make::ctor(self.cx, self.names.uninit);
            call(self.cx, made, &[cell])
        };
        let builtins = *self.cx.signature().builtins();
        let one = 1u32.into();
        let one = crate::part::literal(self.cx.store_mut(), &builtins, &one, &one, Origin::CHECKER)
            .ok_or(CoreError::BadId)?;
        let access = crate::make::global(self.cx, self.names.access);
        let access_ty = call(self.cx, access, &[cell, at, empty, one]);
        let at = add(self.cx, Term::Var(Ix(1)));
        let frame_ty = self.cx.store_mut().add_form(Form::Frame(at));
        let frame_ty = add(self.cx, Term::Form(frame_ty));
        let binders = [
            Binder::new(NO_NAME, at_ty, Written::None, false),
            // An `Access` and a frame mark are tokens by their types, so
            // neither writes a mark (`lang.md` 1.2).
            Binder::new(NO_NAME, access_ty, Written::None, false),
            Binder::new(NO_NAME, frame_ty, Written::None, false),
        ];
        let telescope = self.cx.store_mut().add_telescope(&binders);
        let body = add(self.cx, Term::TupleTy(telescope, None));
        Ok(Ok(Value::TupleTy(
            Closure {
                env: Env::empty().push(self.cx.region(), ty),
                telescope,
                body,
            },
            None,
        )))
    }

    /// `Frame(at)`, a type: the frame mark of the cell at an address.
    fn frame(&mut self, at: TermId) -> Result<Judged<'r>, CoreError> {
        let ty = self.type_of(at)?;
        if pointee(self.cx, &ty, self.rec)?.is_none() {
            return Err(CoreError::Malformed);
        }
        Ok(Ok(Value::Sort(self.levels.fresh(), SortClass::Any)))
    }

    /// `End(frame, access)`: the frame mark of the cell the access is to,
    /// and the whole access, whose content may die.
    fn end(&mut self, frame: TermId, access: TermId) -> Result<Judged<'r>, CoreError> {
        let mark = self.type_of(frame)?;
        let Value::Rigid(Head::Form(form), spine) = force_at(self.cx, mark, self.rec)? else {
            return Err(CoreError::Malformed);
        };
        let FormValue::Frame(marked) = &*form else {
            return Err(CoreError::Malformed);
        };
        let found = self.type_of(access)?;
        let found = token(self.cx, &found, self.names.access, self.rec)?;
        if !spine.is_empty() || !self.same(marked, &found.at)? {
            return Err(CoreError::Malformed);
        }
        if !self.is_whole(&found.part)? {
            return Ok(Err(Refused::NotWhole));
        }
        let empty = matches!(
            held(self.cx, &self.names, &found.content, self.rec)?,
            Held::Empty
        );
        if !empty && self.class(&found.ty)? != Class4::Many {
            return Ok(Err(Refused::CannotDie));
        }
        let unit = self
            .cx
            .signature()
            .builtins()
            .type_con(Known::PreludeUnit)
            .ok_or(CoreError::BadId)?;
        Ok(Ok(crate::make::type_con_value(
            self.cx,
            unit,
            self.cx.region().run(Vec::new()),
        )))
    }

    /// `Field(at, i)`: the address of the cell of a field in the program.
    fn field(&mut self, at: TermId, field: u32) -> Result<Judged<'r>, CoreError> {
        let ty = self.type_of(at)?;
        let pointed = pointee(self.cx, &ty, self.rec)?.ok_or(CoreError::Malformed)?;
        self.field_of(&pointed, None, field)
    }

    /// `Arm(at, ctor, i)`: the address of the cell of a field in the
    /// program of the constructor `ctor`, in a cell of a type of several
    /// constructors (`lang.md` 2.10). The address names the field whatever
    /// the cell holds: only an access cut at that constructor is at it.
    fn arm(&mut self, at: TermId, ctor: CtorId, field: u32) -> Result<Judged<'r>, CoreError> {
        let ty = self.type_of(at)?;
        let pointed = pointee(self.cx, &ty, self.rec)?.ok_or(CoreError::Malformed)?;
        self.field_of(&pointed, Some(ctor), field)
    }

    /// The type of the address of a field in the program of the record a
    /// cell of `pointed` holds, of the constructor `arm` where it is a type
    /// of several.
    fn field_of(
        &mut self,
        pointed: &Value<'r>,
        arm: Option<CtorId>,
        field: u32,
    ) -> Result<Judged<'r>, CoreError> {
        let depth = self.depth();
        let record = record_of(self.cx, pointed, Under::Fresh(depth), arm, self.rec)?
            .ok_or(CoreError::Malformed)?;
        let classes = record.classes(self.cx, self.locals)?;
        let class = classes.get(field as usize).ok_or(CoreError::Malformed)?;
        if !class.in_program() {
            return Ok(Err(Refused::NoCell(field)));
        }
        let cell = cell_of(self.cx, depth, pointed, field as usize, arm, self.rec)?;
        ref_of(self.cx, cell.ty, self.rec).map(Ok)
    }

    /// `View(place, access)` (`lang.md` 2.10, 3.4): the address of a cell of
    /// a some-type, at the parameters its content packs. The access, or the
    /// shell of its cut, is at that address and states `.Initialized(value)`; or it
    /// is an access at the full type, which `Empty` gave, and the address is
    /// at that type. The type is a `Pointer` of the
    /// type of `value.self`, which names `value`'s erased fields where the
    /// some-type left them out. With no such access the address stays one of
    /// the some-type, as 2.3 has it.
    /// `Outer(at, field, proof)`: the address of the record whose field is
    /// at `at` (`lang.md` 2.10). `field` is the address of a field of a
    /// record, written as the form `Field` or `Arm`, of the type of `at`,
    /// and `proof` says `at` is it. It is a `Pointer` of the record.
    fn outer(
        &mut self,
        place: TermId,
        field: TermId,
        proof: TermId,
    ) -> Result<Judged<'r>, CoreError> {
        let place_ty = self.type_of(place)?;
        let field_ty = self.type_of(field)?;
        if !self.same(&place_ty, &field_ty)? {
            return Err(CoreError::Malformed);
        }
        let record = match self.cx.store().term(field) {
            Some(Term::Form(id)) => match self.cx.store().form(id) {
                Some(Form::Field(record, ..) | Form::Arm(record, ..)) => record,
                _ => return Err(CoreError::Malformed),
            },
            _ => return Err(CoreError::Malformed),
        };
        let record_ty = self.type_of(record)?;
        let equal = self
            .cx
            .signature()
            .builtins()
            .type_con(Known::PreludeEqual)
            .ok_or(CoreError::BadId)?;
        let sides = vec![place_ty, self.value(place)?, self.value(field)?];
        let claim = crate::make::type_con_value(self.cx, equal, self.cx.region().run(sides));
        if !typed_against(self.cx, self.levels, self.locals, proof, &claim, self.rec)? {
            return Err(CoreError::Malformed);
        }
        Ok(Ok(record_ty))
    }

    fn view(&mut self, place: TermId, access: TermId) -> Result<Judged<'r>, CoreError> {
        let ty = self.type_of(place)?;
        let pointed = pointee(self.cx, &ty, self.rec)?.ok_or(CoreError::Malformed)?;
        let pointed = force_at(self.cx, pointed, self.rec)?;
        let Value::TupleTy(closure, None) = &pointed else {
            return Err(CoreError::Malformed);
        };
        let binders = self
            .cx
            .store()
            .telescope(closure.telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let value_name = self.cx.signature().some_value();
        let Some((last, left)) = binders.split_last() else {
            return Err(CoreError::Malformed);
        };
        let some = Some(last.name) == value_name
            && left.iter().all(|binder| binder.written == Written::Ghost);
        if !some {
            return Err(CoreError::Malformed);
        }
        // The access to the cell, or the shell its cut left, which keeps the
        // erased fields at the content the cell had (`lang.md` 2.10).
        let found = self.type_of(access)?;
        let held_token = match token(self.cx, &found, self.names.access, self.rec) {
            Ok(whole) => whole,
            Err(_) => token(self.cx, &found, self.names.shell, self.rec)?,
        };
        let address = self.value(place)?;
        if !self.same(&held_token.at, &address)? {
            return Err(CoreError::Malformed);
        }
        // A token at the full type, which an empty cell was taken to, says
        // which type the cell has: the address is at that one.
        if !self.same(&held_token.ty, &pointed)? {
            return ref_of(self.cx, held_token.ty, self.rec).map(Ok);
        }
        let Held::Full(value) = held(self.cx, &self.names, &held_token.content, self.rec)? else {
            return Err(CoreError::Malformed);
        };
        let number = u32::try_from(left.len()).map_err(|_| CoreError::Malformed)?;
        let (_, inner) =
            crate::check::typing::field_type_at(self.cx, &value, &pointed, number, self.rec)?;
        ref_of(self.cx, inner, self.rec).map(Ok)
    }

    /// `At(place, values)` (`lang.md` 2.10): the address of a cell of a
    /// some-type at its full type, at `values`, the values of the parameters
    /// it leaves out, each checked against the type of its parameter. Its
    /// type is a `Pointer` of the type of the value at them.
    fn at(&mut self, place: TermId, values: &[TermId]) -> Result<Judged<'r>, CoreError> {
        let ty = self.type_of(place)?;
        let pointed = pointee(self.cx, &ty, self.rec)?.ok_or(CoreError::Malformed)?;
        let Value::TupleTy(closure, None) = force_at(self.cx, pointed, self.rec)? else {
            return Err(CoreError::Malformed);
        };
        let binders = self
            .cx
            .store()
            .telescope(closure.telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let Some((last, left)) = binders.split_last() else {
            return Err(CoreError::Malformed);
        };
        if !is_some_type(self.cx, &binders) || left.len() != values.len() {
            return Err(CoreError::Malformed);
        }
        let mut env = closure.env;
        for (binder, term) in left.iter().zip(values) {
            let ty = eval_at(self.cx, &env, binder.ty, self.rec)?;
            if !typed_against(self.cx, self.levels, self.locals, *term, &ty, self.rec)? {
                return Err(CoreError::Malformed);
            }
            let value = self.value(*term)?;
            env = env.push(self.cx.region(), value);
        }
        let full = eval_at(self.cx, &env, last.ty, self.rec)?;
        ref_of(self.cx, full, self.rec).map(Ok)
    }

    /// `Empty(access, some, params)` (`lang.md` 2.10): an empty cell of the
    /// some-type `some` is an empty cell of its full type at `params`, the
    /// values of the parameters it leaves out, and back; a full cell is one
    /// at the values its content packs. The access is at one of the two
    /// types; the access at the other is at the same address and part. An
    /// empty cell says `.Uninitialized` of that type. A full cell of the some-type,
    /// whose content packs `params` and then a value, says `.Initialized` of that
    /// value at the full type; a full cell of the full type says `.Initialized` of
    /// `params` and its value at the some-type. Each value is checked against
    /// the type of its parameter.
    fn empty(&mut self, access: TermId, parts: &[TermId]) -> Result<Judged<'r>, CoreError> {
        let [some, params @ ..] = parts else {
            return Err(CoreError::Malformed);
        };
        let found = self.type_of(access)?;
        let given = token(self.cx, &found, self.names.access, self.rec)?;
        let held = held(self.cx, &self.names, &given.content, self.rec)?;
        if matches!(held, Held::Stuck) {
            return Err(CoreError::Malformed);
        }
        let some_ty = self.value(*some)?;
        let Value::TupleTy(closure, None) = force_at(self.cx, some_ty, self.rec)? else {
            return Err(CoreError::Malformed);
        };
        let binders = self
            .cx
            .store()
            .telescope(closure.telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let Some((last, left)) = binders.split_last() else {
            return Err(CoreError::Malformed);
        };
        if !is_some_type(self.cx, &binders) || left.len() != params.len() {
            return Err(CoreError::Malformed);
        }
        let mut env = closure.env;
        let mut values = Vec::with_capacity(params.len());
        for (binder, param) in left.iter().zip(params) {
            let ty = eval_at(self.cx, &env, binder.ty, self.rec)?;
            if !typed_against(self.cx, self.levels, self.locals, *param, &ty, self.rec)? {
                return Err(CoreError::Malformed);
            }
            let value = self.value(*param)?;
            env = env.push(self.cx.region(), value);
            values.push(value);
        }
        let full = eval_at(self.cx, &env, last.ty, self.rec)?;
        let given_values = values.clone();
        let to_full = if self.same(&given.ty, &some_ty)? {
            true
        } else if self.same(&given.ty, &full)? {
            false
        } else {
            return Err(CoreError::Malformed);
        };
        let other = match to_full {
            true => full,
            false => some_ty,
        };
        let content = match held {
            Held::Full(packed) if to_full => {
                // A full cell is taken only at the parameters its content
                // packs, and its value is of the full type there.
                for (number, (binder, value)) in left.iter().zip(&values).enumerate() {
                    let field = u32::try_from(number).map_err(|_| CoreError::TooDeep)?;
                    let packs = project_at(self.cx, packed, field, binder.name, self.rec)?;
                    if !self.same(&packs, value)? {
                        return Err(CoreError::Malformed);
                    }
                }
                let field = u32::try_from(left.len()).map_err(|_| CoreError::TooDeep)?;
                let value = project_at(self.cx, packed, field, last.name, self.rec)?;
                self.content(&other, Some(&value))
            }
            Held::Full(value) => {
                values.push(value);
                let packed = Value::Tuple(
                    Lazy::ready(self.cx.region(), other),
                    self.cx.region().run(values),
                );
                self.content(&other, Some(&packed))
            }
            Held::Empty | Held::Stuck => self.content(&other, None),
        };
        // At the full type the address is at the values given; back at the
        // some-type it is the address itself (`lang.md` 2.10).
        let place = match given.at {
            Value::Rigid(Head::Form(form), _) if let FormValue::At(place, _) = *form => place,
            other => other,
        };
        let at = match to_full {
            true => {
                let values = self.cx.region().run(given_values);
                form_value(self.cx.region(), FormValue::At(place, values))
            }
            false => place,
        };
        Token {
            ty: other,
            content,
            at,
            ..given
        }
        .ty(self.cx, self.names.access, self.rec)
        .map(Ok)
    }

    /// Whether the definition being checked sees the constructor of the
    /// record a cell of this type holds (`lang.md` 2.9): a cell of no record
    /// has nothing to see.
    fn sees_record(&self, ty: &Value<'r>) -> Result<bool, CoreError> {
        Ok(match record_ctor(self.cx, ty, self.rec)? {
            Some(ctor) => self.cx.sees(ctor),
            None => true,
        })
    }

    /// `Cut(access)`: the shell, and what the access gives for each field.
    fn cut(&mut self, access: TermId) -> Result<Judged<'r>, CoreError> {
        let found = self.type_of(access)?;
        if let Some((ty, at, part)) = self.device(&found)? {
            if !self.sees_record(&ty)? {
                return Ok(Err(Refused::NotVisible));
            }
            let fields = self.device_pieces(&ty, &at, &part)?;
            let fields = fields.into_iter().map(|(_, name, ty)| (name, ty)).collect();
            return self.tokens(fields).map(Ok);
        }
        let whole = token(self.cx, &found, self.names.access, self.rec)?;
        if !self.sees_record(&whole.ty)? {
            return Ok(Err(Refused::NotVisible));
        }
        let pieces = match self.pieces(&whole, (&whole.content, None))? {
            Ok(pieces) => pieces,
            Err(refused) => return Ok(Err(refused)),
        };
        let mut fields = Vec::with_capacity(pieces.len());
        for piece in &pieces {
            let (Piece::Cell { name, .. } | Piece::Token { name, .. }) = piece;
            let token = matches!(piece, Piece::Token { .. });
            fields.push((*name, self.piece_type(piece, &whole.part)?, token));
        }
        self.cut_tuple(fields, &whole, None).map(Ok)
    }

    /// `Begin(at, access, ctor)`: the cut of the empty cell at `at` at the
    /// constructor `ctor` (`lang.md` 2.10). The access is whole and empty,
    /// at that address; `ctor` is a constructor of the type of the cell, seen
    /// here. It gives an empty access to the cell of each field of `ctor` in
    /// the program, and the shell, which keeps `ctor`.
    fn begin(
        &mut self,
        place: TermId,
        access: TermId,
        ctor: CtorId,
    ) -> Result<Judged<'r>, CoreError> {
        let found = self.type_of(access)?;
        let whole = token(self.cx, &found, self.names.access, self.rec)?;
        let at = self.value(place)?;
        if !self.same(&at, &whole.at)? {
            return Err(CoreError::Malformed);
        }
        if !matches!(
            held(self.cx, &self.names, &whole.content, self.rec)?,
            Held::Empty
        ) {
            return Err(CoreError::Malformed);
        }
        if !self.is_whole(&whole.part)? {
            return Ok(Err(Refused::NotWhole));
        }
        let Value::TypeCon(type_con, ..) = force_at(self.cx, whole.ty, self.rec)? else {
            return Err(CoreError::Malformed);
        };
        let decl = self
            .cx
            .signature()
            .type_con(type_con)
            .ok_or(CoreError::BadId)?;
        if !decl.ctors.contains(&ctor) {
            return Err(CoreError::Malformed);
        }
        if !self.cx.sees(ctor) {
            return Ok(Err(Refused::NotVisible));
        }
        // A record keeps no constructor: its one is the type's.
        let kept = match variant(self.cx, &whole.ty, self.rec)? {
            true => Some(ctor),
            false => None,
        };
        let pieces = match self.pieces(&whole, (&whole.content, kept))? {
            Ok(pieces) => pieces,
            Err(refused) => return Ok(Err(refused)),
        };
        let mut fields = Vec::with_capacity(pieces.len());
        for piece in &pieces {
            let (Piece::Cell { name, .. } | Piece::Token { name, .. }) = piece;
            let token = matches!(piece, Piece::Token { .. });
            fields.push((*name, self.piece_type(piece, &whole.part)?, token));
        }
        self.cut_tuple(fields, &whole, kept).map(Ok)
    }

    /// The constructor a shell keeps beside an empty content, read off its
    /// `kept` (`lang.md` 2.10).
    fn kept_of(&self, shell: &Token<'r>) -> Result<Option<CtorId>, CoreError> {
        match &shell.kept {
            Some(kept) => kept_arm(self.cx, &shell.ty, kept, self.rec),
            None => Ok(None),
        }
    }

    /// The tuple a cut gives (`lang.md` 2.10): what it gives for each field,
    /// in order, then the shell, whose `taken` names the tokens among them
    /// by the binders that hold them, each with its type. No piece names
    /// another. The types are values the closure holds after the pieces'
    /// own: the type of each piece, then the four arguments the shell has
    /// of the access, then the empty `List` of `Piece`, then the `kept` of
    /// the shell, `.Some` of the number of `kept` or `.None`.
    fn cut_tuple(
        &mut self,
        fields: Vec<(Name, Value<'r>, bool)>,
        whole: &Token<'r>,
        kept: Option<CtorId>,
    ) -> Result<Value<'r>, CoreError> {
        let pieces = self.names.pieces.ok_or(CoreError::BadId)?;
        let k = fields.len();
        let mut held: Vec<Value> = fields.iter().map(|(_, ty, _)| *ty).collect();
        let piece =
            crate::make::type_con_value(self.cx, pieces.piece, self.cx.region().run(Vec::new()));
        held.extend([
            whole.ty,
            whole.at,
            whole.content,
            whole.part,
            crate::make::ctor_value(self.cx, pieces.nil, self.cx.region().run([piece])),
            kept_value(self.cx, &whole.ty, kept, self.rec)?,
        ]);
        let n = held.len();
        let add = |cx: &mut Cx<'r>, term| cx.store_mut().add(term, Origin::CHECKER);
        // Under the binders before it, the type of piece `i` is the value
        // `i` places past the first, which is always this index.
        let own = add(self.cx, Term::Var(Ix(count(n).saturating_sub(1))));
        let mut binders: Vec<Binder> = Vec::with_capacity(k + 1);
        for (name, field, _) in &fields {
            let written = match self.class(field)? {
                Class4::Tracked => Written::None,
                _ => Written::Tracked,
            };
            binders.push(Binder::new(*name, own, written, false));
        }
        // Under the `k` pieces, a value `p` of the closure and the piece `j`.
        let value_at = |p: usize| Ix(count(n + k).saturating_sub(1).saturating_sub(count(p)));
        let piece_at = |j: usize| Ix(count(k).saturating_sub(1).saturating_sub(count(j)));
        let mut named = Vec::new();
        for (j, (_, ty, token)) in fields.iter().enumerate() {
            // A token whose type is all there is of it needs no name.
            if *token && !self.whole_by_type(ty)? {
                named.push(j);
            }
        }
        // `.Prepend(.Piece(T, token), rest)` from the last token to the
        // first, on `.Nil`.
        let mut taken = add(self.cx, Term::Var(value_at(k + 4)));
        for j in named.into_iter().rev() {
            let ty = add(self.cx, Term::Var(value_at(j)));
            let made = add(self.cx, Term::Var(piece_at(j)));
            let one = {
                let made = crate::make::ctor(self.cx, pieces.one);
                add(self.cx, made)
            };
            let fields = self.cx.store_mut().add_terms(&[ty, made]);
            let head = add(self.cx, Term::App(one, fields));
            let elem = {
                let made = crate::make::type_con(self.cx, pieces.piece);
                add(self.cx, made)
            };
            let cons = {
                let made = crate::make::ctor(self.cx, pieces.cons);
                add(self.cx, made)
            };
            let args = self.cx.store_mut().add_terms(&[elem, head, taken]);
            taken = add(self.cx, Term::App(cons, args));
        }
        let mut args = Vec::with_capacity(6);
        for p in k..k + 4 {
            args.push(add(self.cx, Term::Var(value_at(p))));
        }
        args.push(taken);
        args.push(add(self.cx, Term::Var(value_at(k + 5))));
        let head = {
            let made = crate::make::global(self.cx, self.names.shell);
            add(self.cx, made)
        };
        let args = self.cx.store_mut().add_terms(&args);
        let shell = add(self.cx, Term::App(head, args));
        binders.push(Binder::new(NO_NAME, shell, Written::None, false));
        let telescope = self.cx.store_mut().add_telescope(&binders);
        let body = add(self.cx, Term::TupleTy(telescope, None));
        Ok(Value::TupleTy(
            Closure {
                env: Env::empty().extend(self.cx.region(), held),
                telescope,
                body,
            },
            None,
        ))
    }

    /// The tokens a shell names, in order; see [`shell_taken`].
    fn taken(&self, taken: Option<&Value<'r>>) -> Result<Option<Vec<Value<'r>>>, CoreError> {
        match taken {
            Some(taken) => shell_taken(self.cx, taken, self.rec),
            None => Ok(Some(Vec::new())),
        }
    }

    /// See [`whole_by_type`].
    fn whole_by_type(&self, ty: &Value<'r>) -> Result<bool, CoreError> {
        whole_by_type(self.cx, self.depth(), ty, self.rec)
    }

    /// `Mend(content, shell, fields)`: the access to the record, holding
    /// `content`.
    fn mend(&mut self, content: TermId, parts: &[TermId]) -> Result<Judged<'r>, CoreError> {
        // The mend of a `Device` is given the address of the record where
        // the mend of an access is given a content.
        let first = self.type_of(content)?;
        if let Some(ty) = pointee(self.cx, &first, self.rec)? {
            if !self.sees_record(&ty)? {
                return Ok(Err(Refused::NotVisible));
            }
            return self.mend_device(content, &ty, parts);
        }
        let [shell, fields @ ..] = parts else {
            return Err(CoreError::Malformed);
        };
        let found = self.type_of(*shell)?;
        let shell = token(self.cx, &found, self.names.shell, self.rec)?;
        if !self.sees_record(&shell.ty)? {
            return Ok(Err(Refused::NotVisible));
        }
        // The content is one of the cell the shell is of.
        let found = self.type_of(content)?;
        let held = crate::make::type_con_value(
            self.cx,
            self.names.content,
            self.cx.region().run(vec![shell.ty]),
        );
        if !self.same(&found, &held)? {
            return Err(CoreError::Malformed);
        }
        // The content is a value of that type, its erased fields included
        // (`lang.md` 2.10): a proof in it of another statement is no content
        // of the cell.
        if !typed_against(self.cx, self.levels, self.locals, content, &held, self.rec)? {
            return Err(CoreError::Malformed);
        }
        let whole = Token {
            content: self.value(content)?,
            ..shell.clone().access()
        };
        // The erased fields of a record are chosen again by its whole
        // access only: below part 1 the shell gives its content back.
        if !self.same(&whole.content, &shell.content)? && !self.is_whole(&shell.part)? {
            return Ok(Err(Refused::NotWhole));
        }
        let kept = self.kept_of(&shell)?;
        let pieces = match self.pieces(&whole, (&shell.content, kept))? {
            Ok(pieces) => pieces,
            Err(refused) => return Ok(Err(refused)),
        };
        if pieces.len() != fields.len() {
            return Err(CoreError::Malformed);
        }
        let named = self.taken(shell.taken.as_ref())?.unwrap_or_default();
        let mut tokens = named.iter();
        for (piece, given) in pieces.iter().zip(fields) {
            let found = self.type_of(*given)?;
            if let Some(refused) = self.fits(piece, &found, &whole.part)? {
                return Ok(Err(refused));
            }
            // A token holds what the content of the shell has there only
            // where it is the one the shell names; any other holds what it
            // is, and the content gives the field that token (`lang.md`
            // 2.10).
            if let Piece::Token {
                field,
                ty,
                value,
                stated,
                ..
            } = piece
            {
                let given = self.value(*given)?;
                let is_named = match self.whole_by_type(ty)? {
                    true => true,
                    false => match tokens.next() {
                        Some(token) => self.same(&given, token)?,
                        None => false,
                    },
                };
                let as_stated = match (is_named, stated) {
                    (true, Some(stated)) => self.same(value, stated)?,
                    _ => false,
                };
                if !as_stated && !self.same(value, &given)? {
                    return Ok(Err(Refused::AnotherToken(count(*field))));
                }
            }
        }
        whole.ty(self.cx, self.names.access, self.rec).map(Ok)
    }

    /// The type of the cell, the address and the part of a `Device`, or
    /// `None` for any other type.
    fn device(
        &mut self,
        ty: &Value<'r>,
    ) -> Result<Option<(Value<'r>, Value<'r>, Value<'r>)>, CoreError> {
        let Some(device) = self.cx.signature().builtins().type_con(Known::DeviceDevice) else {
            return Ok(None);
        };
        let Some(args) = arguments(self.cx, ty, device, 3, self.rec)? else {
            return Ok(None);
        };
        Ok(match args.as_ref() {
            [ty, at, part] => Some((*ty, *at, *part)),
            _ => None,
        })
    }

    /// What the cut of the `Device` of a record gives (`lang.md` 4.6): for
    /// each field in the program, in order, its number, its name and the
    /// `Device` of its cell, at the address of the field and at the same
    /// part. A `Device` has no content, so there is no shell and nothing
    /// for a field that is erased or a token. A record with no field in
    /// the program is not cut: its mend would make a `Device` from nothing.
    fn device_pieces(
        &mut self,
        ty: &Value<'r>,
        at: &Value<'r>,
        part: &Value<'r>,
    ) -> Result<Vec<(usize, Name, Value<'r>)>, CoreError> {
        let device = self
            .cx
            .signature()
            .builtins()
            .type_con(Known::DeviceDevice)
            .ok_or(CoreError::BadId)?;
        let depth = self.depth();
        let fresh = record_of(self.cx, ty, Under::Fresh(depth), None, self.rec)?
            .ok_or(CoreError::Malformed)?;
        let classes = fresh.classes(self.cx, self.locals)?;
        let mut pieces = Vec::new();
        for (field, class) in classes.into_iter().enumerate() {
            if !matches!(class, Class::One | Class::Many) {
                continue;
            }
            let name = fresh.field(field)?.name;
            let cell = cell_of(self.cx, depth, ty, field, None, self.rec)?;
            let args = vec![
                cell.ty,
                Self::field_at(self.cx.region(), at, None, field, name),
                *part,
            ];
            pieces.push((field, name, applied(self.cx, device, args, self.rec)?));
        }
        if pieces.is_empty() {
            return Err(CoreError::Malformed);
        }
        Ok(pieces)
    }

    /// `Mend(at, fields)` with `at` the address of a record of type `ty`:
    /// the `Device` of the record, at the part every field is given at.
    fn mend_device(
        &mut self,
        at: TermId,
        ty: &Value<'r>,
        fields: &[TermId],
    ) -> Result<Judged<'r>, CoreError> {
        let device = self
            .cx
            .signature()
            .builtins()
            .type_con(Known::DeviceDevice)
            .ok_or(CoreError::BadId)?;
        let at = self.value(at)?;
        let first = *fields.first().ok_or(CoreError::Malformed)?;
        let first = self.type_of(first)?;
        let (_, _, part) = self.device(&first)?.ok_or(CoreError::Malformed)?;
        let pieces = self.device_pieces(ty, &at, &part)?;
        if pieces.len() != fields.len() {
            return Err(CoreError::Malformed);
        }
        for ((field, _, wanted), given) in pieces.iter().zip(fields) {
            let found = self.type_of(*given)?;
            let (found_ty, found_at, found_part) =
                self.device(&found)?.ok_or(CoreError::Malformed)?;
            let (wanted_ty, wanted_at, _) = self.device(wanted)?.ok_or(CoreError::Malformed)?;
            if !self.same(&found_ty, &wanted_ty)? || !self.same(&found_at, &wanted_at)? {
                return Err(CoreError::Malformed);
            }
            if !self.same(&found_part, &part)? {
                return Ok(Err(Refused::AnotherPart(count(*field))));
            }
        }
        applied(self.cx, device, vec![*ty, at, part], self.rec).map(Ok)
    }

    /// Whether a token of type `found` is what the cut gives for a field,
    /// at that part. A field in the program is compared by its content,
    /// part by part: no conversion makes a tuple equal to a value that is
    /// no tuple, whatever its fields are.
    fn fits(
        &mut self,
        piece: &Piece<'r>,
        found: &Value<'r>,
        part: &Value<'r>,
    ) -> Result<Option<Refused>, CoreError> {
        let (field, ty, at, holds) = match piece {
            Piece::Token { field, ty, .. } => {
                return Ok(match self.same(found, ty)? {
                    true => None,
                    false => Some(Refused::AnotherToken(count(*field))),
                });
            }
            Piece::Cell {
                field,
                ty,
                at,
                holds,
                ..
            } => (*field, ty, at, holds),
        };
        let given = token(self.cx, found, self.names.access, self.rec)?;
        if !self.same(&given.ty, ty)? || !self.same(&given.at, at)? {
            return Err(CoreError::Malformed);
        }
        if !self.same(&given.part, part)? {
            return Ok(Some(Refused::AnotherPart(count(field))));
        }
        let differs = Some(Refused::AnotherContent(count(field)));
        let (wanted, has) = match (holds, held(self.cx, &self.names, &given.content, self.rec)?) {
            (None, Held::Empty) => return Ok(None),
            (Some(wanted), Held::Full(has)) => (wanted, has),
            _ => return Ok(differs),
        };
        // The cell holds one value, or the tuple of what its type leaves
        // out and of the field: each is compared with what the record has
        // there.
        if let [only] = wanted.as_slice() {
            return Ok(match self.same(&has, only)? {
                true => None,
                false => differs,
            });
        }
        for (place, wanted) in wanted.iter().enumerate() {
            let one = project_at(self.cx, has, count(place), NO_NAME, self.rec)?;
            if !self.same(&one, wanted)? {
                return Ok(differs);
            }
        }
        Ok(None)
    }

    /// The bytes of a string literal, and the fact that holds of it.
    fn literal(&mut self, form: Form) -> Result<Judged<'r>, CoreError> {
        let builtins = *self.cx.signature().builtins();
        let text = crate::make::global_value(
            self.cx,
            builtins
                .global(Known::EffectsText)
                .ok_or(CoreError::BadId)?,
        )?;
        let id = match form {
            Form::Bytes(_) => return Ok(Ok(text)),
            Form::Frozen(id) => id,
            _ => return Err(CoreError::Malformed),
        };
        let frozen = builtins
            .global(Known::MemoryFrozen)
            .ok_or(CoreError::BadId)?;
        let bytes = form_value(self.cx.region(), FormValue::Bytes(id));
        let content = self.content(&text, Some(&bytes));
        applied(
            self.cx,
            frozen,
            vec![text, Value::Str(id), content],
            self.rec,
        )
        .map(Ok)
    }

    /// The address of a constant, a `Pointer` of its type, and the fact that
    /// holds of it: `Frozen` of that address and of the value of the
    /// constant (`lang.md` 2.15 and 4.6). A constant is a definition with a
    /// value that is in the program: its type is no function type, and is
    /// of class `linear` or `free`. The name of a cell of static memory and a
    /// declared value of type `Pointer(T)` are constants with no body. The
    /// content is `.Initialized` of the name, as a type names a constant: an array
    /// is the list of its full cells there, and it unfolds only where a step
    /// needs a cell (`lang.md` 2.10).
    fn constant(&mut self, form: Form, global: GlobalId) -> Result<Judged<'r>, CoreError> {
        let decl = *self.cx.signature().global(global).ok_or(CoreError::BadId)?;
        let ty = eval_at(self.cx, &Env::empty(), decl.ty, self.rec)?;
        let forced = force_at(self.cx, ty, self.rec)?;
        if matches!(forced, Value::Pi(..)) {
            return Err(CoreError::Malformed);
        }
        // A name with no body is a constant when it is an address: the name
        // of a cell of static memory or a declared value, whose value is
        // the address it names.
        if decl.lacks_body() {
            let address = decl.kind == GlobalKind::Extern
                && matches!(&forced, Value::Rigid(Head::Global(former, ..), _) if *former == self.names.ref_type);
            if !address {
                return Err(CoreError::Malformed);
            }
        }
        let class = class_of(self.cx, class::Locals::Types(&[]), &ty)?;
        if !matches!(class, Class4::One | Class4::Many) {
            return Err(CoreError::Malformed);
        }
        let at = form_value(self.cx.region(), FormValue::ConstantRef(global));
        match form {
            Form::ConstantRef(_) => {
                return applied(self.cx, self.names.ref_type, vec![ty], self.rec).map(Ok);
            }
            Form::ConstantFrozen(_) => {}
            _ => return Err(CoreError::Malformed),
        }
        let builtins = *self.cx.signature().builtins();
        let frozen = builtins
            .global(Known::MemoryFrozen)
            .ok_or(CoreError::BadId)?;
        let held = crate::make::global_value(self.cx, global)?;
        let content = self.content(&ty, Some(&held));
        applied(self.cx, frozen, vec![ty, at, content], self.rec).map(Ok)
    }

    /// `.pointer` of a key or of a local constant, and its `Frozen` (`lang.md`
    /// 2.15): the value is of class `linear` or `free` and no function, as the value
    /// of a top-level constant is, and its address holds it, read-only.
    ///
    /// The form carries the type of the constant, and the value is checked
    /// against it: the value form of an array is a list, whose own type is
    /// no array.
    fn closed_value(
        &mut self,
        form: Form,
        ty: TermId,
        term: TermId,
    ) -> Result<Judged<'r>, CoreError> {
        let sort = self.type_of(ty)?;
        if !matches!(force_at(self.cx, sort, self.rec)?, Value::Sort(..)) {
            return Err(CoreError::Malformed);
        }
        let ty = self.value(ty)?;
        let forced = force_at(self.cx, ty, self.rec)?;
        if matches!(forced, Value::Pi(..)) {
            return Err(CoreError::Malformed);
        }
        if !matches!(self.class(&ty)?, Class4::One | Class4::Many) {
            return Err(CoreError::Malformed);
        }
        crate::check::typing::of_type(self.cx, self.levels, self.locals, term, &ty, self.rec)?;
        let value = self.value(term)?;
        let at = form_value(self.cx.region(), FormValue::ValueRef(ty, value));
        match form {
            Form::ValueRef(..) => {
                return applied(self.cx, self.names.ref_type, vec![ty], self.rec).map(Ok);
            }
            Form::ValueFrozen(..) => {}
            _ => return Err(CoreError::Malformed),
        }
        let frozen = self
            .cx
            .signature()
            .builtins()
            .global(Known::MemoryFrozen)
            .ok_or(CoreError::BadId)?;
        let held = self.named(&ty, value, self.rec)?;
        let content = self.content(&ty, Some(&held));
        applied(self.cx, frozen, vec![ty, at, content], self.rec).map(Ok)
    }
}

/// The type of a built-in form of memory under the binders of `locals`, or
/// why it is refused there.
///
/// # Cost
///
/// One rule for the form, over the terms it holds, each typed with
/// [`type_of_at`] and compared with [`convert_at`] where the rule asks. What a
/// rule reads of a record is the whole of it: `record_of` evaluates the type of
/// every field, and `crate::check::tokens::Record::classes` walks the class of
/// each. The rules of a cut, a mend and an address of a field also compute the
/// type of the cell of each field in the program with `cell_of`, which reads
/// the record twice and quotes the types of the fields it names; so cutting or
/// mending a record of `n` fields reads the record at least `n` times,
/// quadratic in `n`. A mend adds one [`typed_against`] of the content and one
/// conversion for each field. `Cell`, `Frame` and the literal forms type one or
/// two terms and take a class. Writes the nodes of the types it builds into the
/// store.
///
/// # Invariants
///
/// `locals` is left as it was found. A refusal is data, `Err(Refused)` inside
/// `Ok`; a form built wrong is a `CoreError`.
///
/// # Mirrors
///
/// `lus_kernel::forms::type_of_form` checks this again: the type of a built-in
/// form of memory, read off its parts (`lang.md` 2.10).
///
/// # Called by
///
/// [`crate::check::typing::type_of_at`], `crate::check::usage::Walk::judge`,
/// `lus_elab::memory::form_judged`.
pub fn form_type<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    form: Form,
    rec: u32,
) -> Result<Judged<'r>, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let names = Names::of(cx)?;
    let mut at = At {
        cx,
        levels,
        locals,
        names,
        rec: rec.saturating_add(1),
    };
    let judged = match form {
        Form::Cell(ty) => at.cell(ty),
        Form::Frame(place) => at.frame(place),
        Form::End(frame, access) => at.end(frame, access),
        Form::Field(place, field, _) => at.field(place, field),
        Form::Arm(place, ctor, field) => at.arm(place, ctor, field),
        Form::View(place, access) => at.view(place, access),
        Form::Outer(place, field, proof) => at.outer(place, field, proof),
        Form::Cut(access) => at.cut(access),
        Form::Begin(place, access, ctor) => at.begin(place, access, ctor),
        Form::Mend(content, parts) => {
            let parts = at.cx.store().terms(parts).to_vec();
            at.mend(content, &parts)
        }
        Form::Empty(access, parts) => {
            let parts = at.cx.store().terms(parts).to_vec();
            at.empty(access, &parts)
        }
        Form::At(place, values) => {
            let values = at.cx.store().terms(values).to_vec();
            at.at(place, &values)
        }
        Form::Bytes(_) | Form::Frozen(_) => at.literal(form),
        Form::ConstantRef(global) | Form::ConstantFrozen(global) => at.constant(form, global),
        Form::ValueRef(ty, value) | Form::ValueFrozen(ty, value) => {
            at.closed_value(form, ty, value)
        }
        // A list with the proof of its length is typed with the terms.
        Form::Sized(..) => return Err(CoreError::Malformed),
    }?;
    Ok(judged)
}

/// Whether the cell a `match` on an address reads its tag from fits its
/// scrutinee (`lang.md` 2.6): the address is a `Pointer` of the type of the
/// scrutinee, and the access, of any part, is at that address and states
/// `.Initialized` of the scrutinee. The token may also be the shell of a cut of
/// that access, where [`shell_keeps_tag`] says the shell holds what the
/// `match` reads (`lang.md` 2.10). The token is only mentioned.
///
/// # Cost
///
/// The types of the address and of the token, and three conversions. A
/// shell adds one [`shell_keeps_tag`].
///
/// # Mirrors
///
/// `lus_kernel::forms::check_place` checks this again (`lang.md` 2.6).
///
/// # Called by
///
/// [`crate::check::typing::type_of_at`].
pub fn place_fits<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    place: lus_term::term::InPlace,
    (scrutinee, scrutinee_ty): (TermId, &Value<'r>),
    rec: u32,
) -> Result<bool, CoreError> {
    let names = Names::of(cx)?;
    let mut at = At {
        cx,
        levels,
        locals,
        names,
        rec: rec.saturating_add(1),
    };
    let address_ty = at.type_of(place.at)?;
    let Some(pointed) = pointee(at.cx, &address_ty, at.rec)? else {
        return Ok(false);
    };
    if !at.same(&pointed, scrutinee_ty)? {
        return Ok(false);
    }
    let found = at.type_of(place.access)?;
    let held = match token(at.cx, &found, names.access, at.rec) {
        Ok(held) => held,
        Err(_) => match token(at.cx, &found, names.shell, at.rec) {
            Ok(held) => {
                let depth = at.locals.depth();
                let locals = &*at.locals;
                let lookup = |level: Lvl| locals.ty(level).cloned();
                let seen = class::Locals::Lookup(depth, &lookup);
                if !shell_keeps_tag(at.cx, seen, &pointed)? {
                    return Ok(false);
                }
                held
            }
            _ => return Ok(false),
        },
    };
    let address = at.value(place.at)?;
    let value = at.value(scrutinee)?;
    let content = at.content(&pointed, Some(&value));
    Ok(at.same(&held.ty, &pointed)?
        && at.same(&held.at, &address)?
        && at.same(&held.content, &content)?)
}

/// Whether the shell of a cut of a cell of `ty` holds what a `match` on the
/// address reads (`lang.md` 2.10): the layout of `ty` is known under
/// `seen`, and is the tag shape, whose tag is bytes of its own at offset 0
/// that no field covers, or has no tag, so that the `match` reads nothing.
/// A type of the niche shape keeps its tag in a field the cut gave out, and
/// the shell holds no byte of it. A layout that is not known may be that
/// one.
///
/// # Cost
///
/// One [`crate::layout::laid`] of `ty`.
///
/// # Mirrors
///
/// `lus_kernel::forms::shell_keeps_tag` checks this again (`lang.md` 2.10).
///
/// # Called by
///
/// [`place_fits`], `lus_elab::memory::place_of_match`.
pub fn shell_keeps_tag<'r>(
    cx: &Cx<'r>,
    seen: class::Locals<'_, 'r>,
    ty: &Value<'r>,
) -> Result<bool, CoreError> {
    Ok(matches!(
        crate::layout::laid(cx, seen, ty)?,
        Some(
            crate::layout::Laid::Tagged(..)
                | crate::layout::Laid::Record(..)
                | crate::layout::Laid::Untagged(..)
        )
    ))
}

/// One piece of the cut of an access to a record by field.
#[derive(Clone, Debug)]
pub struct CutPiece<'r> {
    /// The number of its field.
    pub field: u32,
    /// The name of its field.
    pub name: Name,
    /// Its type: the access to the cell of the field, or the token the
    /// field is.
    pub ty: Value<'r>,
    /// True for the access to the cell of a field in the program.
    pub cell: bool,
    /// How many fields the type of that cell leaves out: the cell holds
    /// the tuple of them and then of the field.
    pub left_out: u32,
}

/// What the cut of a token of type `access`, an `Access` to a record, gives
/// for each field that is not erased, in order, under the binders of
/// `locals`. It is what a mend to that content takes after the shell.
/// `stated` is the content of that shell, which states the erased entries;
/// `None` reads them off the content of the access.
///
/// # Cost
///
/// One cut of the access: the record read under fresh variables, once more
/// under the content when it is `.Initialized`, a class walk for each field, and
/// `cell_of` for each field in the program, quadratic in the number of fields
/// as [`form_type`] says.
///
/// # Called by
///
/// `lus_elab::moves::pieces_of`.
pub fn cut_pieces<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    access: &Value<'r>,
    (stated, kept): (Option<&Value<'r>>, Option<CtorId>),
    rec: u32,
) -> Result<Result<Vec<CutPiece<'r>>, Refused>, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let names = Names::of(cx)?;
    let mut at = At {
        cx,
        levels,
        locals,
        names,
        rec: rec.saturating_add(1),
    };
    let whole = token(at.cx, access, names.access, at.rec)?;
    let stated = stated.cloned().unwrap_or(whole.content);
    // A type of several constructors is a record where `stated` holds one.
    let Some(arm) = arm_of(at.cx, &names, &whole.ty, (&stated, kept), at.rec)? else {
        return match variant(at.cx, &whole.ty, at.rec)? {
            true => Ok(Err(Refused::ContentNotKnown)),
            false => Err(CoreError::Malformed),
        };
    };
    if record_of(at.cx, &whole.ty, Under::Fresh(at.depth()), arm, at.rec)?.is_none() {
        return Err(CoreError::Malformed);
    }
    let pieces = match at.pieces(&whole, (&stated, kept))? {
        Ok(pieces) => pieces,
        Err(refused) => return Ok(Err(refused)),
    };
    let mut out = Vec::with_capacity(pieces.len());
    for piece in &pieces {
        let ty = at.piece_type(piece, &whole.part)?;
        let (field, name, cell, left_out) = match piece {
            Piece::Cell {
                field,
                name,
                left_out,
                ..
            } => (*field, *name, true, *left_out),
            Piece::Token { field, name, .. } => (*field, *name, false, 0),
        };
        out.push(CutPiece {
            field: count(field),
            name,
            ty,
            cell,
            left_out: count(left_out),
        });
    }
    Ok(Ok(out))
}

/// What the cut of a token of type `device`, the `Device` of a record,
/// gives for each field in the program, in order, under the binders of
/// `locals`: the number of the field, its name and the `Device` of its
/// cell. It is what the mend of the record takes.
///
/// # Cost
///
/// The record read once under fresh variables, a class walk for each field, and
/// `cell_of` for each field in the program: quadratic in the number of fields,
/// as [`form_type`] says.
///
/// # Called by
///
/// `lus_elab::moves::pieces_of`.
pub fn device_pieces<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &mut Locals<'r>,
    device: &Value<'r>,
    rec: u32,
) -> Result<Vec<(u32, Name, Value<'r>)>, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let names = Names::of(cx)?;
    let mut at = At {
        cx,
        levels,
        locals,
        names,
        rec: rec.saturating_add(1),
    };
    let (ty, address, part) = at.device(device)?.ok_or(CoreError::Malformed)?;
    let pieces = at.device_pieces(&ty, &address, &part)?;
    Ok(pieces
        .into_iter()
        .map(|(field, name, ty)| (count(field), name, ty))
        .collect())
}

/// The type of the cell of a field of the record a cell of type `cell`
/// holds, under `depth` variables: the type of the field, or the tuple type
/// of what it names and of the field. `None` when the cell holds no record,
/// or one with no such field.
///
/// # Cost
///
/// The record read once under fresh variables, and then `cell_of` for the one
/// field: the record read twice more, and the types of the entries the field
/// names quoted once each.
///
/// # Called by
///
/// `lus_elab::memory::with_place`.
pub fn cell_type<'r>(
    cx: &mut Cx<'r>,
    depth: Lvl,
    cell: &Value<'r>,
    field: u32,
    arm: Option<CtorId>,
    rec: u32,
) -> Result<Option<Value<'r>>, CoreError> {
    let Some(record) = record_of(cx, cell, Under::Fresh(depth), arm, rec)? else {
        return Ok(None);
    };
    if record.fields() <= field as usize {
        return Ok(None);
    }
    cell_of(cx, depth, cell, field as usize, arm, rec).map(|cell| Some(cell.ty))
}

/// Whether the cell of a field of the record a cell of type `cell` holds
/// leaves other fields out (`lang.md` 2.10): the type of the field names
/// them, so the type of its cell is the some-type [`cell_type`] gives, and
/// the field is the value of it. `false` when the cell holds no record, or
/// one with no such field.
///
/// # Cost
///
/// The record read once under fresh variables, and then the entries the type of
/// the field names, each quoted once with [`quote_at`] and walked once for the
/// names it holds.
///
/// # Called by
///
/// `lus_elab::memory::with_place`.
pub fn names_others<'r>(
    cx: &mut Cx<'r>,
    depth: Lvl,
    cell: &Value<'r>,
    field: u32,
    arm: Option<CtorId>,
    rec: u32,
) -> Result<bool, CoreError> {
    let Some(record) = record_of(cx, cell, Under::Fresh(depth), arm, rec)? else {
        return Ok(false);
    };
    if record.fields() <= field as usize {
        return Ok(false);
    }
    Ok(!record.left_out(cx, depth, field as usize, rec)?.is_empty())
}

/// Whether the type of a field of the record a cell of type `cell` holds
/// names erased entries only, parameters left out of the type of the record
/// or fields of class `ghost`, and names at least one (`lang.md` 2.10). Such a
/// field is at the values an access or a shell that states the content has
/// there: the cut of the access gives its cell at that type.
/// `false` when the cell holds no record, or one with no such field.
///
/// # Cost
///
/// The record read once under fresh variables, the class of each field once,
/// and then the entries the type of the field names, as [`names_others`].
///
/// # Called by
///
/// `lus_elab::memory::stated_field`.
pub fn names_erased_only<'r>(
    cx: &mut Cx<'r>,
    locals: &Locals<'r>,
    cell: &Value<'r>,
    field: u32,
    arm: Option<CtorId>,
    rec: u32,
) -> Result<bool, CoreError> {
    let depth = locals.depth();
    let Some(record) = record_of(cx, cell, Under::Fresh(depth), arm, rec)? else {
        return Ok(false);
    };
    if record.fields() <= field as usize {
        return Ok(false);
    }
    let classes = record.classes(cx, locals)?;
    let left_out = record.left_out(cx, depth, field as usize, rec)?;
    let erased = |at: usize| {
        at < record.params || classes.get(at.saturating_sub(record.params)) == Some(&Class::Zero)
    };
    Ok(!left_out.is_empty() && left_out.into_iter().all(erased))
}

/// Whether a path names the frame mark of a cell: the field a `Cell` gives
/// it at.
pub fn is_frame(fields: &[u32]) -> bool {
    fields.first() == Some(&CELL_FRAME)
}

/// The place of the field `Owned` in the one constructor of `Allocator` of
/// `memory.lus`: its fields are `Instance`, `State`, then `Owned` (`lang.md` 4.7).
const OWNED: u32 = 2;

/// A token of an allocator, `A.Owned(instance, T, at, part)` with `A` a variable
/// whose type is `Allocator` of `memory.lus`: the variable with the
/// projection, and the four arguments. Its part is its last argument, and the record's
/// `split` and `join` split and join it, so a cut below part 1 gives it at
/// its part scaled, as it gives an `Allocation` (`lang.md` 2.10, 3.7, 4.7).
///
/// # Cost
///
/// One `force_at` of `ty`, and where it is a variable projected and
/// applied, one `force_at` of the type of that variable.
///
/// # Mirrors
///
/// `lus_kernel::forms::allocator_token` checks this again: the token of an
/// allocator has a part (`lang.md` 4.7).
///
/// # Called by
///
/// `crate::check::tokens::At::scaled`, `crate::check::nosize::Parts::leaf`.
pub(crate) fn allocator_token<'r>(
    cx: &Cx<'r>,
    type_of: &dyn Fn(Lvl) -> Option<Value<'r>>,
    ty: &Value<'r>,
    rec: u32,
) -> Result<Option<(OwnedHead, Vec<Value<'r>>)>, CoreError> {
    let Some(allocator) = cx.signature().builtins().type_con(Known::MemoryAllocator) else {
        return Ok(None);
    };
    let Value::Rigid(Head::Var(level), spine) = force_at(cx, *ty, rec)? else {
        return Ok(None);
    };
    let [Elim::Proj(field, name), Elim::App(args)] = spine.as_slice() else {
        return Ok(None);
    };
    if *field != OWNED || args.len() != 4 {
        return Ok(None);
    }
    let Some(record) = type_of(level) else {
        return Ok(None);
    };
    match force_at(cx, record, rec)? {
        Value::TypeCon(id, ..) if id == allocator => Ok(Some((
            OwnedHead {
                level,
                field: *field,
                name: *name,
            },
            args.to_vec(),
        ))),
        _ => Ok(None),
    }
}

/// The head of a token of an allocator: the variable of the record and the
/// projection to its `Owned`.
pub(crate) struct OwnedHead {
    level: Lvl,
    field: u32,
    name: Name,
}

impl OwnedHead {
    /// The token at these arguments.
    fn with_args<'r>(&self, region: &'r Region, args: Vec<Value<'r>>) -> Value<'r> {
        let spine = [
            Elim::Proj(self.field, self.name),
            Elim::App(region.run(args)),
        ];
        Value::Rigid(Head::Var(self.level), Spine::of(region, &spine))
    }
}
