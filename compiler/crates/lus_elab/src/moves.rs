//! The moves of the checker (`lang.md` 4.6): what it does to the tokens in
//! scope so that a request is answered.
//!
//! The search of `tokens.rs` never changes a token. Where a request needs
//! one cut, mended, split or joined, it stops with a [`Move`], which says
//! what to do to which token. The move is written in front of the statement
//! the request stands in, as a call of a `tracked function` of `memory.lus`
//! or as a built-in form, and the statement is elaborated again under it:
//! [`retried`] is the one place that does so. So the core and the kernel
//! check a move as they check any call, and nothing here is trusted.
//!
//! A move names its tokens by their paths, and what it asks by values that
//! mention no unknown: the elaboration that found it is undone before the
//! move is written.

use lus_core::check::tokens::{CutPiece, Refused};
use lus_core::class::Class4;
use lus_core::nat::BigUint;
use lus_core::value::{Closure, Former, Head, Lazy, UnfoldHead, Value};
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_term::arith::rational::Rational;
use lus_term::error::CoreError;
use lus_term::ids::{CtorId, GlobalId, Lvl, Name, Origin, TermId};
use lus_term::library::Known;
use lus_term::term::{Form, Term, Written};

use crate::address::{Step, Through, call_of, written, written_step};
use crate::call::{Binders, Entry, apply_binders};
use crate::ctx::Ctx;
use crate::error::{Elab, ElabError};
use crate::memory::{
    Along, Rest, Rest4, applied, arguments_of, binding, form_judged, held_value, is_uninit,
    is_whole, same_by_proof, with_tuple,
};
use crate::tokens::Unused;

/// The error of a request that the moves of one statement did not answer
/// before their limit: the moves that would answer it may be past it, so it
/// decides nothing, and it is LUS9002 with the error the request would be
/// with no move and a note that says the limit was met (`lang.md` 4.6).
fn at_the_most_moves<'r>(error: ElabError<'r>) -> ElabError<'r> {
    at_a_limit(
        error,
        "the moves the checker wrote in front of this statement spent the work it gives a \
             definition, and it stopped: a limit of the compiler"
            .to_string(),
    )
}

/// The same for a mend of an array that nests as many moves as it may.
fn at_the_most_mends<'r>(error: ElabError<'r>) -> ElabError<'r> {
    at_a_limit(
        error,
        "the moves nested in one mend of an array spent the work the checker gives a \
             definition, and it stopped: a limit of the compiler"
            .to_string(),
    )
}

/// LUS9002 with the error a request would be, and a note that says which
/// limit was met. An error that is a limit already stays what it is.
pub(crate) fn at_a_limit<'r>(error: ElabError<'r>, note: String) -> ElabError<'r> {
    match error {
        ElabError::Plain(mut diagnostic) if diagnostic.code != codes::TERM_TOO_DEEP => {
            let loc = diagnostic.loc;
            diagnostic.code = codes::TERM_TOO_DEEP;
            ElabError::Plain(Box::new(diagnostic.with_note(loc, note)))
        }
        other => other,
    }
}

/// What a message calls the cut of a record by field, where it says what
/// took a token.
pub const CUT: &str = "the cut by field";

/// What a message calls the mend of a record from its fields.
pub const MEND: &str = "the mend by field";

/// What a message calls the start of a constructor in an empty cell.
pub const BEGIN: &str = "the write that leaves fields `.Uninitialized`";

/// What a message calls the move that brings the content of a cell to
/// `.Initialized` of a value.
pub const OPEN_CONTENT: &str = "full_content_is_initialized_filled_value";

/// `split_part` of `memory.lus`, as a message names what took a token.
pub const SPLIT: &str = "split_part";

/// `join_part` of `memory.lus`.
pub const JOIN: &str = "join_part";

/// `thaw` of `memory.lus`, as a message names what gave a token.
pub const THAW: &str = "thaw";

/// `freeze` of `memory.lus`.
pub const FREEZE: &str = "freeze";

/// What a message calls the move that takes a cell of a some-type at its
/// full type, or back.
pub const EMPTY: &str = "the cell at another type";

/// A token in scope, by its path.
#[derive(Clone)]
pub struct Token {
    /// The local the path starts at.
    pub root: Lvl,
    /// The fields of the path, from the local inwards.
    pub steps: Vec<(u32, Name)>,
}

impl Token {
    /// The path of a token that nothing used.
    pub fn of<'r>(unused: &Unused<'r>) -> Token {
        Token {
            root: unused.root,
            steps: unused.steps.clone(),
        }
    }
}

/// One thing the checker does to the tokens in scope in front of a
/// statement, so that a request of that statement is answered.
#[derive(Clone)]
pub struct Move<'r> {
    /// What is done.
    pub kind: Kind<'r>,
    /// The request that asks.
    pub at: Origin,
    /// The binder that asks.
    pub binder: String,
    /// The error of the request where no statement stands around it.
    pub otherwise: Diagnostic,
}

/// What a move does.
#[derive(Clone)]
pub enum Kind<'r> {
    /// A token in scope is taken apart with the one constructor its type
    /// leaves, as a pattern binding would: a field of it is what a request
    /// asks (`lang.md` 4.6).
    Open {
        /// The token.
        token: Token,
        /// The one constructor that fits.
        ctor: CtorId,
    },
    /// The content of a cell, no constructor, is brought to `.Initialized` of a
    /// value where a request asks that form (`lang.md` 4.6): along the
    /// steps of 3.1, or by `full_content_is_initialized_filled_value` of the prelude where the content is
    /// full.
    OpenContent {
        /// The access to the cell.
        token: Token,
    },
    /// The content of class `free` of a cell that a request asks `.Uninitialized` is
    /// forgotten (`lang.md` 2.10): a call of `forget` of `memory.lus`.
    Forget {
        /// The access to the cell.
        token: Token,
    },
    /// A request whose address is a `match`, or is one by an equation in
    /// scope, is answered under each case of the scrutinee (`lang.md` 4.6).
    Case {
        /// What the search under the cases found.
        plan: std::rc::Rc<crate::cases::Plan<'r>>,
    },
    /// A token at a record is cut by field: an access into its shell and
    /// one access for each field in the program (`lang.md` 2.10), a
    /// `Device` into the `Device` of each field in the program (4.6). `to`
    /// is the address that is asked, where the token is only proved to be
    /// at it.
    Cut {
        /// The token at the record.
        token: Token,
        /// The address of the record as the request writes it.
        to: Option<Value<'r>>,
    },
    /// A token at a record is mended from the tokens of its fields.
    Mend(Mended<'r>),
    /// A token is split by part (`lang.md` 4.6): into the part that is
    /// asked and the rest, or, with no `parts`, into two halves of what it
    /// is, where two requests of any part of it, in one call, take a half
    /// each.
    Split {
        /// The token.
        token: Token,
        /// The part that is asked, and what is left.
        parts: Option<(Value<'r>, Value<'r>)>,
    },
    /// Two parts of one address are joined into one.
    Join {
        /// One part.
        left: Token,
        /// The other.
        right: Token,
    },
    /// An array that is `.Uninitialized` is its cells, each `.Uninitialized`
    /// (`lang.md` 2.10).
    Spread {
        /// The access to the array.
        token: Token,
    },
    /// An array whose cells are each `.Uninitialized` is `.Uninitialized`.
    Gather {
        /// The access to the array.
        token: Token,
    },
    /// Each full cell of an array of a type of class `free` is forgotten.
    ForgetCells {
        /// The access to the array.
        token: Token,
    },
    /// A token at an array, or at a range of one, is cut at an index into
    /// the tokens at two ranges (`lang.md` 2.10 and 4.6): an access or a
    /// `Device`.
    CutRange {
        /// The token.
        token: Token,
        /// How many cells the first range has.
        at: Value<'r>,
    },
    /// The token at one cell of an array is taken out of the token at the
    /// array, or at a range of it, as a token at a cell.
    CutCell {
        /// The token that covers the cell.
        token: Token,
        /// The index of the cell in what the token covers.
        index: Value<'r>,
        /// The address of the cell in the outermost array, which the
        /// token at it is brought to.
        to: Value<'r>,
    },
    /// The pieces of the array at an address are mended into one token.
    MendArray {
        /// The former of the pieces.
        taken: Taken,
        /// The address of the array.
        at: Value<'r>,
    },
    /// A cell is read through its `Frozen` (`lang.md` 4.6): the fact gives
    /// an access of some part, which is frozen again after the read.
    Thaw {
        /// The fact, which is a local.
        frozen: Token,
    },
    /// A fact of two tokens is stated: the call takes both and gives both
    /// back with the fact (`lang.md` 4.6).
    Pair {
        /// Which fact.
        fact: crate::facts::PairFact,
        /// What the fact speaks of.
        of: Vec<Value<'r>>,
        /// The two tokens.
        left: Token,
        /// The second.
        right: Token,
    },
    /// The access to a cell is taken as the access to its bytes
    /// (`lang.md` 4.6).
    AsBytes {
        /// The access to the cell.
        token: Token,
    },
    /// A cell of a some-type is taken as a cell of its full type at
    /// `params`, or back: an empty one at any values, a full one at the
    /// values its content packs (`lang.md` 2.10).
    Empty {
        /// The access to the cell.
        token: Token,
        /// The some-type.
        some: Value<'r>,
        /// The values of the parameters it leaves out, in order.
        params: Vec<Value<'r>>,
    },
    /// The access to bytes is taken as the access to a cell over them.
    AsValue {
        /// The access to the bytes.
        token: Token,
        /// The type of the cell.
        cell: Value<'r>,
        /// The address of the cell where the bytes are at `bytes_of` of
        /// it: the access is brought to it.
        to: Option<Value<'r>>,
        /// The address of the bytes as the request writes it, where the
        /// token is only proved to be at it.
        raw: Option<Value<'r>>,
    },
}

/// What a mend by field makes, and where it starts from.
#[derive(Clone)]
pub enum Mended<'r> {
    /// The access to a record, from its shell.
    Access {
        /// The shell.
        shell: Token,
        /// The content that is asked, where the request fixes it.
        asked: Option<Value<'r>>,
        /// Where it does not, the parameters the type of the cell leaves
        /// out that the request fixes, in order.
        params: Vec<Option<Value<'r>>>,
        /// Whether the request spelled the constructor of the content with
        /// an unknown in it, which the statement fixes only where it runs,
        /// after the mend (`lang.md` 2.10).
        spelled: bool,
    },
    /// The `Device` of the record at an address. A `Device` has no content,
    /// so it has no shell.
    Device {
        /// The address of the record.
        at: Value<'r>,
    },
}

/// The former of a token the checker cuts and mends, by field, by range and
/// by cell (`lang.md` 2.10 and 4.6). An address is one path, a root and its
/// steps, whatever the former of the token at it: the moves differ only in
/// that an access has a content to spell and a `Device` has none.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Taken {
    /// `Access(T, at, content, part)`.
    Access,
    /// `Device(T, at, part)`: it has no content.
    Device,
}

impl Taken {
    /// The former, when the library has it: `Access` is declared, and
    /// `Device` is a `type` (`lang.md` 4.2).
    fn former<'r>(self, ctx: &Ctx<'_, 'r>) -> Option<Former> {
        let builtins = ctx.cx().signature().builtins();
        match self {
            Taken::Access => builtins.global(Known::MemoryAccess).map(Former::Global),
            Taken::Device => builtins.type_con(Known::DeviceDevice).map(Former::Type),
        }
    }

    /// How many arguments its type has.
    fn arity(self) -> usize {
        match self {
            Taken::Access => 4,
            Taken::Device => 3,
        }
    }

    /// How a message names it at an address, and the name of the token a
    /// mend makes.
    fn what(self) -> &'static str {
        match self {
            Taken::Access => "access",
            Taken::Device => "device",
        }
    }

    /// The former of a type, with its arguments, when it is an `Access` or
    /// a `Device`. The address is the second argument of either.
    fn of_type<'r>(
        ctx: &mut Ctx<'_, 'r>,
        ty: &Value<'r>,
    ) -> Elab<'r, Option<(Taken, Vec<Value<'r>>)>> {
        for taken in [Taken::Access, Taken::Device] {
            let Some(former) = taken.former(ctx) else {
                continue;
            };
            if let Some(args) = arguments_of(ctx, ty, former, taken.arity())? {
                return Ok(Some((taken, args)));
            }
        }
        Ok(None)
    }

    /// The moves by range and by cell of tokens of this former: `cut`,
    /// `mend`, `as_cell` and `as_array` of `memory.lus` for an access, and
    /// the four of `device.lus` that say the same with no content for a
    /// `Device` (`lang.md` 4.6). `None` where the library has not declared
    /// them.
    fn by_range<'r>(self, ctx: &Ctx<'_, 'r>) -> Option<ByRange> {
        let builtins = ctx.cx().signature().builtins();
        Some(match self {
            Taken::Access => ByRange {
                cut: (builtins.global(Known::MemoryCut)?, CUT_RANGE),
                mend: (builtins.global(Known::MemoryMend)?, MEND_RANGE),
                as_cell: (builtins.global(Known::MemoryAsCell)?, AS_CELL),
                as_array: (builtins.global(Known::MemoryAsArray)?, AS_ARRAY),
                token: "access",
            },
            Taken::Device => ByRange {
                cut: (builtins.global(Known::DeviceCutDevice)?, CUT_DEVICE),
                mend: (builtins.global(Known::DeviceMendDevice)?, MEND_DEVICE),
                as_cell: (builtins.global(Known::DeviceAsCellDevice)?, AS_CELL_DEVICE),
                as_array: (
                    builtins.global(Known::DeviceAsArrayDevice)?,
                    AS_ARRAY_DEVICE,
                ),
                token: "device",
            },
        })
    }
}

/// The four moves by range and by cell of one former, each with the name a
/// message gives what it took, and the binder they take the token as.
#[derive(Clone, Copy)]
struct ByRange {
    cut: (GlobalId, &'static str),
    mend: (GlobalId, &'static str),
    as_cell: (GlobalId, &'static str),
    as_array: (GlobalId, &'static str),
    token: &'static str,
}

/// A token at a record, read off its type: its former, the type of the
/// record, its address, its content (none for a `Device`) and its part.
pub struct AtRecord<'r> {
    /// The former.
    pub taken: Taken,
    /// The type of the record.
    pub cell: Value<'r>,
    /// The address of the record.
    pub at: Value<'r>,
    /// The content, for an access.
    pub content: Option<Value<'r>>,
    /// The part.
    pub part: Value<'r>,
}

/// The token at a record a type is, when it is an `Access` or a `Device`.
pub fn at_record<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, Option<AtRecord<'r>>> {
    let Some((taken, args)) = Taken::of_type(ctx, ty)? else {
        return Ok(None);
    };
    Ok(match args.as_slice() {
        [cell, at, content, part] => Some(AtRecord {
            taken,
            cell: *cell,
            at: *at,
            content: Some(*content),
            part: *part,
        }),
        [cell, at, part] => Some(AtRecord {
            taken,
            cell: *cell,
            at: *at,
            content: None,
            part: *part,
        }),
        _ => None,
    })
}

impl<'r> Move<'r> {
    /// Whether the move holds a value made where the request was asked,
    /// whose terms the undo of the statement keeps: a scrutinee that is no
    /// local, which a split by case binds (`lang.md` 4.6).
    fn stands_on_terms(&self) -> bool {
        match &self.kind {
            Kind::Case { plan } => plan.stands_on_terms(),
            // The some-type may be read off the request, which stands in
            // the statement undone.
            Kind::Empty { .. } => true,
            _ => false,
        }
    }

    /// The tokens the move names.
    fn tokens(&self) -> Vec<&Token> {
        match &self.kind {
            Kind::Cut { token, .. }
            | Kind::Open { token, .. }
            | Kind::Forget { token }
            | Kind::OpenContent { token }
            | Kind::Split { token, .. }
            | Kind::Spread { token }
            | Kind::Gather { token }
            | Kind::ForgetCells { token }
            | Kind::CutRange { token, .. }
            | Kind::CutCell { token, .. }
            | Kind::AsBytes { token }
            | Kind::Empty { token, .. }
            | Kind::AsValue { token, .. } => {
                vec![token]
            }
            Kind::MendArray { .. } | Kind::Mend(Mended::Device { .. }) => Vec::new(),
            Kind::Case { plan } => plan.tokens.iter().collect(),
            Kind::Mend(Mended::Access { shell, .. }) => vec![shell],
            Kind::Thaw { frozen } => vec![frozen],
            Kind::Join { left, right } | Kind::Pair { left, right, .. } => vec![left, right],
        }
    }

    /// The error of the request, as it is with no move.
    fn error(&self) -> ElabError<'r> {
        ElabError::of(self.otherwise.clone())
    }
}

/// What a retry handles beside a move.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Retries {
    /// Only moves: a retry inside a statement, around what follows a part
    /// bound in front.
    Moves,
    /// Moves, and the parts that the point of the statement binds in front
    /// of it (`lang.md` 2.7): the retry of a statement.
    Statement,
}

/// What `body` makes, with every move its requests ask written in front of
/// it (`lang.md` 4.6). A request that needs a token in scope taken apart, a
/// content forgotten, or a token cut, mended, split or joined stops the
/// elaboration of `body`, which is undone, and `body` is elaborated again
/// under the move. `expected` is the type of what `body` makes.
///
/// What a read through a `Frozen` gave back is in scope here, where the
/// call that read is done: it is frozen again first.
pub fn retried<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expected: &Value<'r>,
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    frozen_again(ctx, expected, &mut |ctx| {
        retried_at(ctx, Some(expected), &mut *body, Retries::Moves)
    })
}

/// The one retry of a statement: [`retried`], and a part the point of the
/// statement binds in front of it, a call that is no term or a block, a
/// `match` or a loop inside an expression, stops the elaboration too, which
/// is undone and done again with the part bound in front (`lang.md` 2.7).
/// A statement with no type to go by, the value of a definition at the top
/// level, holds no token and writes no move.
pub fn statement<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expected: Option<&Value<'r>>,
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    ctx.counts_mut().statements += 1;
    let Some(expected) = expected else {
        return own_moves(ctx, &mut |ctx| {
            retried_at(ctx, None, &mut *body, Retries::Statement)
        });
    };
    own_moves(ctx, &mut |ctx| {
        frozen_again(ctx, expected, &mut |ctx| {
            retried_at(ctx, Some(expected), &mut *body, Retries::Statement)
        })
    })
}

/// A move written in front of the statement being elaborated: what kind of
/// move it is, and, for a cut or a mend of an array, where it stands
/// (`lang.md` 4.6). A checkpoint keeps the list, so a move undone is no
/// longer in it.
#[derive(Clone)]
pub(crate) struct Done<'r> {
    /// The cut of a cell, of a range, or the mend of an array, at an
    /// address and an index; `None` for any other move.
    place: Option<(Place, Value<'r>, Option<Value<'r>>)>,
}

/// Which move of an array a [`Done`] is.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Place {
    CutCell,
    CutRange,
    MendArray,
}

/// What `body` makes, with a list of moves of its own: the moves of a
/// statement are counted, and compared, among themselves (`lang.md` 4.6).
fn own_moves<'r>(
    ctx: &mut Ctx<'_, 'r>,
    body: &mut dyn FnMut(&mut Ctx<'_, 'r>) -> Elab<'r, TermId>,
) -> Elab<'r, TermId> {
    let outer = std::mem::take(&mut ctx.memory().written);
    let made = body(ctx);
    ctx.memory().written = outer;
    made
}

/// Where a move of an array stands, as a [`Done`] records it: the cell
/// asked, the token cut by range and its count, or the array mended.
fn place_of<'r>(ctx: &mut Ctx<'_, 'r>, made: &Move<'r>) -> Elab<'r, Done<'r>> {
    let place = match &made.kind {
        Kind::CutCell { to, .. } => Some((Place::CutCell, *to, None)),
        Kind::MendArray { at, .. } => Some((Place::MendArray, *at, None)),
        Kind::CutRange { token, at } => {
            match crate::tokens::at_path(ctx, token.root, &token.steps, made.at) {
                Ok((_, _, ty)) => match Taken::of_type(ctx, &ty)? {
                    Some((_, args)) => args
                        .get(1)
                        .map(|address| (Place::CutRange, *address, Some(*at))),
                    None => None,
                },
                Err(_) => None,
            }
        }
        _ => None,
    };
    Ok(Done { place })
}

/// Whether a move of an array at that place was written in front of the
/// statement already: the same kind of move, at an address and an index
/// that convert.
fn written_before<'r>(ctx: &mut Ctx<'_, 'r>, written: &Done<'r>) -> Elab<'r, bool> {
    let Some((kind, at, index)) = &written.place else {
        return Ok(false);
    };
    let before: Vec<Done<'r>> = ctx.memory().written.clone();
    for one in &before {
        let Some((other_kind, other_at, other_index)) = &one.place else {
            continue;
        };
        if kind != other_kind || !crate::call::converts_as_is(ctx, at, other_at)? {
            continue;
        }
        let same = match (index, other_index) {
            (Some(one), Some(other)) => crate::call::converts_as_is(ctx, one, other)?,
            (None, None) => true,
            _ => false,
        };
        if same {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The error of a request whose move the statement wrote already: another
/// request of the statement took those cells back, so the two ask cells in
/// common, and no order of moves answers both (`lang.md` 4.6). It is the
/// error of the request with no move, and a note that says so.
fn written_again<'r>(error: ElabError<'r>) -> ElabError<'r> {
    match error {
        ElabError::Plain(diagnostic) => {
            let loc = diagnostic.loc;
            ElabError::Plain(Box::new(diagnostic.with_note(
                loc,
                "the checker wrote the move that answers it in front of this statement once already, \
                 and another request of the statement took those cells back: the two ask cells in common"
                    .to_string(),
            )))
        }
        other => other,
    }
}

fn retried_at<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expected: Option<&Value<'r>>,
    body: Rest<'_, 'r>,
    retries: Retries,
) -> Elab<'r, TermId> {
    if retries == Retries::Moves
        && !crate::tokens::holds_any(ctx)
        && !crate::memory::addresses_are_values(ctx)
    {
        return body(ctx);
    }
    loop {
        let checkpoint = ctx.checkpoint();
        let mut made = match (body(ctx), expected) {
            (Err(ElabError::Move(made)), Some(_)) => made,
            (Err(ElabError::Bind(mut unbound)), _) if retries == Retries::Statement => {
                // A part bound already that still stands nowhere is its own
                // error, and no statement around this one binds it.
                if !unbound.owned || ctx.binds_first(unbound.call) {
                    unbound.owned = false;
                    return Err(ElabError::Bind(unbound));
                }
                ctx.rewind(checkpoint);
                ctx.bind_first(unbound.call);
                continue;
            }
            (other, _) => return other,
        };
        let Some(expected) = expected else {
            return Err(ElabError::Move(made));
        };
        // The request stands in what is undone, and its place with it: the
        // move is written at the same place of the source.
        let at = ctx.loc(made.at);
        undo(ctx, checkpoint, &made);
        made.at = ctx.origin_of_span(at.span);
        forget_undone(ctx, &mut made)?;
        // What the move brings into scope is a candidate for a request that
        // waits, too.
        ctx.requests_see_from(ctx.locals_len());
        return moved(ctx, *made, expected, body, retries);
    }
}

/// Writes the move a request asked where the request stands, in front of
/// `body`, which is elaborated again under it: what was elaborated since
/// `checkpoint` is undone first. The end of a scope asks its cells there,
/// after every statement of the block, so no statement around it is where
/// the move goes.
pub(crate) fn write_here<'r>(
    ctx: &mut Ctx<'_, 'r>,
    checkpoint: crate::ctx::Checkpoint<'r>,
    made: Box<Move<'r>>,
    expected: &Value<'r>,
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let mut made = made;
    let at = ctx.loc(made.at);
    undo(ctx, checkpoint, &made);
    made.at = ctx.origin_of_span(at.span);
    forget_undone(ctx, &mut made)?;
    ctx.requests_see_from(ctx.locals_len());
    let was = std::mem::replace(&mut ctx.memory().at_scope_end, true);
    let made = own_moves(ctx, &mut |ctx| {
        moved(
            ctx,
            made.as_ref().clone(),
            expected,
            &mut *body,
            Retries::Moves,
        )
    });
    ctx.memory().at_scope_end = was;
    made
}

/// Undoes what was elaborated since `checkpoint` to write `made` in front of
/// it. The terms stay where the move stands on them.
fn undo<'r>(ctx: &mut Ctx<'_, 'r>, checkpoint: crate::ctx::Checkpoint<'r>, made: &Move<'r>) {
    match made.stands_on_terms() {
        true => ctx.rewind_keeping_terms(checkpoint),
        false => ctx.rewind(checkpoint),
    }
}

/// Whether `content`, asked of a cell, is `.Initialized` of a constructor
/// written out: the request names its fields, and the statement may fix the
/// unknowns among them (`lang.md` 2.10).
pub(crate) fn spells_a_constructor<'r>(
    ctx: &mut Ctx<'_, 'r>,
    content: &Value<'r>,
) -> Elab<'r, bool> {
    let init = ctx
        .cx()
        .signature()
        .builtins()
        .ctor(Known::PreludeContentInitialized);
    Ok(match ctx.force(content)? {
        Value::Ctor(id, args, ..) if Some(id) == init => match args.last() {
            Some(value) => matches!(ctx.force(value)?, Value::Ctor(..)),
            None => false,
        },
        _ => false,
    })
}

/// The content a mend was asked for is read where the statement had solved
/// the unknowns it names, and the statement is undone before the mend. A
/// content that is an unknown once undone, or `.Initialized` of a value that holds
/// one, as `.Initialized(.Asked(operation = ?, bound))`, holds what the call wrote and
/// writes again after the move: it is no content that is known, so the mend
/// is asked none and the first one is tried (`lang.md` 2.10). `.Uninitialized`
/// still says which mend is meant, and the call fixes the type it leaves
/// open.
fn forget_undone<'r>(ctx: &mut Ctx<'_, 'r>, made: &mut Move<'r>) -> Elab<'r, ()> {
    let Kind::Mend(Mended::Access { asked, spelled, .. }) = &mut made.kind else {
        return Ok(());
    };
    let Some(content) = *asked else {
        return Ok(());
    };
    let init = ctx
        .cx()
        .signature()
        .builtins()
        .ctor(Known::PreludeContentInitialized);
    let mut written_out = false;
    let unknown = match ctx.force(&content) {
        Ok(Value::Flex(..)) => true,
        Ok(Value::Ctor(id, args, ..)) if Some(id) == init => match args.last() {
            Some(value) => match ctx.quote(value) {
                Ok(term) => {
                    written_out = matches!(ctx.force(value), Ok(Value::Ctor(..)));
                    lus_core::zonk::has_unsolved_meta(ctx.cx(), term).is_some()
                }
                Err(ElabError::Core(CoreError::BadId)) => true,
                Err(error) => return Err(error),
            },
            None => false,
        },
        Ok(_) => false,
        // A term the undone statement made is gone with it.
        Err(ElabError::Core(CoreError::BadId)) => true,
        Err(error) => return Err(error),
    };
    if unknown {
        *asked = None;
        *spelled = written_out;
    }
    Ok(())
}

/// Writes a move around `body`, which is elaborated again under it.
///
/// The mend of a record asks each `tracked` field as a request
/// (`lang.md` 2.10), and that request may need a move of its own: the access
/// to a block that a record holds is mended from its pieces before the
/// record is. Such a move is asked before `body` is reached, so it belongs
/// to this scope and not to a statement around it: the mend is undone, the
/// move is written first, and `body` asks the mend again under it.
fn moved<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: Move<'r>,
    expected: &Value<'r>,
    body: Rest<'_, 'r>,
    retries: Retries,
) -> Elab<'r, TermId> {
    ctx.counts_mut().moves += 1;
    // Each move is charged to the work of the definition, however deep the
    // bindings it writes nest (`lang.md` 4.6).
    if ctx.cx().charge(lus_core::eval::SEARCH_STEP).is_err() {
        return Err(at_the_most_moves(made.error()));
    }
    // A move of an array that the statement wrote already was undone by
    // another of its requests: written again, the two would undo each other
    // without end.
    let written = place_of(ctx, &made)?;
    if written_before(ctx, &written)? {
        return Err(written_again(made.error()));
    }
    // A token taken apart or a content forgotten is written as a pattern
    // binding or a call is, and the statement is elaborated again under
    // it as it stands.
    if let Kind::Open { .. } | Kind::Forget { .. } | Kind::OpenContent { .. } = made.kind {
        ctx.memory().written.push(written);
        let mut again =
            |ctx: &mut Ctx<'_, 'r>| retried_at(ctx, Some(expected), &mut *body, retries);
        return write_move(ctx, &made, expected, &mut again);
    }
    // A token that came into scope inside what was undone is gone: the
    // move stands further in, or nowhere.
    let depth = ctx.depth();
    if made.tokens().iter().any(|token| token.root >= depth) {
        // A fact of two tokens that cannot be stated where they stand is
        // not stated: the statement is read again without it.
        if let Kind::Pair { fact, of, .. } = &made.kind {
            crate::facts::decline(ctx, *fact, of);
            return retried_at(ctx, Some(expected), body, retries);
        }
        return Err(ElabError::Move(Box::new(made)));
    }
    // A move on what a read through a `Frozen` gave cuts it: the read is
    // of a piece, and the pieces are looked at again under the move.
    let mut cut = Vec::new();
    for token in made.tokens() {
        let Ok((_, _, ty)) = crate::tokens::at_path(ctx, token.root, &token.steps, made.at) else {
            continue;
        };
        if let Some(part) = part_variable(ctx, &ty)? {
            cut.push(part);
        }
    }
    crate::memory::pieces_changed(ctx, &cut);
    let mut again = |ctx: &mut Ctx<'_, 'r>| retried_at(ctx, Some(expected), &mut *body, retries);
    if !matches!(made.kind, Kind::Mend(_) | Kind::MendArray { .. }) {
        ctx.memory().written.push(written);
        return make(ctx, &made, expected, &mut again);
    }
    // A mend may ask a move of its own before it is written: that one is
    // written first, and the mend is asked again under it. The mend counts
    // where it is written.
    let checkpoint = ctx.checkpoint();
    let mut reached = false;
    let outcome = make(ctx, &made, expected, &mut |ctx| {
        reached = true;
        ctx.memory().written.push(written.clone());
        again(ctx)
    });
    let mut first = match outcome {
        Err(ElabError::Move(first)) if !reached => first,
        other => return other,
    };
    let at = ctx.loc(first.at);
    undo(ctx, checkpoint, &first);
    first.at = ctx.origin_of_span(at.span);
    moved(ctx, *first, expected, body, retries)
}

/// Writes one move around what `body` makes. Nothing is frozen again
/// between the steps of the move. Under it, the pieces of each read through
/// a `Frozen` are looked at as the move left them, before `body` reads.
fn make<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    expected: &Value<'r>,
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let was = crate::memory::set_moving(ctx, 1);
    let made = write_move(ctx, made, expected, &mut |ctx| {
        let inside = crate::memory::set_moving(ctx, was);
        crate::memory::pieces_changed(ctx, &[]);
        let under = frozen_again(ctx, expected, &mut *body);
        crate::memory::set_moving(ctx, inside);
        under
    });
    crate::memory::set_moving(ctx, was);
    made
}

fn write_move<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    expected: &Value<'r>,
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    match &made.kind {
        Kind::Open { token, ctor } => crate::tokens::open(ctx, made, token, *ctor, expected, body),
        Kind::Forget { token } => crate::memory::forget(ctx, made, token, body),
        Kind::OpenContent { token } => {
            open_content(ctx, made, token, expected, &mut |ctx, _| body(ctx))
        }
        Kind::Case { plan } => crate::cases::split_by_case(ctx, made, plan, expected, body),
        Kind::Cut { token, to } => cut(ctx, made, token, to.as_ref(), expected, body),
        Kind::Mend(mended) => mend(ctx, made, mended, 0, expected, body),
        Kind::Split { token, parts } => split(ctx, made, token, parts.as_ref(), expected, body),
        Kind::Join { left, right } => join(ctx, made, left, right, expected, body),
        Kind::Pair {
            fact,
            of,
            left,
            right,
        } => crate::facts::state_pair(ctx, made.at, *fact, (left, right), of, expected, body),
        Kind::Spread { token } => {
            let spread = ctx.cx().signature().builtins().global(Known::MemorySpread);
            one_token(ctx, made, token, (spread, "spread"), &[], expected, body)
        }
        Kind::Gather { token } => {
            let gather = ctx.cx().signature().builtins().global(Known::MemoryGather);
            one_token(ctx, made, token, (gather, "gather"), &[], expected, body)
        }
        Kind::ForgetCells { token } => forget_cells(ctx, made, token, expected, body),
        Kind::CutRange { token, at } => {
            cut_range(ctx, made, token, at, expected, &mut |ctx, levels| {
                let [left, right] = levels else {
                    return Err(ElabError::Core(CoreError::Malformed));
                };
                inside_the_array(ctx, made, *left, &mut |ctx| {
                    inside_the_array(ctx, made, *right, &mut |ctx| {
                        back_of_back(ctx, made, *right, &mut *body)
                    })
                })
            })
        }
        Kind::CutCell { token, index, to } => {
            cut_cell(ctx, made, token, (index, to), expected, body)
        }
        Kind::MendArray { taken, at } => restore(ctx, made, *taken, at, 0, expected, body),
        Kind::Thaw { frozen } => thaw(ctx, made, frozen, expected, body),
        Kind::AsBytes { token } => as_bytes(ctx, made, token, expected, body),
        Kind::Empty {
            token,
            some,
            params,
        } => empty(ctx, made, token, (some, params), body),
        Kind::AsValue {
            token,
            cell,
            to,
            raw,
        } => as_value(
            ctx,
            made,
            token,
            (cell, to.as_ref(), raw.as_ref()),
            expected,
            body,
        ),
    }
}

/// Brings the content of the access `token`, no constructor, to `.Initialized` of
/// a value, in front of what `then` makes, which is given the access from
/// there on (`lang.md` 4.6). `full_content_is_initialized_filled_value` of the prelude takes the proof
/// that the content is full apart: its value, that the value is filled, and
/// that the content is `.Initialized` of it are bound, and the access is cast along
/// the last. The value is then a name, so a cut by field takes it apart, and
/// the fact that it is filled is in scope for a read of a cell inside it.
fn open_content<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    token: &Token,
    expected: &Value<'r>,
    then: &mut dyn FnMut(&mut Ctx<'_, 'r>, Token) -> Elab<'r, TermId>,
) -> Elab<'r, TermId> {
    let origin = made.at;
    let builtins = *ctx.cx().signature().builtins();
    let (Some(access), Some(init), Some(parts), Some(content_ty), Some(full)) = (
        builtins.global(Known::MemoryAccess),
        builtins.ctor(Known::PreludeContentInitialized),
        builtins.global(Known::PreludeFullContentIsInitializedFilledValue),
        builtins.type_con(Known::PreludeContent),
        builtins.type_con(Known::PreludeFull),
    ) else {
        return Err(made.error());
    };
    let (_, _, ty) = crate::tokens::at_path(ctx, token.root, &token.steps, origin)?;
    let Some(args) = crate::memory::arguments_of(ctx, &ty, access, 4)? else {
        return Err(made.error());
    };
    let [cell, at, content, _] = args.as_slice() else {
        return Err(made.error());
    };
    let place = address_text(ctx, at);
    let Some(proof) = crate::memory::opening(ctx, cell, content, origin)? else {
        return Err(made.error());
    };
    let held =
        lus_core::make::type_con_value(ctx.cx(), content_ty, ctx.cx().region().run(vec![*cell]));
    let full_ty = lus_core::make::type_con_value(
        ctx.cx(),
        full,
        ctx.cx().region().run(vec![*cell, *content]),
    );
    let entries = [
        ("content", Entry::Term(ctx.quote(content)?, held)),
        ("full", Entry::Term(proof, full_ty)),
    ];
    let called = crate::call::apply_named(ctx, parts, &entries, origin, OPEN_CONTENT)?;
    let labels = ["value", "filled", "same"].map(|field| format!("{place}.{field}"));
    let name = ctx.made_name(&format!("{place}.parts"));
    // The parts hold no token: what holds of the access is stated where the
    // access cast to `.Initialized(value)` comes into scope.
    crate::facts::quiet(ctx);
    with_tuple(
        ctx,
        (called.term, called.result),
        name,
        origin,
        expected,
        Some(&labels),
        &mut |ctx, levels| {
            let [value, _, same] = levels.as_slice() else {
                return Err(ElabError::Core(CoreError::Malformed));
            };
            let (path, _, ty) = crate::tokens::at_path(ctx, token.root, &token.steps, origin)?;
            let to = lus_core::make::ctor_value(
                ctx.cx(),
                init,
                ctx.cx().region().run(vec![*cell, Value::var(*value)]),
            );
            let proof = crate::memory::var(ctx, *same, origin)?;
            let Some((cast, cast_ty)) =
                crate::equal_types::cast_along(ctx, origin, path, &ty, (2, &to), proof)?
            else {
                return Err(made.error());
            };
            let loc = ctx.loc(origin);
            crate::tokens::used_by(ctx, path, loc, OPEN_CONTENT);
            let opened = crate::memory::Opened {
                cell: *cell,
                held: *content,
                now: to,
                proof: Value::var(*same),
            };
            let here = ctx.locals_len();
            let name = ctx.made_name(&place);
            let ty_term = ctx.quote(&cast_ty)?;
            let level = ctx.push_bound(None, name, cast_ty, None);
            let token = Token {
                root: level,
                steps: Vec::new(),
            };
            let rest =
                crate::memory::while_opened(ctx, opened, &mut |ctx| then(ctx, token.clone()));
            ctx.truncate_locals(here);
            Ok(binding(
                ctx,
                name,
                ty_term,
                Written::None,
                cast,
                rest?,
                origin,
            ))
        },
    )
}

/// The local variable an address is, or the text of the address. The cell
/// of a local is written by the name of the local, as the source writes
/// its address, `cell.pointer`: the other locals of that name, its value and
/// the token its write gave, are no part of an address.
fn address_text<'r>(ctx: &mut Ctx<'_, 'r>, at: &Value<'r>) -> String {
    let mut names = ctx.names().to_vec();
    let hidden = ctx.no_name();
    for (_, cell) in crate::memory::cell_levels(ctx) {
        let Some(&name) = names.get(cell.0 as usize) else {
            continue;
        };
        for (level, slot) in names.iter_mut().enumerate() {
            if *slot == name && level != cell.0 as usize {
                *slot = hidden;
            }
        }
    }
    ctx.show(at, &names)
}

// ---- a record in a cell ----------------------------------------------------------

/// The one constructor of the record a cell of this type holds, and whether
/// it is visible here. A tuple is always open, and a value with parameters
/// of its type left out is the record its value is (`lang.md` 2.3 and
/// 2.10). A variant is the record of the constructor its content states.
/// `None` for a cell that holds no record.
fn record_ctor<'r>(
    ctx: &mut Ctx<'_, 'r>,
    cell: &Value<'r>,
    (content, kept): (Option<&Value<'r>>, Option<CtorId>),
) -> Elab<'r, Option<Option<(CtorId, bool)>>> {
    if let Some(content) = content
        && lus_core::check::tokens::variant(ctx.cx(), cell, 0)?
    {
        let Some(Some(ctor)) =
            lus_core::check::tokens::stated_arm(ctx.cx(), cell, (content, kept), 0)?
        else {
            return Ok(None);
        };
        let Value::TypeCon(type_con, ..) = ctx.force(cell)? else {
            return Ok(None);
        };
        let visible = ctx.ctor_is_visible(type_con, ctor);
        return Ok(Some(Some((ctor, visible))));
    }
    let mut current = *cell;
    for _ in 0..crate::path::MAX_PATH {
        match ctx.force(&current)? {
            Value::TupleTy(closure, _) => {
                let binders = ctx
                    .cx()
                    .store()
                    .telescope(closure.telescope)
                    .ok_or(CoreError::BadId)?
                    .to_vec();
                if !lus_core::check::tokens::is_some_type(ctx.cx(), &binders) {
                    return Ok(Some(None));
                }
                // Which record the value is does not depend on what is left
                // out: a variable no scope holds stands for each.
                let mut env = closure.env;
                let Some((last, left)) = binders.split_last() else {
                    return Ok(None);
                };
                for _ in left {
                    env = env.push(ctx.cx().region(), Value::var(Lvl(u32::MAX)));
                }
                current = ctx.eval_in(&env, last.ty)?;
            }
            Value::TypeCon(type_con, ..) => {
                let Some(decl) = ctx.cx().signature().type_con(type_con) else {
                    return Ok(None);
                };
                let [only] = decl.ctors[..] else {
                    return Ok(None);
                };
                let visible = ctx.ctor_is_visible(type_con, only);
                return Ok(Some(Some((only, visible))));
            }
            _ => return Ok(None),
        }
    }
    Ok(None)
}

/// LUS4022: the access to a record, or its `Device`, is cut and mended only
/// where the constructor of the record is visible (`lang.md` 2.10, 2.9 and
/// 4.6). The message names the token as it is.
fn not_visible<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    (taken, cell): (Taken, &Value<'r>),
    at: &Value<'r>,
    what: &str,
) -> ElabError<'r> {
    let names = ctx.names();
    let shown = ctx.show(cell, &names);
    let place = address_text(ctx, at);
    let file = match ctx.force(cell) {
        Ok(Value::TypeCon(type_con, ..)) => crate::tokens::module_file(ctx, type_con),
        _ => String::new(),
    };
    let binder = &made.binder;
    let token = match taken {
        Taken::Access => format!("the access to `{place}`"),
        Taken::Device => format!("the `Device` of `{place}`"),
    };
    ElabError::of(
        Diagnostic::new(
            codes::OPENED_OUTSIDE_ITS_MODULE,
            ctx.loc(made.at),
            format!(
                "`{binder}` asks {token} {what}, and it holds a `{shown}`, which only `{file}` opens"
            ),
        )
        .with_data("binder", Data::str(binder))
        .with_data("content", Data::str(place))
        .with_data("module", Data::str(file)),
    )
}

/// LUS4022 for a path to a field of a record in a cell whose constructor is
/// not visible here: its access is not cut, so the cell of the field is not
/// reached (`lang.md` 2.10 and 2.9). `otherwise` is the error of a path to
/// a field the record does not have.
pub fn field_outside<'r>(
    ctx: &mut Ctx<'_, 'r>,
    cell: &Value<'r>,
    (place, field): (&str, lus_syntax::ast::Ident),
    otherwise: ElabError<'r>,
) -> ElabError<'r> {
    let Ok(Some(Some((_, false)))) = record_ctor(ctx, cell, (None, None)) else {
        return otherwise;
    };
    let names = ctx.names();
    let shown = ctx.show(cell, &names);
    let file = match ctx.force(cell) {
        Ok(Value::TypeCon(type_con, ..)) => crate::tokens::module_file(ctx, type_con),
        _ => String::new(),
    };
    let name = ctx.text(field.sym).to_string();
    ElabError::of(
        Diagnostic::new(
            codes::OPENED_OUTSIDE_ITS_MODULE,
            ctx.loc_of_span(field.span),
            format!(
                "the cell of `{name}` is inside `{place}`, a `{shown}`, which only `{file}` opens"
            ),
        )
        .with_data("binder", Data::str(name))
        .with_data("content", Data::str(place))
        .with_data("module", Data::str(file)),
    )
}

/// The variable a content is, when it is `.Initialized(v)` with `v` a variable of
/// a record type that nothing took apart yet: its level, its type and the
/// one constructor of that type.
fn content_variable<'r>(
    ctx: &mut Ctx<'_, 'r>,
    content: &Value<'r>,
) -> Elab<'r, Option<(Lvl, Value<'r>, CtorId)>> {
    let Some(value) = held_value(ctx, content)? else {
        return Ok(None);
    };
    let Value::Rigid(Head::Var(level), spine) = ctx.force(&value)? else {
        return Ok(None);
    };
    if !spine.is_empty() || ctx.cx().def(level).is_some() {
        return Ok(None);
    }
    // The value a local with an address was bound to moved into its cell,
    // and only names what the cell holds: taken apart it would be used
    // again (`lang.md` 2.10). The cut names its fields by projection.
    if crate::memory::cell_levels(ctx)
        .iter()
        .any(|(bound, _)| *bound == level)
    {
        return Ok(None);
    }
    let Some(ty) = ctx.local_at(level).map(|local| local.ty) else {
        return Ok(None);
    };
    let Value::TypeCon(type_con, ..) = ctx.force(&ty)? else {
        return Ok(None);
    };
    let Some(ctor) = crate::path::the_one_constructor(ctx, type_con) else {
        return Ok(None);
    };
    // Index unification defines the variable as the constructor, and gives
    // the equation of the index, where each index of its type is a variable
    // of the scope that nothing defines, each another one (`lang.md` 2.6).
    // Elsewhere it may leave an equation open, and the variable stands as it
    // was: the cut names its fields by projection then.
    let refines = ctx
        .cx()
        .signature()
        .ctor(ctor)
        .is_none_or(|decl| !decl.own_result_indices.is_empty());
    if refines && !indices_are_free_variables(ctx, &ty)? {
        return Ok(None);
    }
    Ok(Some((level, ty, ctor)))
}

/// Whether each index of a type, the arguments after its parameters, is a
/// variable of the scope that nothing defines, and no two are one: index
/// unification then defines each, and takes the value apart.
fn indices_are_free_variables<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, bool> {
    let Value::TypeCon(type_con, args, ..) = ctx.force(ty)? else {
        return Ok(false);
    };
    let Some(params) = ctx
        .cx()
        .signature()
        .type_con(type_con)
        .map(|decl| ctx.cx().store().telescope_len(decl.own_params) as usize)
    else {
        return Ok(false);
    };
    let mut seen = Vec::new();
    for index in args.iter().skip(params) {
        let Value::Rigid(Head::Var(level), spine) = ctx.force(index)? else {
            return Ok(false);
        };
        if !spine.is_empty() || ctx.cx().def(level).is_some() || seen.contains(&level) {
            return Ok(false);
        }
        seen.push(level);
    }
    Ok(true)
}

/// The cut by field of a token at a record (`Form::Cut`), around what
/// `body` makes. Of an access, the shell, one access for each field in the
/// program and each `tracked` field of the content come into scope with no
/// name (`lang.md` 2.10); a content that is a variable is taken apart
/// first, in a pattern binding the checker writes: from there on its fields
/// are what the cells hold. Of a `Device`, the `Device` of each field in
/// the program, at the part of the one that is cut (4.6): it has no
/// content, so there is no shell.
fn cut<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    token: &Token,
    to: Option<&Value<'r>>,
    expected: &Value<'r>,
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let origin = made.at;
    let loc = ctx.loc(origin);
    let (path, _, mut ty) = crate::tokens::at_path(ctx, token.root, &token.steps, origin)?;
    let Some(record) = at_record(ctx, &ty)? else {
        return Err(made.error());
    };
    match record_ctor(ctx, &record.cell, (record.content.as_ref(), None))? {
        None => return Err(made.error()),
        Some(Some((_, false))) => {
            let asked = to.unwrap_or(&record.at);
            return Err(not_visible(
                ctx,
                made,
                (record.taken, &record.cell),
                asked,
                "by field",
            ));
        }
        Some(_) => {}
    }
    if let Some(content) = &record.content
        && let Some((level, var_ty, ctor)) = content_variable(ctx, content)?
    {
        let term = crate::memory::var(ctx, level, origin)?;
        let text = ctx
            .local_at(level)
            .map(|local| ctx.text_of(local.name))
            .unwrap_or_default();
        return crate::matching::open_token(
            ctx,
            (term, &var_ty, &text),
            ctor,
            origin,
            expected,
            &mut |ctx| cut(ctx, made, token, to, expected, &mut *body),
        );
    }
    // A content that is no constructor is brought to `.Initialized` of a value
    // first, whose fields the cut gives the cells (`lang.md` 4.6).
    if let Some(content) = &record.content
        && crate::memory::opening(ctx, &record.cell, content, origin)?.is_some()
    {
        return open_content(ctx, made, token, expected, &mut |ctx, token| {
            cut(ctx, made, &token, to, expected, &mut *body)
        });
    }
    let mut term = path;
    if let Some(to) = to {
        let at_ty = crate::memory::ref_of(ctx, record.cell)?;
        let crate::memory::Same::Proved(proof) =
            crate::memory::same_address(ctx, to, &record.at, &at_ty, origin)?
        else {
            return Err(made.error());
        };
        let Some((cast, cast_ty)) =
            crate::equal_types::cast_along(ctx, origin, term, &ty, (1, to), proof)?
        else {
            return Err(made.error());
        };
        term = cast;
        ty = cast_ty;
    }
    let Some(record) = at_record(ctx, &ty)? else {
        return Err(made.error());
    };
    let place = address_text(ctx, &record.at);
    let parts = (&record.cell, &record.at, &record.part);
    let mut labels = Vec::new();
    match (
        pieces_of(ctx, made, parts, record.content.as_ref(), (None, None))?,
        &record.content,
    ) {
        (Ok(pieces), _) => labels.extend(
            pieces
                .iter()
                .map(|one| format!("{place}.{}", ctx.text_of(one.name))),
        ),
        (Err(Refused::HoldsNoPart(field)), Some(content)) => {
            return Err(holds_no_part(
                ctx,
                made,
                &record.cell,
                content,
                field,
                &place,
            ));
        }
        (Err(_), _) => return Err(made.error()),
    }
    // The shell comes last: its type names the tokens before it (`lang.md`
    // 2.10).
    if record.content.is_some() {
        labels.push(format!("the shell of {place}"));
    }
    let form = Form::Cut(term);
    let Ok(cut_ty) = form_judged(ctx, form)? else {
        return Err(made.error());
    };
    crate::tokens::used_by(ctx, path, loc, CUT);
    let form = ctx.cx_mut().store_mut().add_form(form);
    let value = ctx.add(Term::Form(form), origin);
    let name = ctx.made_name(&format!("{place}.cut"));
    with_tuple(
        ctx,
        (value, cut_ty),
        name,
        origin,
        expected,
        Some(&labels),
        &mut |ctx, _| body(ctx),
    )
}

/// Whether an unused `Device` in scope is at the address of a field of the
/// record at `at`, at any depth: the record was cut.
fn device_inside<'r>(ctx: &mut Ctx<'_, 'r>, at: &Value<'r>) -> Elab<'r, bool> {
    let Some(device) = Taken::Device.former(ctx) else {
        return Ok(false);
    };
    let mut same =
        |ctx: &mut Ctx<'_, 'r>, base: &Value<'r>| crate::call::converts_as_is(ctx, base, at);
    Ok(cut_below(ctx, (device, 3), Through::Fields, &mut same)?.is_some())
}

/// LUS4019: a content that holds a token with no part is not cut below
/// part 1 (`lang.md` 2.10).
fn holds_no_part<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    cell: &Value<'r>,
    content: &Value<'r>,
    field: u32,
    place: &str,
) -> ElabError<'r> {
    // The token the content holds, by the type of its field.
    let held = held_value(ctx, content).ok().flatten();
    let token = held.and_then(|value| {
        let forced = ctx.force(cell).ok()?;
        let fields = crate::path::fields_of(ctx, &forced, &value).ok()??;
        let found = fields.into_iter().find(|one| one.number == field)?;
        Some(crate::tokens::type_text(ctx, &found.ty))
    });
    let token = token.unwrap_or_else(|| "token".to_string());
    let former = token.split('(').next().unwrap_or(&token).to_string();
    let binder = &made.binder;
    ElabError::of(
        Diagnostic::new(
            codes::ACCESS_NOT_WHOLE,
            ctx.loc(made.at),
            format!(
                "`{binder}` asks a field of `{place}`, whose access is below part 1: the content holds a `{former}`, which has no part"
            ),
        )
        .with_data("binder", Data::str(binder))
        .with_data("token", Data::str(token)),
    )
}

/// What the cut of a token at the record at `at` gives for each field, or
/// why it is not cut: of an access holding `content`, or of a `Device`
/// where `content` is `None`. A `Device` gives the `Device` of the cell of
/// each field in the program and nothing else, and a record with none is
/// not cut: `made` fails. `stated` is the content of the shell of a mend,
/// which states the erased entries the cells are typed at (`lang.md` 2.10),
/// with the constructor the shell keeps beside an empty content; `None`
/// reads them off `content`.
fn pieces_of<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    (cell, at, part): (&Value<'r>, &Value<'r>, &Value<'r>),
    content: Option<&Value<'r>>,
    stated: (Option<&Value<'r>>, Option<CtorId>),
) -> Elab<'r, Result<Vec<CutPiece<'r>>, Refused>> {
    let taken = match content {
        Some(_) => Taken::Access,
        None => Taken::Device,
    };
    let former = taken.former(ctx).ok_or(ElabError::Core(CoreError::BadId))?;
    let args = match content {
        Some(content) => vec![*cell, *at, *content, *part],
        None => vec![*cell, *at, *part],
    };
    let whole = applied(ctx, former, args)?;
    let mut locals = ctx.scope_locals();
    let (cx, levels) = ctx.core_mut();
    if content.is_some() {
        return Ok(lus_core::check::tokens::cut_pieces(
            cx,
            levels,
            &mut locals,
            &whole,
            stated,
            0,
        )?);
    }
    match lus_core::check::tokens::device_pieces(cx, levels, &mut locals, &whole, 0) {
        Ok(pieces) => Ok(Ok(pieces
            .into_iter()
            .map(|(field, name, ty)| CutPiece {
                field,
                name,
                ty,
                cell: true,
                left_out: 0,
            })
            .collect())),
        Err(_) => Err(made.error()),
    }
}

/// What stands for one piece of a mend, or why nothing does.
enum Part<'r> {
    /// The token, as the mend takes it.
    Found(TermId, TermId),
    /// The cell of that field holds a record or an array that was cut: it
    /// is mended first.
    Before(First<'r>),
    /// The cell of that field holds a content of class `free` where it is
    /// asked empty: it is forgotten first.
    Forget(Unused<'r>),
    /// No token in scope is the piece.
    Gone(String),
    /// The cell of that field holds another content than the record has
    /// there: what it holds and what is asked.
    Differs(String, String, String),
}

/// The unused token of a declared former of `arity` arguments whose
/// address is `at`, by conversion.
fn token_at<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (former, arity): (Former, usize),
    at: &Value<'r>,
) -> Elab<'r, Option<(Unused<'r>, Vec<Value<'r>>)>> {
    for token in crate::tokens::unused(ctx)? {
        let Some(args) = arguments_of(ctx, &token.ty, former, arity)? else {
            continue;
        };
        let Some(address) = args.get(1) else {
            continue;
        };
        if crate::call::converts_as_is(ctx, address, at)? {
            return Ok(Some((token, args)));
        }
    }
    Ok(None)
}

/// The token in scope that is one piece of a mend of a token of `taken`:
/// the token at the cell of a field, of an access whose content is the one
/// the record has there, by conversion and then by a proof the token is
/// cast along; or the token a `tracked` field is, found as a request is
/// (`lang.md` 2.10). `empty` is true where the record is asked `.Uninitialized`.
fn piece<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    (taken, piece): (Taken, &CutPiece<'r>),
    place: &str,
    empty: bool,
    named: Option<&Value<'r>>,
) -> Elab<'r, Part<'r>> {
    let Some(former) = taken.former(ctx) else {
        return Err(made.error());
    };
    let origin = made.at;
    let field = ctx.text_of(piece.name);
    let text = format!("{place}.{field}");
    if !piece.cell {
        // The token the shell names is the one the field holds as the
        // content of the shell has it (`lang.md` 2.10).
        if let Some(named) = named
            && let Some(path) = named_token(ctx, named, origin)?
        {
            return Ok(Part::Found(path, path));
        }
        return Ok(
            match crate::tokens::meet(ctx, &text, &piece.ty, &[], origin)? {
                crate::tokens::Met::Found(term) => Part::Found(term, term),
                crate::tokens::Met::Gone(went) => Part::Gone(match went.is_empty() {
                    true => format!("no `{}` is in scope for its field `{field}`", {
                        crate::tokens::type_text(ctx, &piece.ty)
                    }),
                    false => went.join(", "),
                }),
            },
        );
    }
    let Some(wanted) = arguments_of(ctx, &piece.ty, former, taken.arity())? else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let Some(at) = wanted.get(1) else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let Some((token, args)) = token_at(ctx, (former, taken.arity()), at)? else {
        return Ok(match not_held(ctx, made, taken, at, &text)? {
            Ok(first) => Part::Before(first),
            Err(why) => Part::Gone(why),
        });
    };
    let (path, _, ty) = crate::tokens::at_path(ctx, token.root, &token.steps, origin)?;
    // A `Device` has no content to hold.
    let ([cell, _, content, _], Some(has)) = (wanted.as_slice(), args.get(2)) else {
        return Ok(Part::Found(path, path));
    };
    let held = crate::ctx::Ctx::force(ctx, has)?;
    // A cell held at the other of its two types is taken at the one the
    // mend asks first: an empty one at any values, a full one at the values
    // its content packs (`lang.md` 2.10).
    if let Some(held_cell) = args.first()
        && !crate::call::converts_as_is(ctx, held_cell, cell)?
        && let Some((some, params)) =
            crate::memory::taken_between(ctx, held_cell, &held, cell, origin)?
    {
        return Ok(Part::Before(First::Empty(Token::of(&token), some, params)));
    }
    if empty
        && held_value(ctx, &held)?.is_some()
        && crate::roles::class_here(ctx, cell)? == Class4::Many
    {
        return Ok(Part::Forget(token));
    }
    let content_ty = crate::equal_types::argument_type(ctx, &piece.ty, 2)?
        .ok_or(ElabError::Core(CoreError::Malformed))?;
    Ok(
        match same_by_proof(ctx, content, &held, &content_ty, origin)? {
            Rest4::Yes => Part::Found(path, path),
            Rest4::Cast(proof) => match cast_token(ctx, origin, path, &ty, (2, content), proof)? {
                Some((cast, _)) => Part::Found(cast, path),
                None => return Err(made.error()),
            },
            Rest4::Waits | Rest4::Differs => {
                let names = ctx.names();
                Part::Differs(field, ctx.show(&held, &names), ctx.show(content, &names))
            }
        },
    )
}

/// Whether a token in scope was cut from the array at `at`: a cell or a
/// range of it, at any depth. A record is mended from the cells of its
/// fields, and the cell of a field that is an array whose access was cut is
/// mended from its pieces first (`lang.md` 2.10 and 4.6).
fn cut_from_array<'r>(ctx: &mut Ctx<'_, 'r>, taken: Taken, at: &Value<'r>) -> Elab<'r, bool> {
    let former = taken.former(ctx).ok_or(ElabError::Core(CoreError::BadId))?;
    let mut same =
        |ctx: &mut Ctx<'_, 'r>, base: &Value<'r>| crate::call::converts_as_is(ctx, base, at);
    Ok(cut_below(ctx, (former, taken.arity()), Through::Arrays, &mut same)?.is_some())
}

/// The first address above an unused token of a former of `arity`
/// arguments, through the steps `through` names, at which `here` holds:
/// the record or the array a piece in scope was cut from (`lang.md` 4.6).
fn cut_below<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (former, arity): (Former, usize),
    through: Through,
    here: &mut dyn FnMut(&mut Ctx<'_, 'r>, &Value<'r>) -> Elab<'r, bool>,
) -> Elab<'r, Option<Value<'r>>> {
    for token in crate::tokens::unused(ctx)? {
        let Some(args) = arguments_of(ctx, &token.ty, former, arity)? else {
            continue;
        };
        let Some(address) = args.get(1) else {
            continue;
        };
        if let Some(found) = crate::address::above(ctx, address, through, &mut *here)? {
            return Ok(Some(found));
        }
    }
    Ok(None)
}

/// What stands at the address of a field whose token is not in scope: the
/// record in its cell was cut, and its shell or the `Device` of a field of
/// it is there; or the array in its cell was cut, and a cell or a range of
/// it is there. Each is mended first (`lang.md` 2.10 and 4.6). Otherwise,
/// why nothing is there, for the error. `text` writes the field.
fn not_held<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    taken: Taken,
    at: &Value<'r>,
    text: &str,
) -> Elab<'r, Result<First<'r>, String>> {
    let inner = match taken {
        Taken::Access => {
            let Some(shell) = ctx.cx().signature().builtins().global(Known::MemoryShell) else {
                return Err(made.error());
            };
            token_at(ctx, (Former::Global(shell), crate::memory::SHELL_ARITY), at)?.map(
                |(inner, _)| Mended::Access {
                    shell: Token::of(&inner),
                    asked: None,
                    params: Vec::new(),
                    spelled: false,
                },
            )
        }
        Taken::Device => device_inside(ctx, at)?.then_some(Mended::Device { at: *at }),
    };
    if let Some(inner) = inner {
        return Ok(Ok(First::Mend(inner)));
    }
    if cut_from_array(ctx, taken, at)? {
        return Ok(Ok(First::Cells(taken, *at)));
    }
    let former = taken.former(ctx).ok_or(ElabError::Core(CoreError::BadId))?;
    let went = crate::tokens::went_at(ctx, former, at)?;
    Ok(Err(match (went.is_empty(), taken) {
        (true, Taken::Access) => format!("no access to `{text}` is in scope"),
        (true, Taken::Device) => format!("no `Device` of `{text}` is in scope"),
        (false, _) => went.join(", "),
    }))
}

/// The unused token in scope that is `named`, a token a shell names, by
/// conversion: the path to it.
fn named_token<'r>(
    ctx: &mut Ctx<'_, 'r>,
    named: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<TermId>> {
    for token in crate::tokens::unused(ctx)? {
        let (path, _, _) = crate::tokens::at_path(ctx, token.root, &token.steps, origin)?;
        let value = ctx.eval(path)?;
        if crate::call::converts_as_is(ctx, &value, named)? {
            return Ok(Some(path));
        }
    }
    Ok(None)
}

/// Whether every piece of a mend of an access to this content is in scope
/// as it stands: each field holds what the content has there (`lang.md`
/// 2.10). A token does where any token of its type is, if its type is all
/// there is of it, and otherwise where it is the one the shell names, in
/// `named` by the order of such tokens. Nothing is taken.
fn holds_every_piece<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    pieces: &[CutPiece<'r>],
    place: &str,
    named: &[Value<'r>],
) -> Elab<'r, bool> {
    ctx.probe(|ctx| {
        let mut tokens = named.iter();
        for one in pieces {
            let found = match one.cell {
                true => matches!(
                    piece(ctx, made, (Taken::Access, one), place, false, None),
                    Ok(Part::Found(..))
                ),
                false
                    if lus_core::check::tokens::whole_by_type(
                        ctx.cx(),
                        ctx.depth(),
                        &one.ty,
                        0,
                    )? =>
                {
                    crate::tokens::holds(ctx, &one.ty)?
                }
                false => match tokens.next() {
                    Some(name) => named_token(ctx, name, made.at)?.is_some(),
                    None => false,
                },
            };
            if !found {
                return Ok(false);
            }
        }
        Ok(true)
    })
}

/// The mend by field of a token at a record (`Form::Mend`), around what
/// `body` makes: an access from its shell and its fields (`lang.md` 2.10),
/// a `Device` from the `Device`s of its fields, each at one part, which is
/// the part of what is mended (4.6). A field that is a record that was cut
/// is mended first; `nested` counts how deep.
fn mend<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    mended: &Mended<'r>,
    nested: u32,
    expected: &Value<'r>,
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    if nested >= MAX_MENDS || ctx.cx().charge(lus_core::eval::SEARCH_STEP).is_err() {
        return Err(at_the_most_mends(made.error()));
    }
    let origin = made.at;
    let loc = ctx.loc(origin);
    let (taken, shell, cell, at, part) = match mended {
        Mended::Access { shell, .. } => {
            let Some(shell_former) = ctx.cx().signature().builtins().global(Known::MemoryShell)
            else {
                return Err(made.error());
            };
            let (shell_term, _, shell_ty) =
                crate::tokens::at_path(ctx, shell.root, &shell.steps, origin)?;
            let Some(args) =
                arguments_of(ctx, &shell_ty, shell_former, crate::memory::SHELL_ARITY)?
            else {
                return Err(made.error());
            };
            let [cell, at, held, part, taken, kept] = args.as_slice() else {
                return Err(made.error());
            };
            let named = lus_core::check::tokens::shell_taken(ctx.cx(), taken, 0)?;
            let kept = lus_core::check::tokens::kept_arm(ctx.cx(), cell, kept, 0)?;
            let shell = Some((shell_term, *held, named.unwrap_or_default(), kept));
            (Taken::Access, shell, *cell, *at, *part)
        }
        Mended::Device { at } => {
            let at_ty = type_of(ctx, at)?;
            let Some(cell) = crate::memory::pointee(ctx, &at_ty)? else {
                return Err(made.error());
            };
            // The addresses of the fields do not depend on the part.
            let part = lus_core::check::tokens::whole(ctx.cx())?;
            (Taken::Device, None, cell, *at, part)
        }
    };
    let place = address_text(ctx, &at);
    let kept = shell.as_ref().and_then(|(_, _, _, kept)| *kept);
    let ctor = match record_ctor(ctx, &cell, (shell.as_ref().map(|(_, held, ..)| held), kept))? {
        None => return Err(made.error()),
        Some(Some((_, false))) => {
            return Err(not_visible(ctx, made, (taken, &cell), &at, "whole"));
        }
        Some(found) => found.map(|(ctor, _)| ctor),
    };
    let record = (&cell, &at, &part);
    // Where the request spelled a constructor with an unknown in it, the
    // whole is asked, no field is a token, and a statement follows, the
    // choice of the mend waits on it:
    // the erased fields the shell would keep are unknowns it may fix
    // (`lang.md` 2.10).
    let waits = match (&shell, mended) {
        (
            Some((_, held, _, _)),
            Mended::Access {
                asked: None,
                spelled: true,
                ..
            },
        ) if !ctx.memory().at_scope_end => {
            is_whole(ctx, &part)?
                && match pieces_of(ctx, made, record, Some(held), (Some(held), kept))? {
                    Ok(pieces) => pieces.iter().all(|one| one.cell),
                    Err(_) => false,
                }
        }
        _ => false,
    };
    // The content an access is mended to, and the tokens that building it
    // took, by the number of their field.
    let mut built: Vec<(u32, TermId)> = Vec::new();
    let mut target = None;
    if let (Some((_, held, named, _)), Mended::Access { asked, params, .. }) = (&shell, mended) {
        let found = match asked {
            Some(asked) => Ok((at_cell_type(ctx, &cell, asked)?, Vec::new())),
            None => mended_content(
                ctx,
                made,
                (record, ctor, kept, waits),
                (held, named),
                (&place, params),
            )?,
        };
        let content = match found {
            Ok((content, tokens)) => {
                built = tokens;
                content
            }
            Err(first) => return before(ctx, made, first, mended, nested, expected, body),
        };
        let same = crate::call::converts_as_is(ctx, &content, held)?;
        if !same && !is_whole(ctx, &part)? {
            return Err(another_content(ctx, made, &place, &part));
        }
        target = Some(content);
    }
    // The shell states the erased entries the cells are typed at (`lang.md`
    // 2.10), whatever the content mended to.
    let stated = shell.as_ref().map(|(_, held, ..)| *held);
    let named: Vec<Value> = shell
        .as_ref()
        .map(|(_, _, named, _)| named.clone())
        .unwrap_or_default();
    let mut names = named.iter();
    let pieces = match pieces_of(ctx, made, record, target.as_ref(), (stated.as_ref(), kept))? {
        Ok(pieces) => pieces,
        Err(_) => return Err(made.error()),
    };
    let empty = match &target {
        Some(target) => is_uninit(ctx, target)?,
        None => false,
    };
    let mut parts: Vec<TermId> = shell.iter().map(|(term, ..)| *term).collect();
    let mut taken_paths = parts.clone();
    for one in &pieces {
        let name = match one.cell {
            true => None,
            false if lus_core::check::tokens::whole_by_type(ctx.cx(), ctx.depth(), &one.ty, 0)? => {
                None
            }
            false => names.next(),
        };
        if let Some((_, term)) = built.iter().find(|(field, _)| *field == one.field) {
            parts.push(*term);
            continue;
        }
        match piece(ctx, made, (taken, one), &place, empty, name)? {
            Part::Found(term, path) => {
                parts.push(term);
                taken_paths.push(path);
            }
            Part::Before(first) => {
                return before(ctx, made, first, mended, nested, expected, body);
            }
            Part::Forget(token) => {
                let first = First::Forget(token);
                return before(ctx, made, first, mended, nested, expected, body);
            }
            Part::Gone(why) => {
                let binder = &made.binder;
                return Err(ElabError::of(
                    Diagnostic::new(
                        codes::NO_ACCESS_HERE,
                        loc,
                        format!(
                            "`{binder}` asks `{place}` whole, and a field of it is not here: {why}"
                        ),
                    )
                    .with_data("binder", Data::str(binder)),
                ));
            }
            Part::Differs(field, has, wanted) => {
                let binder = &made.binder;
                return Err(ElabError::of(
                    Diagnostic::new(
                        codes::EQUALITY_HOLE_FAILS,
                        loc,
                        format!(
                            "`{binder}` asks the field `{field}` of `{place}` to hold `{wanted}`, and its cell holds `{has}`"
                        ),
                    )
                    .with_data("left", Data::str(has))
                    .with_data("right", Data::str(wanted))
                    .with_data("field", Data::str(field)),
                ));
            }
        }
    }
    // The mend of an access is given its content, and the mend of a
    // `Device` the address of the record.
    let head = match &target {
        Some(target) => ctx.quote(target)?,
        None => ctx.quote(&at)?,
    };
    let range = ctx.cx_mut().store_mut().add_terms(&parts);
    // The proofs that wait on the statement after the mend.
    let postponed = std::mem::take(&mut ctx.memory().postponed);
    // An erased field still open is a binder that nothing answered
    // (`lang.md` 2.3), but where the choice waits on the statement after
    // the mend: the content is the one asked, and the mend is checked once
    // that statement is elaborated.
    let waits = waits && lus_core::zonk::has_unsolved_meta(ctx.cx(), head).is_some();
    let made_ty = match (waits, &target) {
        (true, Some(target)) => {
            let Some(access) = ctx.cx().signature().builtins().global(Known::MemoryAccess) else {
                return Err(made.error());
            };
            let former = lus_core::make::global_value(ctx.cx(), access)?;
            let args = ctx.cx().region().run(vec![cell, at, *target, part]);
            lus_core::eval::apply(ctx.cx(), former, args)?
        }
        _ => {
            // The mend is checked in one go, here (`lang.md` 2.10).
            if let Some(unknown) = lus_core::zonk::has_unsolved_meta(ctx.cx(), head) {
                return Err(ElabError::Unsolved(unknown));
            }
            let Ok(made_ty) = form_judged(ctx, Form::Mend(head, range))? else {
                return Err(made.error());
            };
            made_ty
        }
    };
    for path in taken_paths {
        crate::tokens::used_by(ctx, path, loc, MEND);
    }
    let here = ctx.locals_len();
    let name = ctx.made_name(&format!("{place}.{}", taken.what()));
    let ty = ctx.quote(&made_ty)?;
    ctx.push_bound(None, name, made_ty, None);
    let rest = body(ctx);
    ctx.truncate_locals(here);
    let rest = rest?;
    let head = match waits {
        true => checked_after(ctx, made, (head, range), &postponed, &place)?,
        false => head,
    };
    let form = ctx.cx_mut().store_mut().add_form(Form::Mend(head, range));
    let value = ctx.add(Term::Form(form), origin);
    Ok(binding(ctx, name, ty, Written::None, value, rest, origin))
}

/// The content of a mend that waited on the statement after it
/// (`lang.md` 2.10), checked where the mend stands once that statement is
/// elaborated: the fields the shell keeps took their default where the
/// statement ended (`compiler.md` 3.3), the proofs of the record are
/// decided, and the mend is checked in one go.
fn checked_after<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    (head, range): (TermId, lus_term::term::Range<TermId>),
    postponed: &[Postponed<'r>],
    place: &str,
) -> Elab<'r, TermId> {
    let origin = made.at;
    for one in postponed {
        decide_field(ctx, (one.name, &one.value, &one.ty), origin, place)?;
    }
    let depth = ctx.depth();
    let head = lus_core::zonk::zonk(ctx.cx_mut(), depth, head)?;
    if let Some(unknown) = lus_core::zonk::has_unsolved_meta(ctx.cx(), head) {
        return Err(ElabError::Unsolved(unknown));
    }
    let Ok(_) = form_judged(ctx, Form::Mend(head, range))? else {
        return Err(made.error());
    };
    Ok(head)
}

/// A content a record is mended to, with the tokens that building it took,
/// or a move that comes first.
type Content<'r> = Result<(Value<'r>, Vec<(u32, TermId)>), First<'r>>;

/// The content the access to a record is mended to where the request does
/// not fix it (`lang.md` 2.10): the content of the shell, `held`, where each
/// field holds what that content has; otherwise the constructor applied to
/// the fields as they are, with its erased fields found or decided, and the
/// tokens that building it took, by the number of their field. `params`
/// are the parameters the type of the cell leaves out, where the request
/// fixes them and not the content: the constructor is applied at those. A
/// mend to another content than the shell has asks part 1.
fn mended_content<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    (record, ctor, kept, waits): (
        (&Value<'r>, &Value<'r>, &Value<'r>),
        Option<CtorId>,
        Option<CtorId>,
        bool,
    ),
    (held, named): (&Value<'r>, &[Value<'r>]),
    (place, params): (&str, &[Option<Value<'r>>]),
) -> Elab<'r, Content<'r>> {
    let (cell, _, part) = record;
    // A request that fixes a parameter the type of the cell leaves out to
    // another value than the shell has asks another content.
    let others = asks_other_params(ctx, cell, held, params)?;
    if others && !is_whole(ctx, part)? {
        return Err(another_content(ctx, made, place, part));
    }
    let as_cut = !others
        && match pieces_of(ctx, made, record, Some(held), (Some(held), kept))? {
            Ok(pieces) => holds_every_piece(ctx, made, &pieces, place, named)?,
            Err(_) => false,
        };
    if as_cut {
        let content = packed_as_asked(ctx, record, held, params)?;
        return Ok(Ok((content.unwrap_or(*held), Vec::new())));
    }
    let empty = ctx
        .cx()
        .signature()
        .builtins()
        .ctor(Known::PreludeContentUninitialized)
        .map(|uninit| {
            lus_core::make::ctor_value(ctx.cx(), uninit, ctx.cx().region().run(vec![*cell]))
        })
        .ok_or(ElabError::Core(CoreError::BadId))?;
    let cells = match pieces_of(ctx, made, record, Some(&empty), (Some(held), kept))? {
        Ok(cells) => cells,
        Err(_) => return Err(made.error()),
    };
    Ok(
        match as_they_are(
            ctx,
            made,
            (cell, ctor),
            &cells,
            (place, params),
            (Some(held), waits),
        )? {
            Built::Empty => Ok((empty, Vec::new())),
            Built::Full(content, tokens) => Ok((content, tokens)),
            Built::Before(first) => Err(first),
        },
    )
}

/// The content of a shell, spelled as a request spells the content it asks:
/// a value of the full type, packed with the parameters the type of the cell
/// leaves out (`lang.md` 2.3).
///
/// A request asks `(items, self = ?v)` where the type of its result fixes
/// every parameter left out and leaves the value to be found. The shell
/// holds a variable, `held`, and a tuple is not its fields by conversion.
/// So the record is mended to the tuple of the parameters asked and of
/// `held.self`: each field holds what that content has, and the unknown is
/// then found as `held.self`. The content is another spelling than the one
/// of the shell, so this is the mend that asks part 1 (`lang.md` 2.10).
/// `None` where the request spells no tuple, where the shell holds one
/// already, or below part 1.
fn packed_as_asked<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (cell, _, part): (&Value<'r>, &Value<'r>, &Value<'r>),
    held: &Value<'r>,
    params: &[Option<Value<'r>>],
) -> Elab<'r, Option<Value<'r>>> {
    let Some(init) = ctx
        .cx()
        .signature()
        .builtins()
        .ctor(Known::PreludeContentInitialized)
    else {
        return Ok(None);
    };
    let Value::TupleTy(closure, _) = ctx.force(cell)? else {
        return Ok(None);
    };
    let binders = ctx
        .cx()
        .store()
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let Some((last, left)) = binders.split_last() else {
        return Ok(None);
    };
    if !lus_core::check::tokens::is_some_type(ctx.cx(), &binders) || params.len() != left.len() {
        return Ok(None);
    }
    let mut values: Vec<Value> = Vec::with_capacity(binders.len());
    for asked in params {
        match asked {
            Some(asked) => values.push(*asked),
            None => return Ok(None),
        }
    }
    let Some(value) = held_value(ctx, held)? else {
        return Ok(None);
    };
    let value = ctx.force(&value)?;
    if matches!(value, Value::Tuple(..)) || !is_whole(ctx, part)? {
        return Ok(None);
    }
    let number = u32::try_from(left.len()).unwrap_or(u32::MAX);
    values.push(lus_core::eval::project(ctx.cx(), value, number, last.name)?);
    let packed = Value::Tuple(
        Lazy::ready(ctx.cx().region(), *cell),
        ctx.cx().region().run(values),
    );
    Ok(Some(lus_core::make::ctor_value(
        ctx.cx(),
        init,
        ctx.cx().region().run(vec![*cell, packed]),
    )))
}

/// A content that a request asks, written at the type of the cell it is
/// asked of. The request wrote `.Uninitialized` and `.Initialized(v)` at the type its
/// callee names the cell by, which a generic callee was still finding where
/// it asked: `deallocate` names it `T`. The move is written where that statement
/// is undone, and nothing solves that unknown there. The content of a mend
/// is one of the cell the shell is of (`lang.md` 2.10), and that type is
/// known.
fn at_cell_type<'r>(
    ctx: &mut Ctx<'_, 'r>,
    cell: &Value<'r>,
    content: &Value<'r>,
) -> Elab<'r, Value<'r>> {
    let builtins = *ctx.cx().signature().builtins();
    Ok(match ctx.force(content)? {
        Value::Ctor(id, ..) if Some(id) == builtins.ctor(Known::PreludeContentUninitialized) => {
            lus_core::make::ctor_value(ctx.cx(), id, ctx.cx().region().run(vec![*cell]))
        }
        Value::Ctor(id, args, ..)
            if Some(id) == builtins.ctor(Known::PreludeContentInitialized) =>
        {
            match args.as_ref() {
                [_, value] => lus_core::make::ctor_value(
                    ctx.cx(),
                    id,
                    ctx.cx().region().run(vec![*cell, *value]),
                ),
                _ => *content,
            }
        }
        _ => *content,
    })
}

/// LUS4019: below part 1 a record is mended to the content of its shell
/// and to no other (`lang.md` 2.10).
fn another_content<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    place: &str,
    part: &Value<'r>,
) -> ElabError<'r> {
    let names = ctx.names();
    let shown = ctx.show(part, &names);
    let binder = &made.binder;
    ElabError::of(
        Diagnostic::new(
            codes::ACCESS_NOT_WHOLE,
            ctx.loc(made.at),
            format!(
                "`{binder}` asks `{place}` whole with another content than it was cut with, which needs part 1: {shown} is here"
            ),
        )
        .with_data("binder", Data::str(binder))
        .with_data("part", Data::str(shown)),
    )
}

/// Whether a request fixes a parameter that the type of the cell leaves
/// out to another value than the content of the shell has there.
fn asks_other_params<'r>(
    ctx: &mut Ctx<'_, 'r>,
    cell: &Value<'r>,
    held: &Value<'r>,
    params: &[Option<Value<'r>>],
) -> Elab<'r, bool> {
    if params.iter().all(Option::is_none) {
        return Ok(false);
    }
    let Value::TupleTy(closure, _) = ctx.force(cell)? else {
        return Ok(false);
    };
    let names: Vec<Name> = ctx
        .cx()
        .store()
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?
        .iter()
        .map(|binder| binder.name)
        .collect();
    let Some(value) = held_value(ctx, held)? else {
        return Ok(true);
    };
    for (at, (asked, name)) in params.iter().zip(names).enumerate() {
        let Some(asked) = asked else {
            continue;
        };
        let number = u32::try_from(at).unwrap_or(u32::MAX);
        let has = lus_core::eval::project(ctx.cx(), value, number, name)?;
        if !crate::call::converts_as_is(ctx, asked, &has)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// What comes before a mend.
enum First<'r> {
    /// The record in the cell of a field is mended.
    Mend(Mended<'r>),
    /// The array in the cell of a field is mended from its pieces.
    Cells(Taken, Value<'r>),
    /// The content of the cell of a field is forgotten.
    Forget(Unused<'r>),
    /// The empty cell of a field is taken at the other of its two types:
    /// the access, the some-type and the values of what it leaves out.
    Empty(Token, Value<'r>, Vec<Value<'r>>),
}

/// A mend after another move: the record or the array a field holds is
/// mended, or the content of a field is forgotten, and the mend is tried
/// again under it.
fn before<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    first: First<'r>,
    mended: &Mended<'r>,
    nested: u32,
    expected: &Value<'r>,
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let next = nested.saturating_add(1);
    let mut again = |ctx: &mut Ctx<'_, 'r>| mend(ctx, made, mended, next, expected, &mut *body);
    match first {
        First::Mend(inner) => mend(ctx, made, &inner, next, expected, &mut again),
        First::Cells(taken, at) => restore(ctx, made, taken, &at, 0, expected, &mut again),
        First::Forget(token) => crate::memory::forget(ctx, made, &Token::of(&token), &mut again),
        First::Empty(token, some, params) => empty(ctx, made, &token, (&some, &params), &mut again),
    }
}

/// What the fields of a record hold, as a content of the record.
enum Built<'r> {
    /// Every cell is `.Uninitialized`: so is the record.
    Empty,
    /// The constructor applied to the fields as they are: the content, and
    /// the token each `tracked` field took, by the number of its field.
    Full(Value<'r>, Vec<(u32, TermId)>),
    /// Another move comes first.
    Before(First<'r>),
}

/// The content a record has when it is mended from its fields as they are
/// (`lang.md` 2.10): the constructor applied to what the cells hold, with
/// each `tracked` field found and each erased field found or decided. A
/// record whose cells are all `.Uninitialized` is `.Uninitialized`. One with a cell
/// `.Uninitialized` beside a full one is no record: the error names the field.
fn as_they_are<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    (cell, ctor): (&Value<'r>, Option<CtorId>),
    cells: &[CutPiece<'r>],
    (place, params): (&str, &[Option<Value<'r>>]),
    (held, waits): (Option<&Value<'r>>, bool),
) -> Elab<'r, Built<'r>> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(access), Some(_)) = (
        builtins.global(Known::MemoryAccess),
        builtins.global(Known::MemoryShell),
    ) else {
        return Err(made.error());
    };
    let origin = made.at;
    let loc = ctx.loc(origin);
    // What each cell holds, `None` for `.Uninitialized`, and the type of the
    // cell its access states.
    let mut holds: Vec<(&CutPiece, Option<Value>, Value)> = Vec::with_capacity(cells.len());
    for one in cells {
        let Some(wanted) = arguments_of(ctx, &one.ty, access, 4)? else {
            return Err(ElabError::Core(CoreError::Malformed));
        };
        let (Some(cell_ty), Some(at)) = (wanted.first().copied(), wanted.get(1)) else {
            return Err(ElabError::Core(CoreError::Malformed));
        };
        let Some((_, args)) = token_at(ctx, (Former::Global(access), 4), at)? else {
            let field = ctx.text_of(one.name);
            let why = match not_held(ctx, made, Taken::Access, at, &format!("{place}.{field}"))? {
                Ok(first) => return Ok(Built::Before(first)),
                Err(why) => why,
            };
            let binder = &made.binder;
            return Err(ElabError::of(
                Diagnostic::new(
                    codes::NO_ACCESS_HERE,
                    loc,
                    format!(
                        "`{binder}` asks `{place}` whole, and a field of it is not here: {why}"
                    ),
                )
                .with_data("binder", Data::str(binder)),
            ));
        };
        let Some(content) = args.get(2) else {
            return Err(ElabError::Core(CoreError::Malformed));
        };
        let value = held_value(ctx, content)?;
        if value.is_none() && !is_uninit(ctx, content)? {
            return Err(made.error());
        }
        holds.push((one, value, cell_ty));
    }
    if holds.iter().all(|(_, value, _)| value.is_none()) && !holds.is_empty() {
        return Ok(Built::Empty);
    }
    if let Some((one, ..)) = holds.iter().find(|(_, value, _)| value.is_none()) {
        let field = ctx.text_of(one.name);
        let binder = &made.binder;
        return Err(ElabError::of(
            Diagnostic::new(
                codes::CELL_NOT_FULL,
                loc,
                format!(
                    "`{binder}` asks `{place}` whole, and `{place}.{field}` is uninit: a record is whole when each of its fields holds a value"
                ),
            )
            .with_data("path", Data::str(format!("{place}.{field}"))),
        ));
    }
    // The fields in the program are given, each as its cell holds it. A
    // cell whose type leaves other fields out holds them before the field.
    let mut terms: Vec<(String, TermId, Value)> = Vec::with_capacity(holds.len());
    for (one, value, cell_ty) in &holds {
        let Some(value) = value else {
            continue;
        };
        let value = match one.left_out {
            0 => *value,
            left => lus_core::eval::project(ctx.cx(), *value, left, one.name)?,
        };
        let term = ctx.quote(&value)?;
        // The type of what the cell holds; where the core cannot read it
        // off the value, a field of a call that is no term, the type of
        // the cell of a field that is all of its cell, as its access says.
        let ty = match crate::memory::type_of_value(ctx, &value) {
            Some(ty) => ty,
            None if one.left_out == 0 => *cell_ty,
            None => return Err(ElabError::Core(CoreError::Malformed)),
        };
        terms.push((ctx.text_of(one.name), term, ty));
    }
    let entries: Vec<(&str, Entry)> = terms
        .iter()
        .map(|(name, term, ty)| (name.as_str(), Entry::Term(*term, *ty)))
        .collect();
    let kept = match held {
        Some(held) => held_value(ctx, held)?,
        None => None,
    };
    let (value, tokens) = constructed(
        ctx,
        (cell, ctor),
        &entries,
        origin,
        (place, params),
        (kept.as_ref(), waits),
    )?;
    let init = builtins
        .ctor(Known::PreludeContentInitialized)
        .ok_or(ElabError::Core(CoreError::BadId))?;
    let content =
        lus_core::make::ctor_value(ctx.cx(), init, ctx.cx().region().run(vec![*cell, value]));
    Ok(Built::Full(content, tokens))
}

/// The value of a record of the type of a cell, with these fields given
/// and every other found: a constructor applied, a tuple, or a value with
/// the parameters of its type left out, which are found too (`lang.md` 2.3
/// and 4.6). It gives the value, and the token each `tracked` field took.
fn constructed<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (cell, ctor): (&Value<'r>, Option<CtorId>),
    entries: &[(&str, Entry<'r>)],
    origin: Origin,
    (place, params): (&str, &[Option<Value<'r>>]),
    (kept, waits): (Option<&Value<'r>>, bool),
) -> Elab<'r, (Value<'r>, Vec<(u32, TermId)>)> {
    let what = format!("the mend of `{place}`");
    let tokens_of = |ctx: &Ctx<'_, 'r>, given: &crate::call::Given| -> Vec<(u32, TermId)> {
        given
            .binders
            .iter()
            .zip(&given.terms)
            .enumerate()
            .filter(|(_, (binder, _))| {
                entries
                    .iter()
                    .all(|(name, _)| *name != ctx.text_of(binder.name))
                    && binder.written != Written::Ghost
            })
            .map(|(at, (_, term))| (u32::try_from(at).unwrap_or(u32::MAX), *term))
            .collect()
    };
    match ctx.force(cell)? {
        Value::TypeCon(type_con, args, at) => {
            let Some(ctor) = ctor else {
                return Err(ElabError::Core(CoreError::Malformed));
            };
            let decl = ctx
                .cx()
                .signature()
                .ctor(ctor)
                .copied()
                .ok_or(ElabError::Core(CoreError::BadId))?;
            // The fields stand under the parameters, which come first in the
            // arguments of the type, and never under an index (`lang.md`
            // 2.10).
            let params = ctx
                .cx()
                .signature()
                .type_con(type_con)
                .map(|owner| ctx.cx().store().telescope_len(owner.own_params) as usize)
                .ok_or(ElabError::Core(CoreError::BadId))?;
            let given_params = args
                .get(..params)
                .ok_or(ElabError::Core(CoreError::Malformed))?;
            let binders = Binders {
                results: Vec::new(),
                env: lus_core::eval::former_env(ctx.cx(), type_con, at)
                    .extend(ctx.cx().region(), given_params.iter().cloned()),
                telescope: decl.own_fields,
            };
            debug_assert_eq!(decl.type_con, type_con);
            let waiting = ctx.requests_len();
            let mut given = apply_binders(ctx, &binders, entries, origin, (&what, None))?;
            crate::tokens::settle_statement(ctx, waiting)?;
            let waiting = kept_by_the_shell(ctx, &binders, &mut given, (kept, waits), origin)?;
            decided_now(ctx, &given, origin, place, &waiting)?;
            let mut whole: Vec<Value> = given_params.to_vec();
            whole.extend(given.values.iter().cloned());
            let tokens = tokens_of(ctx, &given);
            let value = lus_core::make::ctor_value(ctx.cx(), ctor, ctx.cx().region().run(whole));
            if decl.own_result_indices.is_empty() {
                return Ok((value, tokens));
            }
            let value = at_the_index_of_the_cell(ctx, value, (cell, params), kept, origin, place)?;
            Ok((value, tokens))
        }
        Value::TupleTy(closure, _) => {
            let list = ctx
                .cx()
                .store()
                .telescope(closure.telescope)
                .ok_or(CoreError::BadId)?
                .to_vec();
            if !lus_core::check::tokens::is_some_type(ctx.cx(), &list) {
                let binders = Binders::of(&closure);
                let waiting = ctx.requests_len();
                let given = apply_binders(ctx, &binders, entries, origin, (&what, None))?;
                crate::tokens::settle_statement(ctx, waiting)?;
                decided_now(ctx, &given, origin, place, &[])?;
                let tokens = tokens_of(ctx, &given);
                let ty = Lazy::ready(ctx.cx().region(), *cell);
                return Ok((
                    Value::Tuple(ty, ctx.cx().region().run(given.values)),
                    tokens,
                ));
            }
            // The parameters left out are found from the fields.
            let Some((last, left)) = list.split_last() else {
                return Err(ElabError::Core(CoreError::Malformed));
            };
            let mut env = closure.env;
            let mut values = Vec::with_capacity(list.len());
            for (at, binder) in left.iter().enumerate() {
                // One that the request fixes is that one: the type of the
                // value that is asked says it.
                let value = match params.get(at) {
                    Some(Some(asked)) => *asked,
                    _ => {
                        let ty = ctx.eval_in(&env, binder.ty)?;
                        let was = ctx.set_erased(crate::ctx::ErasedAs::Argument);
                        let fresh = ctx.fresh_meta(&ty, origin);
                        ctx.set_position(was);
                        fresh?.1
                    }
                };
                env = env.push(ctx.cx().region(), value);
                values.push(value);
            }
            let inner = ctx.eval_in(&env, last.ty)?;
            let (value, tokens) = constructed(
                ctx,
                (&inner, ctor),
                entries,
                origin,
                (place, &[]),
                (None, false),
            )?;
            // A parameter that neither the request nor the fields fix is the
            // one the shell holds: what was cut is put back where it was
            // (`lang.md` 2.10).
            if let Some(kept) = kept {
                for (at, (binder, left)) in left.iter().zip(&values).enumerate() {
                    if !matches!(ctx.force(left)?, Value::Flex(..)) {
                        continue;
                    }
                    let number = u32::try_from(at).unwrap_or(u32::MAX);
                    let was = lus_core::eval::project(ctx.cx(), *kept, number, binder.name)?;
                    ctx.unify(origin, left, &was)?;
                }
            }
            values.push(value);
            let ty = Lazy::ready(ctx.cx().region(), *cell);
            let _: &Closure = &closure;
            Ok((Value::Tuple(ty, ctx.cx().region().run(values)), tokens))
        }
        _ => Err(ElabError::Core(CoreError::Malformed)),
    }
}

/// The constructor `value` a mend builds, of a type whose constructor
/// refines an index, as a value of the type of its cell (`lang.md` 2.10):
/// the constructor is at the index it fixes at its fields, and the cell at
/// the index of its type. An index the cell leaves to be found is the one the
/// fields fix. Any other that differs is an equation the mend owes where it
/// stands, decided by 3.1 and 3.2 with the hypotheses in scope, and the
/// content is the constructor cast along its proof (3.4); where it does not
/// hold, that is the error, at the place asked whole.
fn at_the_index_of_the_cell<'r>(
    ctx: &mut Ctx<'_, 'r>,
    value: Value<'r>,
    (cell, params): (&Value<'r>, usize),
    kept: Option<&Value<'r>>,
    origin: Origin,
    place: &str,
) -> Elab<'r, Value<'r>> {
    let found =
        crate::memory::type_of_value(ctx, &value).ok_or(ElabError::Core(CoreError::Malformed))?;
    if crate::call::converts_as_is(ctx, &found, cell)? {
        return Ok(value);
    }
    if !crate::equal_types::is_known(ctx, cell)? {
        ctx.unify(origin, &found, cell)?;
        return Ok(value);
    }
    let eq = ctx
        .cx()
        .signature()
        .builtins()
        .type_con(Known::PreludeEqual)
        .ok_or(ElabError::Core(CoreError::BadId))?;
    let (Value::TypeCon(_, have, ..), Value::TypeCon(_, want, ..)) =
        (ctx.force(&found)?, ctx.force(cell)?)
    else {
        return Err(ElabError::Core(CoreError::Malformed));
    };
    let mut term = ctx.quote(&value)?;
    let mut ty = found;
    for at in params..have.len().min(want.len()) {
        let (Some(from), Some(to)) = (have.get(at).copied(), want.get(at).copied()) else {
            return Err(ElabError::Core(CoreError::Malformed));
        };
        if crate::call::converts_as_is(ctx, &from, &to)? {
            continue;
        }
        let index_ty = crate::equal_types::argument_type(ctx, &ty, at)?
            .ok_or(ElabError::Core(CoreError::Malformed))?;
        let goal = lus_core::make::type_con_value(
            ctx.cx(),
            eq,
            ctx.cx().region().run(vec![index_ty, from, to]),
        );
        let asked = match ctx.ask(&goal, origin)? {
            crate::holes::Asked::Proved(proof) => crate::holes::Asked::Proved(proof),
            // The content the shell holds is of the type of the cell: its
            // one constructor fixes the index (`lang.md` 2.10).
            other => match index_by_its_one_case(ctx, kept, (at, &from, &to), origin)? {
                Some(proof) => crate::holes::Asked::Proved(proof),
                None => other,
            },
        };
        let proof = match asked {
            crate::holes::Asked::Proved(proof) => proof,
            crate::holes::Asked::Waits(_) => {
                let term = crate::expr::check_against(ctx, term, &ty, cell, origin)?;
                return ctx.eval(term);
            }
            crate::holes::Asked::Refuted(error) => {
                let mut found = crate::holes::diagnostic(ctx.loc(origin), &error);
                found.message = format!(
                    "`{place}` is asked whole, and its constructor fixes another index than its cell has: {}",
                    error.message
                );
                return Err(ElabError::of(found));
            }
        };
        let Some((made, made_ty)) =
            crate::equal_types::cast_along(ctx, origin, term, &ty, (at, &to), proof)?
        else {
            return Err(ElabError::Core(CoreError::Malformed));
        };
        term = made;
        ty = made_ty;
    }
    ctx.eval(term)
}

/// The proof of the equation of the index `at` that a mend owes, `from`
/// at the cell's `to` (`lang.md` 2.10), where `held`, the content of the
/// shell, is a local that nothing took apart and `from` is the index its
/// one constructor fixes at its fields. `held` is of the type of the cell,
/// so the equation holds by cases with one case, as Lean's `cases` and
/// Rocq's `dependent destruction` give it. The indices are generalized
/// first, so that index unification defines each in the branch:
///
/// `(function (i..., y: T(params, i...)) { match y return
/// Equal(f(y.fields), i) { .C(fields) { proof } } })(indices, held)`
///
/// and the branch is decided by 3.1 and 3.2 there. `None` where `held` is
/// not such a local, or the branch is not decided.
///
/// # Cost
///
/// One `match` with one branch and the decision of its goal, at a mend
/// whose equation the hypotheses in scope do not prove.
fn index_by_its_one_case<'r>(
    ctx: &mut Ctx<'_, 'r>,
    held: Option<&Value<'r>>,
    (at, from, to): (usize, &Value<'r>, &Value<'r>),
    origin: Origin,
) -> Elab<'r, Option<TermId>> {
    let Some(held) = held else {
        return Ok(None);
    };
    let Value::Rigid(Head::Var(level), spine) = ctx.force(held)? else {
        return Ok(None);
    };
    if !spine.is_empty() {
        return Ok(None);
    }
    let Some(local) = ctx.local_at(level).cloned() else {
        return Ok(None);
    };
    let Value::TypeCon(type_con, applied, mention) = ctx.force(&local.ty)? else {
        return Ok(None);
    };
    let Some(decl) = ctx.cx().signature().type_con(type_con).cloned() else {
        return Ok(None);
    };
    let [ctor] = decl.ctors.as_slice() else {
        return Ok(None);
    };
    let ctor = *ctor;
    let params = ctx.cx().store().telescope_len(decl.own_params) as usize;
    let (Some(index), Some(place)) = (applied.get(at).copied(), at.checked_sub(params)) else {
        return Ok(None);
    };
    if !crate::call::converts_as_is(ctx, &index, to)? {
        return Ok(None);
    }
    let Some(index_ty) = crate::equal_types::argument_type(ctx, &local.ty, at)? else {
        return Ok(None);
    };
    let given: Vec<Value<'r>> = applied.iter().take(params).copied().collect();
    let indices: Vec<Value<'r>> = applied.iter().skip(params).copied().collect();
    let binders = crate::matching::field_binders(ctx, ctor)?;
    let Some(term) = ctx.cx().signature().ctor(ctor).and_then(|decl| {
        ctx.cx()
            .store()
            .terms(decl.own_result_indices)
            .get(place)
            .copied()
    }) else {
        return Ok(None);
    };
    let Some(index_binders) = ctx
        .cx()
        .store()
        .telescope(decl.own_indices)
        .map(<[_]>::to_vec)
    else {
        return Ok(None);
    };
    // The index the constructor fixes at `fields`.
    let fixed_at = |ctx: &mut Ctx<'_, 'r>, fields: Vec<Value<'r>>| -> Elab<'r, Value<'r>> {
        let env = lus_core::eval::former_env(ctx.cx(), type_con, mention)
            .extend(ctx.cx().region(), given.iter().cloned())
            .extend(ctx.cx().region(), fields);
        ctx.eval_in(&env, term)
    };
    // The same at the fields of `of`, read by projection.
    let by_projection = |ctx: &mut Ctx<'_, 'r>, of: Value<'r>| -> Elab<'r, Value<'r>> {
        let mut fields = Vec::with_capacity(binders.len());
        for (number, binder) in binders.iter().enumerate() {
            let number = u32::try_from(number).unwrap_or(u32::MAX);
            fields.push(lus_core::eval::project(ctx.cx(), of, number, binder.name)?);
        }
        fixed_at(ctx, fields)
    };
    let here_fixed = by_projection(ctx, *held)?;
    if !crate::call::converts_as_is(ctx, &here_fixed, from)? {
        return Ok(None);
    }
    let eq = ctx
        .cx()
        .signature()
        .builtins()
        .type_con(Known::PreludeEqual)
        .ok_or(ElabError::Core(CoreError::BadId))?;
    // The binders of the function: each index, then a value of the type
    // at them. They are opened once to write the type of the function,
    // which stands outside them, and once more for its body.
    let depth = ctx.depth();
    let here = ctx.locals_len();
    let name = ctx.made_name(&format!("{}.case", ctx.text_of(local.name)));
    let open = |ctx: &mut Ctx<'_, 'r>| -> Elab<'r, (Vec<lus_term::term::Binder>, Lvl, Value<'r>)> {
        let mut env = lus_core::eval::former_env(ctx.cx(), type_con, mention)
            .extend(ctx.cx().region(), given.iter().cloned());
        let mut telescope = Vec::with_capacity(index_binders.len().saturating_add(1));
        let mut opened = Vec::with_capacity(index_binders.len());
        for binder in &index_binders {
            let ty = ctx.eval_in(&env, binder.ty)?;
            let ty_term = ctx.quote(&ty)?;
            let level = ctx.push_bound(None, binder.name, ty, None);
            telescope.push(lus_term::term::Binder::new(
                binder.name,
                ty_term,
                Written::Ghost,
                false,
            ));
            env = env.push(ctx.cx().region(), Value::var(level));
            opened.push(Value::var(level));
        }
        let index = opened
            .get(place)
            .copied()
            .ok_or(ElabError::Core(CoreError::Malformed))?;
        let mut args = given.clone();
        args.extend(opened.iter().copied());
        let value_ty = Value::TypeCon(type_con, ctx.cx().region().run(args), mention);
        let value_ty_term = ctx.quote(&value_ty)?;
        let value = ctx.push_bound(None, name, value_ty, None);
        telescope.push(lus_term::term::Binder::new(
            name,
            value_ty_term,
            Written::Ghost,
            false,
        ));
        Ok((telescope, value, index))
    };
    // What the function proves of a value `of` at the index `index`.
    let says = |ctx: &mut Ctx<'_, 'r>, fixed: Value<'r>, index: Value<'r>| -> Value<'r> {
        lus_core::make::type_con_value(
            ctx.cx(),
            eq,
            ctx.cx().region().run(vec![index_ty, fixed, index]),
        )
    };
    let made: Elab<'r, Option<TermId>> = (|ctx: &mut Ctx<'_, 'r>| {
        let (telescope, value, index) = open(ctx)?;
        let of_value = by_projection(ctx, Value::var(value))?;
        let result = says(ctx, of_value, index);
        let result = ctx.quote(&result)?;
        ctx.truncate_locals(here);
        let telescope = ctx.cx_mut().store_mut().add_telescope(&telescope);
        let pi = ctx.add(
            Term::Pi(telescope, result, lus_term::term::PiClass::Zero),
            origin,
        );
        let pi = ctx.eval(pi)?;
        let (_, value, index) = open(ctx)?;
        let itself = ctx.no_name();
        ctx.push_self_function(None, itself, pi, crate::ctx::SelfFunction::Local);
        let under = ctx.depth();
        // The motive, under the value taken apart.
        let of_x = by_projection(ctx, Value::var(under))?;
        let motive = says(ctx, of_x, index);
        let motive = lus_core::quote::quote(
            ctx.cx_mut(),
            Lvl(under.0.saturating_add(1)),
            &motive,
            lus_core::quote::QuoteMode::Folded,
        )?;
        let count = binders.len();
        let mut inside = |ctx: &mut Ctx<'_, 'r>| -> Elab<'r, Option<TermId>> {
            // The fields of the branch come first after `under`.
            let fields = (0..count)
                .map(|at| Value::var(Lvl(under.0.saturating_add(at as u32))))
                .collect();
            let fixed = fixed_at(ctx, fields)?;
            let goal = says(ctx, fixed, index);
            Ok(match ctx.ask(&goal, origin)? {
                crate::holes::Asked::Proved(proof) => Some(proof),
                _ => None,
            })
        };
        let Some(branch) = crate::matching::checker_branch(ctx, value, ctor, origin, &mut inside)?
        else {
            return Ok(None);
        };
        let crate::matching::CheckerBranch {
            names,
            hypotheses,
            trace,
            made,
        } = branch;
        let Some(body) = made else {
            return Ok(None);
        };
        let names = ctx.cx_mut().store_mut().add_names(&names);
        let hypotheses = ctx.cx_mut().store_mut().add_telescope(&hypotheses);
        let trace = ctx.cx_mut().store_mut().add_steps(&trace);
        let branches = ctx
            .cx_mut()
            .store_mut()
            .add_branches(&[lus_term::term::BranchData {
                trace,
                ctor: Some(ctor),
                names,
                hypotheses,
                body,
            }]);
        // The value taken apart is the last binder; the function itself
        // comes after it.
        let scrutinee = ctx.add(Term::Var(lus_term::ids::Ix(1)), origin);
        let motive_name = ctx.no_name();
        let id = ctx
            .cx_mut()
            .store_mut()
            .add_match(lus_term::term::MatchData {
                omitted: lus_term::term::Range::empty(),
                scrutinee,
                type_con: Some(type_con),
                motive_name,
                motive,
                branches,
                default: None,
                place: None,
                of: None,
                respects: None,
            });
        let body = ctx.add(Term::Match(id), origin);
        let fix = ctx.cx_mut().store_mut().add_fix(lus_term::term::FixData {
            name,
            kind: lus_term::term::FixKind::Function,
            telescope,
            result,
            body,
            unfold: lus_term::term::Unfold::Transparent,
        });
        Ok(Some(fix_term(ctx, fix, origin)))
    })(ctx);
    ctx.truncate_locals(here);
    debug_assert_eq!(ctx.depth(), depth);
    let Some(function) = made? else {
        return Ok(None);
    };
    let mut args = Vec::with_capacity(indices.len().saturating_add(1));
    for one in &indices {
        args.push(ctx.quote(one)?);
    }
    args.push(ctx.quote(held)?);
    let args = ctx.cx_mut().store_mut().add_terms(&args);
    Ok(Some(ctx.add(Term::App(function, args), origin)))
}

/// The term of the local function `fix`.
fn fix_term<'r>(ctx: &mut Ctx<'_, 'r>, fix: lus_term::ids::FixId, origin: Origin) -> TermId {
    ctx.add(Term::Fix(fix), origin)
}

/// The erased fields of the record a mend builds that the shell keeps
/// (`lang.md` 2.10): each one whose type, at the content of the shell, is
/// the type it has now. One still open takes the shell's value. A
/// proposition of the record (2.3), which nothing else in the record
/// mentions, takes the shell's proof even where the record decided one
/// already: any proof of the type stands where another did, and the shell's
/// is the one the program named. A field that holds data keeps what fixed
/// it.
fn kept_by_the_shell<'r>(
    ctx: &mut Ctx<'_, 'r>,
    binders: &Binders<'r>,
    given: &mut crate::call::Given<'r>,
    (kept, waits): (Option<&Value<'r>>, bool),
    origin: Origin,
) -> Elab<'r, Vec<usize>> {
    let mut waiting = Vec::new();
    let Some(kept) = kept else {
        return Ok(waiting);
    };
    let list = given.binders.clone();
    // The fields of the content of the shell: the arguments of the
    // constructor where it is written out, after the parameters of the type.
    // A record whose constructor refines an index is not always taken apart
    // by a binding, since index unification may leave an equation open: its
    // fields are its projections, as a record is its fields (`lang.md` 2.10).
    let fields: Vec<Value> = match ctx.force(kept)? {
        Value::Ctor(_, held, ..) => {
            let Some(first) = held.len().checked_sub(list.len()) else {
                return Ok(waiting);
            };
            held.get(first..).unwrap_or_default().to_vec()
        }
        _ if !refines_an_index(ctx, kept)? => return Ok(waiting),
        whole => {
            let mut fields = Vec::with_capacity(list.len());
            for (at, binder) in list.iter().enumerate() {
                let number = u32::try_from(at).unwrap_or(u32::MAX);
                fields.push(lus_core::eval::project(
                    ctx.cx(),
                    whole,
                    number,
                    binder.name,
                )?);
            }
            fields
        }
    };
    for (at, binder) in list.iter().enumerate() {
        let (Some(value), Some(ty)) = (given.values.get(at).cloned(), given.types.get(at).cloned())
        else {
            continue;
        };
        if binder.written != Written::Ghost
            && !matches!(crate::roles::class_here(ctx, &ty), Ok(Class4::Zero))
        {
            continue;
        }
        let Some(was) = fields.get(at).cloned() else {
            continue;
        };
        let before = fields.get(..at).unwrap_or_default();
        let env = binders
            .env
            .extend(ctx.cx().region(), before.iter().cloned());
        let was_ty = ctx.eval_in(&env, binder.ty)?;
        if !crate::call::converts_as_is(ctx, &was_ty, &ty)? {
            continue;
        }
        let term = ctx.quote(&value)?;
        if lus_core::zonk::has_unsolved_meta(ctx.cx(), term).is_some() {
            // Where the content asked is not known, the statement after the
            // mend may fix the field: it waits for that, and is the shell's
            // where nothing fixes it (`lang.md` 2.10).
            match waits {
                true => {
                    ctx.wait_on(
                        vec![value],
                        origin,
                        crate::ctx::Waiter::Kept {
                            field: value,
                            kept: was,
                        },
                    );
                    waiting.push(at);
                }
                false => ctx.unify(origin, &value, &was)?,
            }
            continue;
        }
        if crate::call::is_proposition(ctx, binders, &list, at, &ty)?
            && !crate::call::converts_as_is(ctx, &value, &was)?
        {
            let shell = ctx.quote(&was)?;
            if let (Some(slot), Some(term)) = (given.values.get_mut(at), given.terms.get_mut(at)) {
                *slot = was;
                *term = shell;
            }
        }
    }
    Ok(waiting)
}

/// Whether `value` is of a type whose one constructor refines an index.
fn refines_an_index<'r>(ctx: &mut Ctx<'_, 'r>, value: &Value<'r>) -> Elab<'r, bool> {
    let Some(ty) = crate::memory::type_of_value(ctx, value) else {
        return Ok(false);
    };
    let Value::TypeCon(type_con, ..) = ctx.force(&ty)? else {
        return Ok(false);
    };
    let signature = ctx.cx().signature();
    Ok(signature
        .type_con(type_con)
        .is_some_and(|decl| match decl.ctors.as_slice() {
            [only] => signature
                .ctor(*only)
                .is_some_and(|ctor| !ctor.own_result_indices.is_empty()),
            _ => false,
        }))
}

/// Decides each proof a mend leaves to the checker where the mend stands
/// (`lang.md` 2.10): the record is checked in one go, where the whole is
/// asked, and a field that does not hold is the error there, by its name.
/// A goal that still mentions an unknown is decided with the holes of the
/// definition.
fn decided_now<'r>(
    ctx: &mut Ctx<'_, 'r>,
    given: &crate::call::Given<'r>,
    origin: Origin,
    place: &str,
    waiting: &[usize],
) -> Elab<'r, ()> {
    for ((binder, value), ty) in given.binders.iter().zip(&given.values).zip(&given.types) {
        // A goal that mentions a field that waits is decided where the mend
        // stands, once the statement after it is elaborated.
        if !waiting.is_empty() {
            let goal = ctx.quote(ty)?;
            if lus_core::zonk::has_unsolved_meta(ctx.cx(), goal).is_some() {
                let postponed = Postponed {
                    name: binder.name,
                    value: *value,
                    ty: *ty,
                };
                ctx.memory().postponed.push(postponed);
                continue;
            }
        }
        decide_field(ctx, (binder.name, value, ty), origin, place)?;
    }
    // An erased field still open, at a type that holds no unknown, is a
    // binder that no hypothesis in scope answered (`lang.md` 2.3), but one
    // that waits on the statement after the mend.
    for (at, ((binder, value), ty)) in given
        .binders
        .iter()
        .zip(&given.values)
        .zip(&given.types)
        .enumerate()
    {
        if waiting.contains(&at) {
            continue;
        }
        let (term, ty_term) = (ctx.quote(value)?, ctx.quote(ty)?);
        if lus_core::zonk::has_unsolved_meta(ctx.cx(), term).is_none() {
            continue;
        }
        if lus_core::zonk::has_unsolved_meta(ctx.cx(), ty_term).is_some() {
            continue;
        }
        let field = ctx.text_of(binder.name);
        let names = ctx.names();
        let shown = ctx.show(ty, &names);
        let loc = ctx.loc(origin);
        return Err(ElabError::of(
            Diagnostic::new(
                codes::CANNOT_INFER,
                loc,
                format!(
                    "the field `{field}` of `{place}`, where the record is asked whole: no hypothesis in scope is a `{shown}`; write the record with `{field} = ...`"
                ),
            )
            .with_data("field", Data::str(field))
            .with_data("type", Data::str(shown)),
        ));
    }
    Ok(())
}

/// A proof of a record whose mend waits on the statement after it
/// (`lang.md` 2.10): the name of its field, the unknown that stands for it,
/// and its type.
#[derive(Clone)]
pub(crate) struct Postponed<'r> {
    name: Name,
    value: Value<'r>,
    ty: Value<'r>,
}

/// Decides the proof `value` of the field `name` of the record a mend
/// builds, at `ty`, where it is still open and a hole decides it
/// ([`decided_now`]).
fn decide_field<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (name, value, ty): (Name, &Value<'r>, &Value<'r>),
    origin: Origin,
    place: &str,
) -> Elab<'r, ()> {
    if !matches!(ctx.force(value)?, Value::Flex(..)) {
        return Ok(());
    }
    // The goal as it is written: forced, `4 < n` is the body of `<`, a
    // `match` that no hole decides, where 3.1 decides the comparison.
    let ty = *ty;
    if crate::holes::decides_a_hole(ctx.cx(), &ty, 0).is_none() {
        return Ok(());
    }
    match ctx.ask(&ty, origin)? {
        crate::holes::Asked::Proved(proof) => {
            let proof = ctx.eval(proof)?;
            ctx.unify(origin, &proof, value)?;
        }
        crate::holes::Asked::Waits(_) => {}
        crate::holes::Asked::Refuted(error) => {
            let field = ctx.text_of(name);
            let loc = ctx.loc(origin);
            let mut found = crate::holes::diagnostic(loc, &error);
            found.message = format!(
                "the field `{field}` of `{place}` does not hold where the record is asked whole: {}",
                error.message
            );
            return Err(ElabError::of(found.with_data("field", Data::str(field))));
        }
    }
    Ok(())
}

// ---- parts -----------------------------------------------------------------------

/// What is left of the part `held` when the part `wanted` is taken of it,
/// when `held` is more: the difference of two literals, the other part of
/// a sum that `wanted` is one part of, or the other half where `wanted` is
/// the half of `held` (`lang.md` 4.6). `None` when
/// `held` is not known to be more.
pub fn rest_of<'r>(
    ctx: &mut Ctx<'_, 'r>,
    wanted: &Value<'r>,
    held: &Value<'r>,
) -> Elab<'r, Option<Value<'r>>> {
    let literal = |ctx: &mut Ctx<'_, 'r>, value: &Value<'r>| -> Elab<'r, Option<Rational>> {
        Ok(lus_core::part::value(ctx.cx(), value, 0)?)
    };
    if let (Some(asked), Some(here)) = (literal(ctx, wanted)?, literal(ctx, held)?) {
        let rest = here.add(&asked.negate());
        let builtins = *ctx.cx().signature().builtins();
        return Ok(lus_core::part::of_rational(
            ctx.cx().region(),
            &builtins,
            &rest,
        ));
    }
    // The functions of parts are read as they are called, before they
    // unfold.
    let call = |ctx: &Ctx<'_, 'r>,
                value: &Value<'r>,
                id: Option<GlobalId>|
     -> Elab<'r, Option<Vec<Value<'r>>>> {
        Ok(call_of(ctx, value)?
            .filter(|(found, _)| Some(*found) == id)
            .map(|(_, args)| args))
    };
    let part_sum = ctx.cx().signature().builtins().global(Known::MemoryPartSum);
    if let Some(args) = call(ctx, held, part_sum)?
        && let [one, other] = args.as_slice()
    {
        if crate::call::converts_as_is(ctx, wanted, one)? {
            return Ok(Some(*other));
        }
        if crate::call::converts_as_is(ctx, wanted, other)? {
            return Ok(Some(*one));
        }
    }
    // The half of what is held leaves the other half.
    let part_half = ctx
        .cx()
        .signature()
        .builtins()
        .global(Known::MemoryPartHalf);
    if let Some(args) = call(ctx, wanted, part_half)?
        && let [whole] = args.as_slice()
        && crate::call::converts_as_is(ctx, whole, held)?
    {
        return Ok(Some(*wanted));
    }
    Ok(None)
}

/// A token of the library that is split and joined by part (`lang.md`
/// 4.6), with the two moves that do it. Its part is the last argument of
/// its type, and every argument before it says which token it is.
#[derive(Clone, Copy)]
pub struct Parted {
    /// `split_part`, `split_allocation`, `split_stake`, `split_device` or
    /// `split_seen`, when it is declared.
    split: Option<lus_term::ids::GlobalId>,
    /// The join that goes with it.
    join: Option<lus_term::ids::GlobalId>,
    /// The two, as a message names what took a token.
    names: (&'static str, &'static str),
    /// The binder of the split that takes the token.
    binder: &'static str,
    /// The argument a message names the token by.
    label: usize,
    /// For an access, the argument that is the type of its cell: both
    /// halves hold its content, which the split asks `Splits(T)` of
    /// (`lang.md` 3.7). The other tokens hold nothing.
    shared: Option<usize>,
}

/// Whether this declared former is split and joined by part: an `Access`,
/// an `Allocation`, a `Stake`, a `Device` or a `Seen`.
fn by_part<'r>(ctx: &Ctx<'_, 'r>, former: Former) -> Option<Parted> {
    let builtins = ctx.cx().signature().builtins();
    let found = |split, join, names: (&'static str, &'static str), binder, label| Parted {
        split,
        join,
        names,
        binder,
        label,
        shared: None,
    };
    // A `Device` is a `type`; the others are declared (`lang.md` 4.2).
    let former = match former {
        Former::Type(id) => {
            if Some(id) != builtins.type_con(Known::DeviceDevice) {
                return None;
            }
            let names = ("split_device", "join_device");
            return Some(found(
                builtins.global(Known::DeviceSplitDevice),
                builtins.global(Known::DeviceJoinDevice),
                names,
                "device",
                1,
            ));
        }
        Former::Global(id) => Some(id),
    };
    if former == builtins.global(Known::MemoryAccess) {
        return Some(Parted {
            shared: Some(0),
            ..found(
                builtins.global(Known::MemorySplitPart),
                builtins.global(Known::MemoryJoinPart),
                (SPLIT, JOIN),
                "access",
                1,
            )
        });
    }
    if former == builtins.global(Known::MemoryAllocation) {
        let names = ("split_allocation", "join_allocation");
        return Some(found(
            builtins.global(Known::MemorySplitAllocation),
            builtins.global(Known::MemoryJoinAllocation),
            names,
            "allocation",
            1,
        ));
    }
    if former == builtins.global(Known::InvariantStake) {
        let names = ("split_stake", "join_stake");
        return Some(found(
            builtins.global(Known::InvariantSplitStake),
            builtins.global(Known::InvariantJoinStake),
            names,
            "stake",
            0,
        ));
    }
    if former == builtins.global(Known::AtomicSeen) {
        let names = ("split_seen", "join_seen");
        return Some(found(
            builtins.global(Known::AtomicSplitSeen),
            builtins.global(Known::AtomicJoinSeen),
            names,
            "seen",
            0,
        ));
    }
    None
}

/// Whether this former is a token with a part and no content: an `Allocation`,
/// a `Stake`, a `Device` or a `Seen`.
pub fn parted<'r>(ctx: &Ctx<'_, 'r>, former: Former) -> Option<Parted> {
    by_part(ctx, former).filter(|found| found.shared.is_none())
}

/// The arguments of a type whose former is split and joined by part.
fn parted_of<'r>(ctx: &Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, Option<(Parted, Vec<Value<'r>>)>> {
    let Some((former, args)) = Former::of(&ctx.force(ty)?) else {
        return Ok(None);
    };
    Ok(by_part(ctx, former).map(|found| (found, args.to_vec())))
}

/// The split of a token by part, around what `body` makes: two tokens of
/// the same arguments whose parts sum to its part (`lang.md` 4.6). `parts`
/// are the two parts, and with none the token is split in two halves. The
/// split of an access asks `Splits(T)` (`lang.md` 3.7), decided here: a
/// content that holds a token with no part is not shared (LUS4019).
fn split<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    token: &Token,
    parts: Option<&(Value<'r>, Value<'r>)>,
    expected: &Value<'r>,
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let builtins = *ctx.cx().signature().builtins();
    let origin = made.at;
    let loc = ctx.loc(origin);
    let (path, _, ty) = crate::tokens::at_path(ctx, token.root, &token.steps, origin)?;
    let Some((found, args)) = parted_of(ctx, &ty)? else {
        return Err(made.error());
    };
    let (Some(split), Some(part), Some(part_half), Some(held), Some(label)) = (
        found.split,
        builtins.type_con(Known::MemoryPart),
        builtins.global(Known::MemoryPartHalf),
        args.last(),
        args.get(found.label),
    ) else {
        return Err(made.error());
    };
    let place = address_text(ctx, label);
    let (first, second) = match parts {
        Some((first, second)) => (*first, *second),
        None => {
            let half = applied(ctx, part_half, vec![*held])?;
            let half = lus_core::part::computed(ctx.cx(), half, 0)?;
            (half, half)
        }
    };
    let part_ty = lus_core::make::type_con_value(ctx.cx(), part, ctx.cx().region().run(Vec::new()));
    let mut entries = vec![
        ("p", Entry::Term(ctx.quote(&first)?, part_ty)),
        ("q", Entry::Term(ctx.quote(&second)?, part_ty)),
        (found.binder, Entry::Term(path, ty)),
    ];
    if let (Some(splits), Some(cell)) = (
        builtins.global(Known::PreludeSplits),
        found.shared.and_then(|at| args.get(at)),
    ) {
        let goal = applied(ctx, splits, vec![*cell])?;
        match ctx.ask(&goal, origin)? {
            crate::holes::Asked::Proved(proof) => {
                entries.push(("splits", Entry::Term(proof, goal)));
            }
            crate::holes::Asked::Waits(_) => {}
            crate::holes::Asked::Refuted(error) => {
                let binder = &made.binder;
                let mut found = crate::holes::diagnostic(loc, &error);
                found.code = codes::ACCESS_NOT_WHOLE;
                found.message = format!(
                    "`{binder}` asks a part of the access to `{place}`, which is not shared: {}",
                    error.message
                );
                return Err(ElabError::of(found.with_data("binder", Data::str(binder))));
            }
        }
    }
    let floor = ctx.request_floor();
    let called = crate::call::apply_named(ctx, split, &entries, origin, found.names.0)?;
    crate::tokens::settle_statement(ctx, floor)?;
    crate::tokens::used_by(ctx, path, loc, found.names.0);
    let labels = vec![place.clone(), place.clone()];
    let name = ctx.made_name(&format!("{place}.parts"));
    with_tuple(
        ctx,
        (called.term, called.result),
        name,
        origin,
        expected,
        Some(&labels),
        &mut |ctx, _| body(ctx),
    )
}

/// The join of two parts of one token, around what `body` makes: one token
/// whose part is their sum (`lang.md` 4.6).
fn join<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    left: &Token,
    right: &Token,
    expected: &Value<'r>,
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let origin = made.at;
    let loc = ctx.loc(origin);
    let (left_path, _, left_ty) = crate::tokens::at_path(ctx, left.root, &left.steps, origin)?;
    let (right_path, _, right_ty) = crate::tokens::at_path(ctx, right.root, &right.steps, origin)?;
    let Some((found, args)) = parted_of(ctx, &left_ty)? else {
        return Err(made.error());
    };
    let (Some(at), Some(join)) = (args.get(found.label), found.join) else {
        return Err(made.error());
    };
    let by = found.names.1;
    let place = address_text(ctx, at);
    let entries = [
        ("left", Entry::Term(left_path, left_ty)),
        ("right", Entry::Term(right_path, right_ty)),
    ];
    let floor = ctx.request_floor();
    let called = crate::call::apply_named(ctx, join, &entries, origin, by)?;
    crate::tokens::settle_statement(ctx, floor)?;
    let result = ctx.force(&called.result)?;
    crate::tokens::used_by(ctx, left_path, loc, by);
    crate::tokens::used_by(ctx, right_path, loc, by);
    let labels = vec![place.clone()];
    let name = ctx.made_name(&format!("{place}.parts"));
    with_tuple(
        ctx,
        (called.term, result),
        name,
        origin,
        expected,
        Some(&labels),
        &mut |ctx, _| body(ctx),
    )
}

// ---- a read through a `Frozen` ---------------------------------------------------

/// A read through a `Frozen` (`thaw` of `memory.lus`), around what `body`
/// makes: an access of some part to the cell the fact is of, with the
/// content it says (`lang.md` 4.6). The request that asked takes it, and
/// what its call gives back is frozen again by [`frozen_again`]. `thaw`
/// asks `Splits(T)` (`lang.md` 3.7), decided here: a content that holds a
/// token with no part is not read through its `Frozen` (LUS4019).
fn thaw<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    frozen: &Token,
    expected: &Value<'r>,
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(former), Some(thaw)) = (
        builtins.global(Known::MemoryFrozen),
        builtins.global(Known::MemoryThaw),
    ) else {
        return Err(made.error());
    };
    let origin = made.at;
    let loc = ctx.loc(origin);
    let (fact, _, ty) = crate::tokens::at_path(ctx, frozen.root, &frozen.steps, origin)?;
    let Some(args) = arguments_of(ctx, &ty, former, 3)? else {
        return Err(made.error());
    };
    let [cell, at, _] = args.as_slice() else {
        return Err(made.error());
    };
    let place = address_text(ctx, at);
    let mut entries = vec![("frozen", Entry::Term(fact, ty))];
    if let Some(splits) = builtins.global(Known::PreludeSplits) {
        let goal = applied(ctx, splits, vec![*cell])?;
        match ctx.ask(&goal, origin)? {
            crate::holes::Asked::Proved(proof) => {
                entries.push(("splits", Entry::Term(proof, goal)));
            }
            crate::holes::Asked::Waits(_) => {}
            crate::holes::Asked::Refuted(error) => {
                let binder = &made.binder;
                let mut found = crate::holes::diagnostic(loc, &error);
                found.code = codes::ACCESS_NOT_WHOLE;
                found.message = format!(
                    "`{binder}` reads `{place}` through its `Frozen`, and what it holds is not shared: {}",
                    error.message
                );
                return Err(ElabError::of(found.with_data("binder", Data::str(binder))));
            }
        }
    }
    let floor = ctx.request_floor();
    let called = crate::call::apply_named(ctx, thaw, &entries, origin, THAW)?;
    crate::tokens::settle_statement(ctx, floor)?;
    let labels = vec![format!("{place}.part"), place.clone()];
    let name = ctx.made_name(&format!("{place}.{THAW}"));
    // What `thaw` gave is frozen again as it is, and states no fact.
    crate::facts::quiet(ctx);
    with_tuple(
        ctx,
        (called.term, called.result),
        name,
        origin,
        expected,
        Some(&labels),
        &mut |ctx, levels| {
            let [part, access] = levels.as_slice() else {
                return Err(ElabError::Core(CoreError::Malformed));
            };
            let read = crate::memory::Thawed {
                part: *part,
                access: *access,
                origin,
                cut: false,
                pieces: None,
                done: false,
            };
            crate::memory::in_thawed(ctx, read, &mut *body)
        },
    )
}

/// What `body` makes, with each access that a read through a `Frozen` gave
/// back frozen again in front of it (`freeze` of `memory.lus`, `lang.md`
/// 4.6). Such an access is one of the part `thaw` gave, in scope and not
/// used, once the request took the access `thaw` itself gave. What `freeze`
/// gives is the fact, in scope with no name.
fn frozen_again<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expected: &Value<'r>,
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let reads = crate::memory::thawed(ctx);
    if reads.is_empty() || crate::memory::is_moving(ctx) {
        return body(ctx);
    }
    let builtins = *ctx.cx().signature().builtins();
    let Some(freeze) = builtins.global(Known::MemoryFreeze) else {
        return body(ctx);
    };
    let held = crate::tokens::unused(ctx)?;
    // What `thaw` gave may have been cut, by field or by cell: the request
    // read a piece. The pieces are frozen once a request took one and gave
    // it back, and a record is mended first, the innermost first: the fact
    // is of the whole record.
    let mut back = None;
    let mut mending: Option<(usize, Token, Origin)> = None;
    for read in &reads {
        // The request has not taken what `thaw` gave: nothing was read yet.
        if held
            .iter()
            .any(|token| token.root == read.access && token.steps.is_empty())
        {
            continue;
        }
        let mut pieces = Vec::new();
        let mut shells = Vec::new();
        let mut first = None;
        for token in &held {
            if part_variable(ctx, &token.ty)? != Some(read.part) {
                continue;
            }
            pieces.push((token.root, token.fields()));
            match builtins.global(Known::MemoryShell) {
                Some(shell)
                    if let Some(args) =
                        arguments_of(ctx, &token.ty, shell, crate::memory::SHELL_ARITY)? =>
                {
                    let depth = match args.get(1) {
                        Some(at) => field_depth(ctx, at)?,
                        None => 0,
                    };
                    shells.push((depth, Token::of(token)));
                }
                _ if first.is_none() => first = Some(token.clone()),
                _ => {}
            }
        }
        if read.cut && !crate::memory::pieces_moved(ctx, read.part, pieces) {
            continue;
        }
        for (depth, shell) in shells {
            if mending.as_ref().is_none_or(|(known, ..)| depth > *known) {
                mending = Some((depth, shell, read.origin));
            }
        }
        if mending.is_some() {
            break;
        }
        if let Some(token) = first {
            back = Some((token, read.origin));
            break;
        }
    }
    if let Some((_, shell, origin)) = mending {
        let made = Move {
            kind: Kind::Mend(Mended::Access {
                shell: shell.clone(),
                asked: None,
                params: Vec::new(),
                spelled: false,
            }),
            at: origin,
            binder: FREEZE.to_string(),
            otherwise: Diagnostic::new(
                codes::NO_ACCESS_HERE,
                ctx.loc(origin),
                "the record that was read through its `Frozen` is not whole again",
            ),
        };
        return mended_first(ctx, &made, expected, body, 0);
    }
    let Some((token, origin)) = back else {
        return body(ctx);
    };
    let loc = ctx.loc(origin);
    let (path, _, ty) = crate::tokens::at_path(ctx, token.root, &token.steps, origin)?;
    let entries = [("access", Entry::Term(path, ty))];
    let floor = ctx.request_floor();
    let called = crate::call::apply_named(ctx, freeze, &entries, origin, FREEZE)?;
    crate::tokens::settle_statement(ctx, floor)?;
    crate::tokens::used_by_kept(ctx, path, loc, FREEZE);
    let here = ctx.locals_len();
    let name = ctx.no_name();
    let ty_term = ctx.quote(&called.result)?;
    ctx.push_bound(None, name, called.result, None);
    // A fact with no name is listed by where it was stated.
    ctx.set_anonymous(crate::hypotheses::Anonymous::Statement(loc));
    let rest = frozen_again(ctx, expected, body);
    ctx.truncate_locals(here);
    Ok(binding(
        ctx,
        name,
        ty_term,
        Written::None,
        called.term,
        rest?,
        origin,
    ))
}

/// Writes the mend that frozen again asks of a record read through its
/// `Frozen`, around what `body` makes. A piece the mend needs whole is
/// mended first: a cell of an array of arrays is mended into its array
/// before the record mends that array (`lang.md` 4.6). That move is written
/// in front of the mend, under the statement whose read cut the piece, and
/// the mend is asked again under it. Raised past the statement, it would be
/// written in front of the read, which cuts the piece again.
fn mended_first<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    expected: &Value<'r>,
    body: Rest<'_, 'r>,
    nested: u32,
) -> Elab<'r, TermId> {
    if nested >= MAX_MENDS || ctx.cx().charge(lus_core::eval::SEARCH_STEP).is_err() {
        return Err(at_the_most_mends(made.error()));
    }
    let checkpoint = ctx.checkpoint();
    let mut reached = false;
    let outcome = make(ctx, made, expected, &mut |ctx| {
        reached = true;
        body(ctx)
    });
    let mut first = match outcome {
        Err(ElabError::Move(first)) if !reached => first,
        other => return other,
    };
    let at = ctx.loc(first.at);
    undo(ctx, checkpoint, &first);
    first.at = ctx.origin_of_span(at.span);
    mended_first(ctx, &first, expected, body, nested.saturating_add(1))
}

/// The local that is the part of an `Access` or of a `Shell`, when its
/// part is a variable: the part a `thaw` gave is one.
fn part_variable<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, Option<Lvl>> {
    let builtins = *ctx.cx().signature().builtins();
    // An access has four arguments, and a shell five.
    for (former, arity) in [
        (builtins.global(Known::MemoryAccess), 4),
        (
            builtins.global(Known::MemoryShell),
            crate::memory::SHELL_ARITY,
        ),
    ] {
        let Some(former) = former else {
            continue;
        };
        let Some(args) = arguments_of(ctx, ty, former, arity)? else {
            continue;
        };
        let Some(part) = args.get(3) else {
            continue;
        };
        if let Value::Rigid(Head::Var(level), spine) = ctx.force(part)?
            && spine.is_empty()
        {
            return Ok(Some(level));
        }
    }
    Ok(None)
}

/// How many field steps an address is under: `at.f.g` is two.
fn field_depth<'r>(ctx: &mut Ctx<'_, 'r>, at: &Value<'r>) -> Elab<'r, usize> {
    let mut depth = 0;
    let mut at = ctx.force(at)?;
    loop {
        let Value::Rigid(Head::Form(form), spine) = &at else {
            return Ok(depth);
        };
        let (lus_core::value::FormValue::Field(base, ..), true) = (&**form, spine.is_empty())
        else {
            return Ok(depth);
        };
        let base = ctx.force(base)?;
        depth += 1;
        at = base;
    }
}

// ---- arrays ----------------------------------------------------------------------

/// A move that takes one access and gives one back: a call of a `tracked
/// function` of `memory.lus` with the token as its `access`, and these
/// other entries, around what `body` makes. What it gives is in scope with
/// no name, at the address it was at.
fn one_token<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    token: &Token,
    (global, name): (Option<lus_term::ids::GlobalId>, &str),
    entries: &[(&str, TermId, Value<'r>)],
    expected: &Value<'r>,
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let (Some(global), Some(access)) = (
        global,
        ctx.cx().signature().builtins().global(Known::MemoryAccess),
    ) else {
        return Err(made.error());
    };
    let origin = made.at;
    let loc = ctx.loc(origin);
    let (path, _, ty) = crate::tokens::at_path(ctx, token.root, &token.steps, origin)?;
    let place = match arguments_of(ctx, &ty, access, 4)?
        .as_deref()
        .and_then(|args| args.get(1))
    {
        Some(at) => address_text(ctx, at),
        None => return Err(made.error()),
    };
    let mut given: Vec<(&str, Entry)> = entries
        .iter()
        .map(|(name, term, ty)| (*name, Entry::Term(*term, *ty)))
        .collect();
    given.push(("access", Entry::Term(path, ty)));
    let floor = ctx.request_floor();
    let called = match crate::call::apply_named(ctx, global, &given, origin, name) {
        Ok(called) => called,
        // The token is not what the move takes: the request has its error.
        Err(ElabError::Mismatch(_)) => return Err(made.error()),
        Err(other) => return Err(other),
    };
    crate::tokens::settle_statement(ctx, floor)?;
    crate::tokens::used_by(ctx, path, loc, name);
    let labels = vec![place.clone()];
    let bound = ctx.made_name(&format!("{place}.{name}"));
    with_tuple(
        ctx,
        (called.term, called.result),
        bound,
        origin,
        expected,
        Some(&labels),
        &mut |ctx, _| body(ctx),
    )
}

/// Forgets each full cell of an array of a type of class `free`, around what
/// `body` makes: one call of `forget_at` of `memory.lus` for each
/// (`lang.md` 2.10), where the cells are known one by one: the array has a
/// closed number of them, and the content at each index computes. Where
/// they are not, one call of `forget` for the array.
fn forget_cells<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    token: &Token,
    expected: &Value<'r>,
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(access), Some(content_at), Some(nat)) = (
        builtins.global(Known::MemoryAccess),
        builtins.global(Known::PreludeContentAt),
        builtins.type_con(Known::PreludeNatural),
    ) else {
        return Err(made.error());
    };
    let origin = made.at;
    let (_, _, ty) = crate::tokens::at_path(ctx, token.root, &token.steps, origin)?;
    let Some(args) = arguments_of(ctx, &ty, access, 4)? else {
        return Err(made.error());
    };
    let [cell, _, content, part] = args.as_slice() else {
        return Err(made.error());
    };
    if !crate::memory::is_whole(ctx, part)? {
        let place = crate::tokens::path_text(ctx, token.root, &token.steps);
        return Err(forgets_below_whole(ctx, made, &place, part));
    }
    let Value::Array(parts) = ctx.force(cell)? else {
        return Err(made.error());
    };
    let Some(cells) = held_value(ctx, content)? else {
        return Err(made.error());
    };
    // An array of a type of class `free` is of class `free` itself: where its
    // cells are not known one by one, its content is forgotten whole, and
    // the request then finds the array `.Uninitialized`, which is that many cells
    // that are.
    let whole =
        |ctx: &mut Ctx<'_, 'r>, body: Rest<'_, 'r>| crate::memory::forget(ctx, made, token, body);
    let count = match ctx.force(&parts.1)? {
        Value::Nat(count) => u32::try_from(&*count).ok(),
        _ => None,
    };
    let Some(count) = count else {
        return whole(ctx, body);
    };
    // The first full cell is forgotten, and the rest after it, in the
    // content the call left.
    for at in 0..count {
        let index = Value::Nat(ctx.cx().region().nat(at.into()));
        let held = applied(ctx, content_at, vec![parts.0, cells, index])?;
        let held = ctx.force(&held)?;
        if is_uninit(ctx, &held)? {
            continue;
        }
        if held_value(ctx, &held)?.is_none() {
            return whole(ctx, body);
        }
        let index = ctx.quote(&index)?;
        let nat_ty =
            lus_core::make::type_con_value(ctx.cx(), nat, ctx.cx().region().run(Vec::new()));
        let forget_at = builtins.global(Known::MemoryForgetAt);
        return one_token(
            ctx,
            made,
            token,
            (forget_at, "forget_at"),
            &[("i", index, nat_ty)],
            expected,
            body,
        );
    }
    body(ctx)
}

// ---- ranges and cells of an array --------------------------------------------------

/// `cut` of `memory.lus`, as a message names what took a token.
pub const CUT_RANGE: &str = "cut";

/// `mend` of `memory.lus`.
pub const MEND_RANGE: &str = "mend";

/// `as_cell` of `memory.lus`.
pub const AS_CELL: &str = "as_cell";

/// `as_array` of `memory.lus`.
pub const AS_ARRAY: &str = "as_array";

/// `cut_device` of `device.lus`.
pub const CUT_DEVICE: &str = "cut_device";

/// `mend_device` of `device.lus`.
pub const MEND_DEVICE: &str = "mend_device";

/// `as_cell_device` of `device.lus`.
pub const AS_CELL_DEVICE: &str = "as_cell_device";

/// `as_array_device` of `device.lus`.
pub const AS_ARRAY_DEVICE: &str = "as_array_device";

/// Where an address stands in the array it is inside: the array, how many
/// cells come before it, and how many cells it is. A cell is one.
struct Inside<'r> {
    /// The address of the outermost array.
    root: Value<'r>,
    /// The cells before it, as a sum.
    start: Value<'r>,
    /// How many cells it has, when it is a range.
    count: Option<Value<'r>>,
    /// How many steps lead to it from the root.
    steps: u32,
}

/// `natural_sum(a, b)` of the prelude, with a zero left out.
fn sum<'r>(ctx: &mut Ctx<'_, 'r>, one: &Value<'r>, other: &Value<'r>) -> Elab<'r, Value<'r>> {
    let zero = |ctx: &Ctx<'_, 'r>, value: &Value<'r>| -> Elab<'r, bool> {
        Ok(matches!(ctx.force(value)?, Value::Nat(number) if *number == BigUint::from(0u32)))
    };
    if zero(ctx, one)? {
        return Ok(*other);
    }
    if zero(ctx, other)? {
        return Ok(*one);
    }
    let add = ctx
        .cx()
        .signature()
        .builtins()
        .global(Known::PreludeNaturalSum)
        .ok_or(ElabError::Core(CoreError::BadId))?;
    applied(ctx, add, vec![*one, *other])
}

/// Whether two addresses start at one place of one array, whatever their
/// counts: one root by conversion, and one start by conversion or by 3.1.
/// The search reads two counts by 3.1 only there (`lang.md` 3.2, "The same
/// address").
///
/// # Cost
///
/// Two [`inside`] walks and two conversions. Where the roots convert and
/// the starts do not, one question of 3.1 ([`Ctx::ask_quietly`]), which
/// reads the whole scope.
///
/// # Called by
///
/// `crate::tokens::recount`, [`recounted`].
pub(crate) fn starts_alike<'r>(
    ctx: &mut Ctx<'_, 'r>,
    one: &Value<'r>,
    other: &Value<'r>,
    origin: Origin,
) -> Elab<'r, bool> {
    let (one, other) = (inside(ctx, one)?, inside(ctx, other)?);
    Ok(crate::call::converts_as_is(ctx, &one.root, &other.root)?
        && same_start(ctx, &one.start, &other.start, origin)?)
}

/// Whether two starts in one array are one: by conversion, or where 3.1
/// proves them equal.
fn same_start<'r>(
    ctx: &mut Ctx<'_, 'r>,
    one: &Value<'r>,
    other: &Value<'r>,
    origin: Origin,
) -> Elab<'r, bool> {
    if crate::call::converts_as_is(ctx, one, other)? {
        return Ok(true);
    }
    let eq = ctx
        .cx()
        .signature()
        .builtins()
        .type_con(Known::PreludeEqual)
        .ok_or(ElabError::Core(CoreError::BadId))?;
    let nat = nat_type(ctx)?;
    let goal = lus_core::make::type_con_value(
        ctx.cx(),
        eq,
        ctx.cx().region().run(vec![nat, *one, *other]),
    );
    proved(ctx, &goal, origin)
}

/// Where an address is inside the array it is in.
fn inside<'r>(ctx: &mut Ctx<'_, 'r>, at: &Value<'r>) -> Elab<'r, Inside<'r>> {
    let mut current = written(ctx, at)?;
    let mut start = Value::Nat(ctx.cx().region().nat(0u32.into()));
    let mut count = None;
    let mut steps = 0u32;
    for _ in 0..crate::path::MAX_PATH {
        match crate::address::step(ctx, &current)? {
            Some(Step::Range {
                base,
                from,
                count: cells,
            }) => {
                start = sum(ctx, &from, &start)?;
                if steps == 0 {
                    count = Some(cells);
                }
                current = written(ctx, &base)?;
            }
            // The array a step was taken in is a cell of another array: it
            // holds an array of its own, and is the root (`lang.md` 2.10),
            // as its cell is written, which the token at it names.
            Some(Step::Cell { .. }) if steps > 0 => {
                if let Some((cell, _)) = crate::address::equated(ctx, &current)? {
                    current = cell;
                }
                break;
            }
            Some(Step::Cell { base, index }) => {
                start = sum(ctx, &index, &start)?;
                current = written(ctx, &base)?;
            }
            // A field or the bytes of a cell ends the array.
            Some(Step::Field { .. } | Step::Bytes { .. }) | None => break,
        }
        steps = steps.saturating_add(1);
    }
    Ok(Inside {
        root: current,
        start,
        count,
        steps,
    })
}

/// The outermost array an address is inside, as it is written or as the
/// equations in scope say: `None` for an address that is no cell and no
/// range of an array.
pub(crate) fn array_root<'r>(ctx: &mut Ctx<'_, 'r>, at: &Value<'r>) -> Elab<'r, Option<Value<'r>>> {
    let place = inside(ctx, at)?;
    Ok((place.steps > 0).then_some(place.root))
}

/// The count written at `asked` and the count of the range at `held`,
/// where `held` is the range at `asked` with a count that is another term:
/// one array, starts that 3.1 proves the same, and counts that do not
/// convert. The search found no proof that the two counts are equal
/// (`lang.md` 3.2), so the error names both. `None` for any other two
/// addresses.
pub(crate) fn other_count<'r>(
    ctx: &mut Ctx<'_, 'r>,
    asked: &Value<'r>,
    held: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<(Value<'r>, Value<'r>)>> {
    let (one, other) = (inside(ctx, asked)?, inside(ctx, held)?);
    let (Some(wanted), Some(found)) = (&one.count, &other.count) else {
        return Ok(None);
    };
    if !crate::call::converts_as_is(ctx, &one.root, &other.root)?
        || crate::call::converts_as_is(ctx, wanted, found)?
    {
        return Ok(None);
    }
    if !same_start(ctx, &one.start, &other.start, origin)? {
        return Ok(None);
    }
    Ok(Some((*wanted, *found)))
}

/// Whether a goal of `lang.md` 3.1 is proved where the checker stands.
fn proved<'r>(ctx: &mut Ctx<'_, 'r>, goal: &Value<'r>, origin: Origin) -> Elab<'r, bool> {
    Ok(matches!(
        ctx.ask_quietly(goal, origin)?,
        crate::holes::Asked::Proved(_)
    ))
}

/// `NaturalLessOrEqual(a, b)` and `NaturalLess(a, b)` of the prelude.
fn order<'r>(
    ctx: &mut Ctx<'_, 'r>,
    strict: bool,
    one: &Value<'r>,
    other: &Value<'r>,
) -> Elab<'r, Value<'r>> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(le), Some(lt)) = (
        builtins.global(Known::PreludeNaturalLessOrEqual),
        builtins.global(Known::PreludeNaturalLess),
    ) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let order = match strict {
        true => lt,
        false => le,
    };
    applied(ctx, order, vec![*one, *other])
}

/// The type of the cells and the number of them, when a type is that of an
/// array.
fn array_of<'r>(ctx: &Ctx<'_, 'r>, cell: &Value<'r>) -> Elab<'r, Option<(Value<'r>, Value<'r>)>> {
    Ok(match ctx.force(cell)? {
        Value::Array(parts) => Some((parts.0, parts.1)),
        _ => None,
    })
}

/// How many cells `start` is after `base`, as a number, where `start` is
/// written as `base` under that many `.Successor`: the piece a cut leaves is
/// then written with that count, as a request writes it. `None` where the
/// two are not written so.
fn cells_after<'r>(
    ctx: &mut Ctx<'_, 'r>,
    start: &Value<'r>,
    base: &Value<'r>,
) -> Elab<'r, Option<Value<'r>>> {
    let succ = ctx
        .cx()
        .signature()
        .builtins()
        .ctor(Known::PreludeNaturalSuccessor);
    let mut current = *start;
    for steps in 0..crate::path::MAX_PATH {
        if crate::call::converts_as_is(ctx, &current, base)? {
            return Ok(Some(Value::Nat(ctx.cx().region().nat(steps.into()))));
        }
        current = match ctx.force(&current)? {
            Value::Ctor(id, args, ..) if Some(id) == succ => match args.as_ref() {
                [inner] => *inner,
                _ => return Ok(None),
            },
            _ => return Ok(None),
        };
    }
    Ok(None)
}

/// The move that answers a request for a token of `taken` at an address
/// inside an array, or at the address of an array whose pieces are in scope
/// (`lang.md` 4.6): the token that covers the cell or the range asked is
/// cut, and where none covers it the pieces are mended. An access and a
/// `Device` are cut and mended the same way. `Ok(None)` where no move
/// answers.
pub fn array_move<'r>(
    ctx: &mut Ctx<'_, 'r>,
    taken: Taken,
    at: &Value<'r>,
    held: &[Unused<'r>],
    origin: Origin,
) -> Elab<'r, Option<Kind<'r>>> {
    let builtins = *ctx.cx().signature().builtins();
    let Some(former) = taken.former(ctx) else {
        return Ok(None);
    };
    if builtins.global(Known::MemoryAtCell).is_none()
        || builtins.global(Known::MemoryAtOffset).is_none()
        || taken.by_range(ctx).is_none()
    {
        return Ok(None);
    }
    let asked = inside(ctx, at)?;
    // The tokens in scope at the array, at a range of it or at a cell.
    let mut pieces = Vec::new();
    for token in held {
        let Some(args) = arguments_of(ctx, &token.ty, former, taken.arity())? else {
            continue;
        };
        let (Some(cell), Some(address)) = (args.first(), args.get(1)) else {
            continue;
        };
        // A token at the array asked into is the whole of it, though that
        // array is itself a cell of another (`lang.md` 2.10).
        let mut place = inside(ctx, address)?;
        if place.steps > 0
            && crate::call::converts_as_is(ctx, &written(ctx, address)?, &asked.root)?
        {
            place = Inside {
                root: asked.root,
                start: Value::Nat(ctx.cx().region().nat(0u32.into())),
                count: None,
                steps: 0,
            };
        }
        if !crate::call::converts_as_is(ctx, &place.root, &asked.root)? {
            continue;
        }
        pieces.push((token, *cell, place));
    }
    if asked.steps == 0 {
        // The whole array is asked, and what is here is pieces of it: the
        // nearest step a cut took apart is the array itself.
        return Ok(pieces
            .iter()
            .any(|(_, _, place)| place.steps > 0)
            .then_some(Kind::MendArray {
                taken,
                at: asked.root,
            }));
    }
    let sub = builtins
        .global(Known::PreludeTruncatedDifference)
        .ok_or(ElabError::Core(CoreError::BadId))?;
    for (token, cell, place) in &pieces {
        // A range, or the whole array: the cells it covers.
        let Some((_, cells)) = array_of(ctx, cell)? else {
            continue;
        };
        let cells = place.count.unwrap_or(cells);
        let end = sum(ctx, &place.start, &cells)?;
        let after = order(ctx, false, &place.start, &asked.start)?;
        if !proved(ctx, &after, origin)? {
            continue;
        }
        let relative = match ctx.force(&place.start)? {
            Value::Nat(number) if *number == BigUint::from(0u32) => asked.start,
            _ => match cells_after(ctx, &asked.start, &place.start)? {
                Some(number) => number,
                None => applied(ctx, sub, vec![asked.start, place.start])?,
            },
        };
        match &asked.count {
            None => {
                let before = order(ctx, true, &asked.start, &end)?;
                if proved(ctx, &before, origin)? {
                    // The cell as the outermost array names it.
                    let root_ty = type_of(ctx, &asked.root)?;
                    let Some((elem, cells)) = crate::memory::pointee(ctx, &root_ty)?
                        .map(|pointed| array_of(ctx, &pointed))
                        .transpose()?
                        .flatten()
                    else {
                        return Ok(None);
                    };
                    let at_cell = builtins
                        .global(Known::MemoryAtCell)
                        .ok_or(ElabError::Core(CoreError::BadId))?;
                    let to = applied(ctx, at_cell, vec![elem, cells, asked.root, asked.start])?;
                    if let Some(open) = opened_first(ctx, token, origin)? {
                        return Ok(Some(open));
                    }
                    return Ok(Some(Kind::CutCell {
                        token: Token::of(token),
                        index: relative,
                        to,
                    }));
                }
            }
            Some(count) => {
                let asked_end = sum(ctx, &asked.start, count)?;
                let within = order(ctx, false, &asked_end, &end)?;
                if !proved(ctx, &within, origin)? {
                    continue;
                }
                // What is here is the range itself, at another spelling:
                // no cut makes it the one asked.
                let same_start = order(ctx, false, &asked.start, &place.start)?;
                let same_end = order(ctx, false, &end, &asked_end)?;
                let starts = proved(ctx, &same_start, origin)?;
                if starts && proved(ctx, &same_end, origin)? {
                    return Ok(None);
                }
                if let Some(open) = opened_first(ctx, token, origin)? {
                    return Ok(Some(open));
                }
                return Ok(Some(Kind::CutRange {
                    token: Token::of(token),
                    at: match starts {
                        true => *count,
                        false => relative,
                    },
                }));
            }
        }
    }
    // No one token covers what is asked: the pieces are mended first.
    mend_above(ctx, taken, former, &pieces, (at, origin))
}

/// Whether the token at `current`, an address on the way from the root of
/// the array to `at`, covers the cells `at` asks, as 3.1 proves it: they
/// start at or after its first cell and end at or before its end. Above the
/// root of `at`, the root is one cell of it, and the cells asked are to be
/// inside the root.
fn covers<'r>(
    ctx: &mut Ctx<'_, 'r>,
    current: &Value<'r>,
    at: &Value<'r>,
    origin: Origin,
) -> Elab<'r, bool> {
    let asked = inside(ctx, at)?;
    let here = inside(ctx, current)?;
    let (start, extent) = match crate::call::converts_as_is(ctx, &here.root, &asked.root)? {
        true => (here.start, *current),
        false => (Value::Nat(ctx.cx().region().nat(0u32.into())), asked.root),
    };
    let extent_ty = type_of(ctx, &extent)?;
    let Some((_, cells)) = crate::memory::pointee(ctx, &extent_ty)?
        .map(|pointed| array_of(ctx, &pointed))
        .transpose()?
        .flatten()
    else {
        return Ok(false);
    };
    let end = sum(ctx, &start, &cells)?;
    let from = order(ctx, false, &start, &asked.start)?;
    if !proved(ctx, &from, origin)? {
        return Ok(false);
    }
    let to = match &asked.count {
        Some(count) => {
            let asked_end = sum(ctx, &asked.start, count)?;
            order(ctx, false, &asked_end, &end)?
        }
        None => order(ctx, true, &asked.start, &end)?,
    };
    proved(ctx, &to, origin)
}

/// The move before a cut by cell or by range of an access whose content is
/// no list of contents yet, a cell of an array of arrays that holds
/// `content_at(cells, i)`: the content is opened to `.Initialized` first, as a
/// read inside it opens it (`lang.md` 4.6). `None` where nothing is to open.
fn opened_first<'r>(
    ctx: &mut Ctx<'_, 'r>,
    token: &Unused<'r>,
    origin: Origin,
) -> Elab<'r, Option<Kind<'r>>> {
    if block_in(ctx, &token.ty)?.is_some() {
        return Ok(None);
    }
    let Some((Taken::Access, args)) = Taken::of_type(ctx, &token.ty)? else {
        return Ok(None);
    };
    let (Some(cell), Some(content)) = (args.first(), args.get(2)) else {
        return Ok(None);
    };
    Ok(
        crate::memory::opening(ctx, cell, content, origin)?.map(|_| Kind::OpenContent {
            token: Token::of(token),
        }),
    )
}

/// The mend that answers a request at `at` that no token in scope covers:
/// the pieces are mended at the nearest step above it, or at it, that a cut
/// took apart (`lang.md` 4.6). That is the address asked, a range of a
/// range that nobody here holds the array around, or the outermost array.
/// A request that the token mended covers then cuts it down again. The
/// mend is made only where 3.1 proves that token covers the cells asked:
/// one that does not answers nothing, and a cut that another request of the
/// statement asks would take it apart again, without end. `Ok(None)` where
/// no piece was cut from any of them, or the mend would not cover them.
fn mend_above<'r>(
    ctx: &mut Ctx<'_, 'r>,
    taken: Taken,
    former: Former,
    pieces: &[(&Unused<'r>, Value<'r>, Inside<'r>)],
    (at, origin): (&Value<'r>, Origin),
) -> Elab<'r, Option<Kind<'r>>> {
    // A piece no step below its root is a whole array, which no cut made.
    if pieces.iter().all(|(_, _, place)| place.steps == 0) {
        return Ok(None);
    }
    let mut current = written(ctx, at)?;
    for _ in 0..crate::path::MAX_PATH {
        if cut_from(ctx, former, taken.arity(), pieces, &current)? {
            return Ok(covers(ctx, &current, at, origin)?
                .then_some(Kind::MendArray { taken, at: current }));
        }
        current = match crate::address::step(ctx, &current)? {
            Some(Step::Range { base, .. } | Step::Cell { base, .. }) => written(ctx, &base)?,
            // A field or the bytes of a cell ends the array.
            Some(Step::Field { .. } | Step::Bytes { .. }) | None => break,
        };
    }
    Ok(None)
}

/// Whether one of `pieces`, tokens of a declared former of `arity`
/// arguments, was cut from the array at `at`: `at` is a step above its
/// address, as the address is written or as an equation in scope says it
/// is.
fn cut_from<'r>(
    ctx: &mut Ctx<'_, 'r>,
    former: Former,
    arity: usize,
    pieces: &[(&Unused<'r>, Value<'r>, Inside<'r>)],
    at: &Value<'r>,
) -> Elab<'r, bool> {
    for (token, _, _) in pieces {
        let Some(args) = arguments_of(ctx, &token.ty, former, arity)? else {
            continue;
        };
        let Some(address) = args.get(1) else {
            continue;
        };
        let mut same =
            |ctx: &mut Ctx<'_, 'r>, base: &Value<'r>| crate::call::converts_as_is(ctx, base, at);
        if crate::address::above(ctx, address, Through::Arrays, &mut same)?.is_some() {
            return Ok(true);
        }
    }
    Ok(false)
}

/// An erased binding of a fact the checker states, around what `body`
/// makes: the fact is a hypothesis from there on (`lang.md` 4.6).
fn with_fact<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (term, ty): (TermId, Value<'r>),
    origin: Origin,
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let here = ctx.locals_len();
    let name = ctx.no_name();
    let ty_term = ctx.quote(&ty)?;
    ctx.push_bound(None, name, ty, Some(lus_term::ids::Mark::Erased));
    // A fact with no name is listed by where it was stated.
    let at = ctx.loc(origin);
    ctx.set_anonymous(crate::hypotheses::Anonymous::Statement(at));
    let rest = body(ctx);
    ctx.truncate_locals(here);
    Ok(binding(
        ctx,
        name,
        ty_term,
        Written::Ghost,
        term,
        rest?,
        origin,
    ))
}

/// A call of an erased function of the library with these arguments, in
/// order, and its type: a law of addresses, or the length of a content.
fn stated<'r>(
    ctx: &mut Ctx<'_, 'r>,
    global: Option<lus_term::ids::GlobalId>,
    args: &[Value<'r>],
    origin: Origin,
) -> Elab<'r, (TermId, Value<'r>)> {
    let mut terms = Vec::with_capacity(args.len());
    for value in args {
        terms.push(ctx.quote(value)?);
    }
    stated_terms(ctx, global, &terms, origin)
}

/// The same, on arguments that are terms already.
fn stated_terms<'r>(
    ctx: &mut Ctx<'_, 'r>,
    global: Option<lus_term::ids::GlobalId>,
    terms: &[TermId],
    origin: Origin,
) -> Elab<'r, (TermId, Value<'r>)> {
    let global = global.ok_or(ElabError::Core(CoreError::BadId))?;
    let head = ctx.add_mention(lus_core::make::Head::Global(global), origin);
    let range = ctx.cx_mut().store_mut().add_terms(terms);
    let call = ctx.add(Term::App(head, range), origin);
    let mut locals = ctx.scope_locals();
    let (cx, levels) = ctx.core_mut();
    let ty = lus_core::check::typing::type_of(cx, levels, &mut locals, call)?;
    Ok((call, ty))
}

/// The parts of the type of a token at an array: its former, the type of
/// its cells, their number, the address, the list of the contents and the
/// part. A `Device` has no content (`lang.md` 4.2), so it has no list.
struct Block<'r> {
    taken: Taken,
    elem: Value<'r>,
    count: Value<'r>,
    at: Value<'r>,
    cells: Option<Value<'r>>,
    part: Value<'r>,
}

impl<'r> Block<'r> {
    /// The list of the contents of an access. The steps that spell a
    /// content are taken for an access only.
    fn cells(&self) -> Elab<'r, &Value<'r>> {
        self.cells
            .as_ref()
            .ok_or(ElabError::Core(CoreError::Malformed))
    }
}

fn block_of<'r>(ctx: &mut Ctx<'_, 'r>, made: &Move<'r>, ty: &Value<'r>) -> Elab<'r, Block<'r>> {
    block_in(ctx, ty)?.ok_or_else(|| made.error())
}

/// The same, or `None` for a type that is neither an access to an array
/// with a full content nor the `Device` of an array.
fn block_in<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, Option<Block<'r>>> {
    let Some((taken, args)) = Taken::of_type(ctx, ty)? else {
        return Ok(None);
    };
    let (cell, at, content, part) = match args.as_slice() {
        [cell, at, content, part] => (cell, at, Some(content), part),
        [cell, at, part] => (cell, at, None, part),
        _ => return Ok(None),
    };
    let Some((elem, count)) = array_of(ctx, cell)? else {
        return Ok(None);
    };
    let cells = match content {
        Some(content) => match held_value(ctx, content)? {
            Some(cells) => Some(cells),
            None => return Ok(None),
        },
        None => None,
    };
    Ok(Some(Block {
        taken,
        elem,
        count,
        at: *at,
        cells,
        part: *part,
    }))
}

/// What takes the accesses a cut gave, by their locals, and makes the rest.
type Pieces<'a, 'r> = &'a mut dyn FnMut(&mut Ctx<'_, 'r>, &[Lvl]) -> Elab<'r, TermId>;

/// The cut of a token at an array at `k`, around what `then` makes: the
/// tokens at its first `k` cells and at the rest (`lang.md` 4.6), by `cut`
/// of `memory.lus` for an access and `cut_device` of `device.lus` for a
/// `Device`. The length of the content of an access is stated first, so
/// that the bounds of the lemmas about its pieces are decided.
fn cut_range<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    source: &Token,
    k: &Value<'r>,
    expected: &Value<'r>,
    then: Pieces<'_, 'r>,
) -> Elab<'r, TermId> {
    let builtins = *ctx.cx().signature().builtins();
    let origin = made.at;
    let loc = ctx.loc(origin);
    let (_, _, ty) = crate::tokens::at_path(ctx, source.root, &source.steps, origin)?;
    let block = block_of(ctx, made, &ty)?;
    let Some(moves) = block.taken.by_range(ctx) else {
        return Err(made.error());
    };
    let place = address_text(ctx, &block.at);
    let nat = builtins
        .type_con(Known::PreludeNatural)
        .ok_or(ElabError::Core(CoreError::BadId))?;
    let nat_ty = lus_core::make::type_con_value(ctx.cx(), nat, ctx.cx().region().run(Vec::new()));
    let k = *k;
    let mut cut = |ctx: &mut Ctx<'_, 'r>| {
        let (token, _, ty) = crate::tokens::at_path(ctx, source.root, &source.steps, origin)?;
        let entries = [
            ("k", Entry::Term(ctx.quote(&k)?, nat_ty)),
            (moves.token, Entry::Term(token, ty)),
        ];
        let (global, name) = moves.cut;
        let floor = ctx.request_floor();
        let called = crate::call::apply_named(ctx, global, &entries, origin, name)?;
        crate::tokens::settle_statement(ctx, floor)?;
        crate::tokens::used_by(ctx, token, loc, name);
        let labels = vec![
            format!("{place}[..{}]", show(ctx, &k)),
            format!("{place}[{}..]", show(ctx, &k)),
        ];
        let name = ctx.made_name(&format!("{place}.cut"));
        with_tuple(
            ctx,
            (called.term, called.result),
            name,
            origin,
            expected,
            Some(&labels),
            &mut |ctx, levels| then(ctx, &levels),
        )
    };
    let Some(cells) = &block.cells else {
        return cut(ctx);
    };
    let length = stated(
        ctx,
        builtins.global(Known::PreludeArrayLength),
        &[block.elem, block.count, *cells],
        origin,
    )?;
    with_fact(ctx, length, origin, &mut cut)
}

/// A value as a message writes it.
fn show<'r>(ctx: &mut Ctx<'_, 'r>, value: &Value<'r>) -> String {
    let names = ctx.names();
    ctx.show(value, &names)
}

/// The token at one cell of an array taken out of the token that covers it
/// (`lang.md` 4.6), around what `body` makes: the token is cut before the
/// cell and after it, and the range of one cell is taken as the token at
/// that cell (`as_cell` of `memory.lus`, `as_cell_device` of `device.lus`).
/// The pieces of an access hold what `lang.md` 2.10 says: the cells before,
/// `content_at(cells, k)`, and the cells after, by `one_cell_at_index_is_its_content` and
/// `drop_one_more_is_drop_of_successor` of the prelude. The laws of addresses are stated, so that the
/// cell is known at its index in the array.
fn cut_cell<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    token: &Token,
    (index, to): (&Value<'r>, &Value<'r>),
    expected: &Value<'r>,
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let origin = made.at;
    let (_, _, ty) = crate::tokens::at_path(ctx, token.root, &token.steps, origin)?;
    let outer = block_of(ctx, made, &ty)?;
    let one = Value::Nat(ctx.cx().region().nat(1u32.into()));
    let index = *index;
    // A range of one cell that a cut left is that cell: nothing is cut, and
    // no empty range is left beside it. A `Device` has no content to spell,
    // so any array of one cell is that cell.
    if token.steps.is_empty() {
        let single = match &outer.cells {
            Some(_) => one_cell_range(ctx, &outer, &index)?.map(|(cells, at)| (Some(cells), at)),
            None => (is_number(ctx, &outer.count, 1)? && is_number(ctx, &index, 0)?)
                .then_some((None, index)),
        };
        if let Some((cells, at)) = single {
            let whole = Block {
                taken: outer.taken,
                elem: outer.elem,
                count: outer.count,
                at: inside(ctx, &outer.at)?.root,
                cells,
                part: outer.part,
            };
            return as_cell(ctx, made, token.root, (&whole, &at, to), expected, body);
        }
    }
    cut_range(ctx, made, token, &index, expected, &mut |ctx, levels| {
        let [_, right] = levels else {
            return Err(ElabError::Core(CoreError::Malformed));
        };
        let right = Token {
            root: *right,
            steps: Vec::new(),
        };
        cut_range(ctx, made, &right, &one, expected, &mut |ctx, levels| {
            let [single, rest] = levels else {
                return Err(ElabError::Core(CoreError::Malformed));
            };
            // The cells after the cell are a range of a range: the law
            // says where they are in the array (`lang.md` 2.10).
            inside_the_array(ctx, made, *rest, &mut |ctx| {
                after_cell(
                    ctx,
                    made,
                    (*single, *rest),
                    (&outer, &index, to),
                    expected,
                    &mut *body,
                )
            })
        })
    })
}

/// The content of the array and the index of the cell, for a range of one
/// cell that holds what a cut left in it, `take(1, drop(i, cells))`
/// (`lang.md` 2.10), where its cell 0 is asked. `None` for any other access.
fn one_cell_range<'r>(
    ctx: &mut Ctx<'_, 'r>,
    block: &Block<'r>,
    index: &Value<'r>,
) -> Elab<'r, Option<(Value<'r>, Value<'r>)>> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(take), Some(drop)) = (
        builtins.global(Known::PreludeTake),
        builtins.global(Known::PreludeDrop),
    ) else {
        return Ok(None);
    };
    if !is_number(ctx, &block.count, 1)? || !is_number(ctx, index, 0)? {
        return Ok(None);
    }
    let Some((id, taken)) = folded_call(ctx, block.cells()?)? else {
        return Ok(None);
    };
    let [_, count, rest] = taken.as_slice() else {
        return Ok(None);
    };
    if id != take || !is_number(ctx, count, 1)? {
        return Ok(None);
    }
    let Some((id, dropped)) = folded_call(ctx, rest)? else {
        return Ok(None);
    };
    let [_, at, cells] = dropped.as_slice() else {
        return Ok(None);
    };
    Ok((id == drop).then_some((*cells, *at)))
}

/// Whether a value is the number `number`.
fn is_number<'r>(ctx: &Ctx<'_, 'r>, value: &Value<'r>, number: u32) -> Elab<'r, bool> {
    Ok(matches!(ctx.force(value)?, Value::Nat(found) if *found == BigUint::from(number)))
}

/// The law that says where a range of a range is in the array the outer
/// range is of (`offset_of_offset` of `memory.lus`), stated for the piece
/// of a cut, around what `body` makes (`lang.md` 4.6): a piece of a piece
/// is then known at an address inside the array. A piece of the array
/// itself needs no law.
fn inside_the_array<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    piece: Lvl,
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let ty = local_type(ctx, piece)?;
    let block = block_of(ctx, made, &ty)?;
    range_in_the_array(ctx, made, &block.at, body)
}

/// The back of a cut of the back of an array, spelled as `lang.md` 2.10
/// spells the cells from an index on, around what `body` makes:
/// `drop(count, drop(from, cells))` is `drop(natural_sum(from, count), cells)`, by
/// `drop_twice_is_drop_of_sum` of the prelude. Any other piece stands as the cut gave it,
/// and so does a `Device`, which has no content to spell.
fn back_of_back<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    piece: Lvl,
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let builtins = *ctx.cx().signature().builtins();
    let Some(drop) = builtins.global(Known::PreludeDrop) else {
        return body(ctx);
    };
    let origin = made.at;
    let ty = local_type(ctx, piece)?;
    let block = block_of(ctx, made, &ty)?;
    let Some(content) = &block.cells else {
        return body(ctx);
    };
    let Some((id, args)) = folded_call(ctx, content)? else {
        return body(ctx);
    };
    let [held, count, rest] = args.as_slice() else {
        return body(ctx);
    };
    let Some((inner, inner_args)) = folded_call(ctx, rest)? else {
        return body(ctx);
    };
    let [_, from, cells] = inner_args.as_slice() else {
        return body(ctx);
    };
    if id != drop || inner != drop {
        return body(ctx);
    }
    let (lemma, lemma_ty) = stated(
        ctx,
        builtins.global(Known::PreludeDropTwiceIsDropOfSum),
        &[*held, *from, *count, *cells],
        origin,
    )?;
    // The spelling is the right side of the lemma.
    let Value::TypeCon(_, sides, ..) = ctx.force(&lemma_ty)? else {
        return body(ctx);
    };
    let Some(to) = sides.get(2).cloned() else {
        return body(ctx);
    };
    let term = crate::memory::var(ctx, piece, origin)?;
    let Some(cast) = cast_cells(ctx, origin, term, &block, &to, lemma)? else {
        return body(ctx);
    };
    let loc = ctx.loc(origin);
    crate::tokens::used_by(ctx, term, loc, CUT_RANGE);
    let cast_ty = with_cells(ctx, &block, &to)?;
    let place = address_text(ctx, &block.at);
    bound_token(ctx, &place, (cast, cast_ty), origin, body)
}

/// The type of an access to an array with these cells, at the place and
/// the part of another.
fn with_cells<'r>(
    ctx: &mut Ctx<'_, 'r>,
    block: &Block<'r>,
    cells: &Value<'r>,
) -> Elab<'r, Value<'r>> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(access), Some(init)) = (
        builtins.global(Known::MemoryAccess),
        builtins.ctor(Known::PreludeContentInitialized),
    ) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let cells = sized_cells(ctx, block, cells)?;
    let cell = Value::Array(ctx.cx().region().alloc((block.elem, block.count)));
    let full = lus_core::make::ctor_value(ctx.cx(), init, ctx.cx().region().run(vec![cell, cells]));
    applied(ctx, access, vec![cell, block.at, full, block.part])
}

/// The content of the array of `block` spelled as the list `cells`, with the
/// proof of its length where `length(cells)` does not convert with the
/// count of the block (`lang.md` 2.10): 3.1 proves it, and the list carries
/// the proof. The kernel reads no length off a list, so no list is given
/// bare unless its length converts: a goal that waits, or that 3.1 does not
/// decide here, is a hole the list carries. A variable of an array type is
/// that array already, and is given as it is.
fn sized_cells<'r>(
    ctx: &mut Ctx<'_, 'r>,
    block: &Block<'r>,
    cells: &Value<'r>,
) -> Elab<'r, Value<'r>> {
    if let Value::Rigid(Head::Var(level), spine) = ctx.force(cells)?
        && spine.is_empty()
    {
        let ty = local_type(ctx, level)?;
        if matches!(ctx.force(&ty)?, Value::Array(_)) {
            return Ok(*cells);
        }
    }
    let builtins = *ctx.cx().signature().builtins();
    let (Some(eq), Some(nat), Some(length), Some(content)) = (
        builtins.type_con(Known::PreludeEqual),
        builtins.type_con(Known::PreludeNatural),
        builtins.global(Known::PreludeLength),
        builtins.type_con(Known::PreludeContent),
    ) else {
        return Ok(*cells);
    };
    let cell =
        lus_core::make::type_con_value(ctx.cx(), content, ctx.cx().region().run(vec![block.elem]));
    let long = applied(ctx, length, vec![cell, *cells])?;
    if crate::call::converts_as_is(ctx, &long, &block.count)? {
        return Ok(*cells);
    }
    let nat = lus_core::make::type_con_value(ctx.cx(), nat, ctx.cx().region().run(Vec::new()));
    let goal = lus_core::make::type_con_value(
        ctx.cx(),
        eq,
        ctx.cx().region().run(vec![nat, long, block.count]),
    );
    let proof = match ctx.ask_quietly(&goal, Origin::CHECKER)? {
        crate::holes::Asked::Proved(proof) => proof,
        crate::holes::Asked::Waits(_) | crate::holes::Asked::Refuted(_) => {
            ctx.hole(&goal, Origin::CHECKER)?.0
        }
    };
    let proof = ctx.eval(proof)?;
    Ok(lus_core::eval::form_value(
        ctx.cx().region(),
        lus_core::value::FormValue::Sized(*cells, proof),
    ))
}

/// The access to an array as the access to it with its content spelled
/// `to`, along a proof that the two lists are equal. The content of an
/// array is an erased array (`lang.md` 2.10), a list whose length is
/// decided, so the family of the cast is over the array and the equation
/// is the one between the two arrays, by `equal_contents_give_equal_arrays` of the prelude. It is
/// the one place that writes the cast of an access along an equation
/// between two contents of an array. `None` where the prelude has no
/// `cast`.
fn cast_cells<'r>(
    ctx: &mut Ctx<'_, 'r>,
    origin: Origin,
    term: TermId,
    block: &Block<'r>,
    to: &Value<'r>,
    lemma: TermId,
) -> Elab<'r, Option<TermId>> {
    let array_eq = ctx
        .cx()
        .signature()
        .builtins()
        .global(Known::PreludeEqualContentsGiveEqualArrays)
        .ok_or(ElabError::Core(CoreError::BadId))?;
    let to = &sized_cells(ctx, block, to)?;
    let from = block.cells()?;
    let mut terms = Vec::with_capacity(5);
    for value in [&block.elem, &block.count, from, to] {
        terms.push(ctx.quote(value)?);
    }
    terms.push(lemma);
    let head = ctx.add_mention(lus_core::make::Head::Global(array_eq), origin);
    let range = ctx.cx_mut().store_mut().add_terms(&terms);
    let proof = ctx.add(Term::App(head, range), origin);
    let array = Value::Array(ctx.cx().region().alloc((block.elem, block.count)));
    let family = |ctx: &mut Ctx<'_, 'r>, cells: &Value<'r>| with_cells(ctx, block, cells);
    crate::equal_types::cast_over(ctx, origin, term, &array, (from, to), &family, proof)
}

/// A token of type `found`, an `Access`, as the token whose argument at
/// `place` is `to`, along a proof that the two are equal (`lang.md` 3.4 and
/// 4.6). It gives the term and its type. A proof between the lists of two
/// contents of an array goes through `cast_cells`; any other is one step
/// of 3.4 at the argument. `None` where the checker makes no cast.
pub(crate) fn cast_token<'r>(
    ctx: &mut Ctx<'_, 'r>,
    origin: Origin,
    term: TermId,
    found: &Value<'r>,
    (place, to): (usize, &Value<'r>),
    along: Along,
) -> Elab<'r, Option<(TermId, Value<'r>)>> {
    let lemma = match along {
        Along::Argument(proof) => {
            return crate::equal_types::cast_along(ctx, origin, term, found, (place, to), proof);
        }
        Along::Count(proof) => return recount_token(ctx, origin, term, found, to, proof),
        Along::Cells(lemma) => lemma,
    };
    let Some(block) = block_in(ctx, found)?.filter(|block| block.cells.is_some()) else {
        return Ok(None);
    };
    let Some(cells) = held_value(ctx, to)? else {
        return Ok(None);
    };
    let Some(cast) = cast_cells(ctx, origin, term, &block, &cells, lemma)? else {
        return Ok(None);
    };
    let ty = with_cells(ctx, &block, &cells)?;
    Ok(Some((cast, ty)))
}

/// The parts of an access at a range of an array that a cast to another
/// count reads: the type of its cells, their count, the arguments of the
/// `at_offset` its address is written with, its content and its part.
struct Piece<'r> {
    elem: Value<'r>,
    count: Value<'r>,
    offset: Vec<Value<'r>>,
    content: Value<'r>,
    part: Value<'r>,
}

impl<'r> Piece<'r> {
    /// The parts of `ty`, an access at an array whose address is written
    /// `at_offset(base, from, count = count)`. `None` for any other.
    fn of(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, Option<Piece<'r>>> {
        let Some((Taken::Access, args)) = Taken::of_type(ctx, ty)? else {
            return Ok(None);
        };
        let [cell, at, content, part] = args.as_slice() else {
            return Ok(None);
        };
        let Some((elem, count)) = array_of(ctx, cell)? else {
            return Ok(None);
        };
        let Some(offset) = offset_of(ctx, at)? else {
            return Ok(None);
        };
        Ok(Some(Piece {
            elem,
            count,
            offset,
            content: *content,
            part: *part,
        }))
    }

    /// Its address, the same range at the count `count`.
    fn address(&self, ctx: &mut Ctx<'_, 'r>, count: &Value<'r>) -> Elab<'r, Value<'r>> {
        address_at(ctx, &self.offset, count)
    }

    /// Its content at the count `count`; see [`content_at`].
    fn content(
        &self,
        ctx: &Ctx<'_, 'r>,
        count: &Value<'r>,
        cells: Option<Value<'r>>,
    ) -> Elab<'r, Option<Value<'r>>> {
        content_at(ctx, &self.elem, &self.content, count, cells)
    }

    /// Its type at the count `count`, with the content `content`.
    fn access(
        &self,
        ctx: &mut Ctx<'_, 'r>,
        count: &Value<'r>,
        content: Value<'r>,
    ) -> Elab<'r, Value<'r>> {
        let access = ctx
            .cx()
            .signature()
            .builtins()
            .global(Known::MemoryAccess)
            .ok_or(ElabError::Core(CoreError::BadId))?;
        let cell = Value::Array(ctx.cx().region().alloc((self.elem, *count)));
        let at = self.address(ctx, count)?;
        applied(ctx, access, vec![cell, at, content, self.part])
    }
}

/// The content of an array of `elem` read at the count `count`: a full one
/// with the list it holds, or with `cells` where given, and an empty one
/// as it is. `None` for a content that is neither.
pub(crate) fn content_at<'r>(
    ctx: &Ctx<'_, 'r>,
    elem: &Value<'r>,
    content: &Value<'r>,
    count: &Value<'r>,
    cells: Option<Value<'r>>,
) -> Elab<'r, Option<Value<'r>>> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(init), Some(uninit)) = (
        builtins.ctor(Known::PreludeContentInitialized),
        builtins.ctor(Known::PreludeContentUninitialized),
    ) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let cell = Value::Array(ctx.cx().region().alloc((*elem, *count)));
    let full = match held_value(ctx, content)? {
        Some(held) => cells.unwrap_or(held),
        None if is_uninit(ctx, content)? => {
            return Ok(Some(lus_core::make::ctor_value(
                ctx.cx(),
                uninit,
                ctx.cx().region().run(vec![cell]),
            )));
        }
        None => return Ok(None),
    };
    Ok(Some(lus_core::make::ctor_value(
        ctx.cx(),
        init,
        ctx.cx().region().run(vec![cell, full]),
    )))
}

/// The arguments of `at_offset` an address is written with, the count last.
pub(crate) fn offset_of<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: &Value<'r>,
) -> Elab<'r, Option<Vec<Value<'r>>>> {
    let offset = ctx
        .cx()
        .signature()
        .builtins()
        .global(Known::MemoryAtOffset);
    let at = written(ctx, at)?;
    Ok(match call_of(ctx, &at)? {
        Some((id, args)) if Some(id) == offset && args.len() == 5 => Some(args),
        _ => None,
    })
}

/// The address `at_offset` with these arguments, at the count `count`.
pub(crate) fn address_at<'r>(
    ctx: &mut Ctx<'_, 'r>,
    offset: &[Value<'r>],
    count: &Value<'r>,
) -> Elab<'r, Value<'r>> {
    let at_offset = ctx
        .cx()
        .signature()
        .builtins()
        .global(Known::MemoryAtOffset)
        .ok_or(ElabError::Core(CoreError::BadId))?;
    let mut args = offset.to_vec();
    if let Some(last) = args.last_mut() {
        *last = *count;
    }
    applied(ctx, at_offset, args)
}

/// A token at a range of an array, `Access(at_offset(base, from, count =
/// m), content)`, as the token at that range at the count `to`, along a
/// proof of `Equal(m, to)` (`lang.md` 3.2). It gives the term and its type.
///
/// A full content owes the length of its list at the count it is read at,
/// so the family of the cast is over the tuple of the count and of that
/// length, `(count: Natural, long: Equal(length(cells), count))`: the list
/// stays as it is, and carries the proof of its length at `to`. The proof
/// of the cast is the tuple of the proof of the counts and of `Unit`, the
/// equality of two proofs of one proposition (`lang.md` 1.5). An empty
/// content owes nothing, and is cast along the count alone. `None` where
/// the token is no access at a range written so, a length is not proved,
/// or the prelude has no `cast`.
fn recount_token<'r>(
    ctx: &mut Ctx<'_, 'r>,
    origin: Origin,
    term: TermId,
    found: &Value<'r>,
    to: &Value<'r>,
    proof: TermId,
) -> Elab<'r, Option<(TermId, Value<'r>)>> {
    let Some(range) = Piece::of(ctx, found)? else {
        return Ok(None);
    };
    let builtins = *ctx.cx().signature().builtins();
    let (Some(eq), Some(nat), Some(length), Some(content), Some(unit), Some(one)) = (
        builtins.type_con(Known::PreludeEqual),
        builtins.type_con(Known::PreludeNatural),
        builtins.global(Known::PreludeLength),
        builtins.type_con(Known::PreludeContent),
        builtins.type_con(Known::PreludeUnit),
        builtins.ctor(Known::PreludeUnitUnit),
    ) else {
        return Ok(None);
    };
    let nat = lus_core::make::type_con_value(ctx.cx(), nat, ctx.cx().region().run(Vec::new()));
    let Some(cells) = held_value(ctx, &range.content)? else {
        if range.content(ctx, to, None)?.is_none() {
            return Ok(None);
        }
        let family = |ctx: &mut Ctx<'_, 'r>, count: &Value<'r>| -> Elab<'r, Value<'r>> {
            let empty = range
                .content(ctx, count, None)?
                .ok_or(ElabError::Core(CoreError::Malformed))?;
            range.access(ctx, count, empty)
        };
        let from = range.count;
        let made =
            crate::equal_types::cast_over(ctx, origin, term, &nat, (&from, to), &family, proof)?;
        return match made {
            Some(made) => Ok(Some((made, family(ctx, to)?))),
            None => Ok(None),
        };
    };
    let cell =
        lus_core::make::type_con_value(ctx.cx(), content, ctx.cx().region().run(vec![range.elem]));
    let long = applied(ctx, length, vec![cell, cells])?;
    let long_at = |ctx: &Ctx<'_, 'r>, count: Value<'r>| {
        lus_core::make::type_con_value(ctx.cx(), eq, ctx.cx().region().run(vec![nat, long, count]))
    };
    let mut proofs = Vec::with_capacity(2);
    for count in [range.count, *to] {
        let crate::holes::Asked::Proved(proved) = ctx.ask_quietly(&long_at(ctx, count), origin)?
        else {
            return Ok(None);
        };
        proofs.push(proved);
    }
    // `(count: Natural, long: Equal(length(cells), count))`.
    let depth = ctx.depth();
    let under = Lvl(depth.0.saturating_add(1));
    let names = [ctx.made_name("count"), ctx.made_name("long")];
    let nat_term = ctx.quote(&nat)?;
    let long_var = long_at(ctx, Value::var(depth));
    let long_term = lus_core::quote::quote(
        ctx.cx_mut(),
        under,
        &long_var,
        lus_core::quote::QuoteMode::Folded,
    )?;
    let telescope = ctx.cx_mut().store_mut().add_telescope(&[
        lus_term::term::Binder::new(names[0], nat_term, Written::None, false),
        lus_term::term::Binder::new(names[1], long_term, Written::None, false),
    ]);
    let tuple = ctx.add(Term::TupleTy(telescope, None), origin);
    let tuple_ty = ctx.eval(tuple)?;
    let mut ends = Vec::with_capacity(2);
    for (count, long) in [range.count, *to].into_iter().zip(proofs) {
        let count = ctx.quote(&count)?;
        let fields = ctx.cx_mut().store_mut().add_terms(&[count, long]);
        let made = ctx.add(Term::Tuple(tuple, fields), origin);
        ends.push(ctx.eval(made)?);
    }
    let [from, to_tuple] = <[Value<'r>; 2]>::try_from(ends).map_err(|_| CoreError::Malformed)?;
    // `(Equal(m, to), Unit)`, the equality of the two tuples.
    let counts = lus_core::make::type_con_value(
        ctx.cx(),
        eq,
        ctx.cx().region().run(vec![nat, range.count, *to]),
    );
    let counts = ctx.quote(&counts)?;
    let unit = lus_core::make::type_con_value(ctx.cx(), unit, ctx.cx().region().run(Vec::new()));
    let unit = lus_core::quote::quote(
        ctx.cx_mut(),
        under,
        &unit,
        lus_core::quote::QuoteMode::Folded,
    )?;
    let both = ctx.cx_mut().store_mut().add_telescope(&[
        lus_term::term::Binder::new(names[0], counts, Written::None, false),
        lus_term::term::Binder::new(names[1], unit, Written::None, false),
    ]);
    let both = ctx.add(Term::TupleTy(both, None), origin);
    let one = ctx.add_mention(lus_core::make::Head::Ctor(one), origin);
    let fields = ctx.cx_mut().store_mut().add_terms(&[proof, one]);
    let proof = ctx.add(Term::Tuple(both, fields), origin);
    let family = |ctx: &mut Ctx<'_, 'r>, tuple: &Value<'r>| -> Elab<'r, Value<'r>> {
        let count = lus_core::eval::project(ctx.cx(), *tuple, 0, names[0])?;
        let long = lus_core::eval::project(ctx.cx(), *tuple, 1, names[1])?;
        let sized = lus_core::eval::form_value(
            ctx.cx().region(),
            lus_core::value::FormValue::Sized(cells, long),
        );
        let full = range
            .content(ctx, &count, Some(sized))?
            .ok_or(ElabError::Core(CoreError::Malformed))?;
        range.access(ctx, &count, full)
    };
    let made = crate::equal_types::cast_over(
        ctx,
        origin,
        term,
        &tuple_ty,
        (&from, &to_tuple),
        &family,
        proof,
    )?;
    match made {
        Some(made) => Ok(Some((made, family(ctx, &to_tuple)?))),
        None => Ok(None),
    }
}

/// The type of the contents of the cells of an array of `elem`, and of
/// the list of them.
fn cells_types<'r>(ctx: &Ctx<'_, 'r>, elem: &Value<'r>) -> Elab<'r, (Value<'r>, Value<'r>)> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(content), Some(list)) = (
        builtins.type_con(Known::PreludeContent),
        builtins.type_con(Known::PreludeList),
    ) else {
        return Err(ElabError::Core(CoreError::BadId));
    };
    let held =
        lus_core::make::type_con_value(ctx.cx(), content, ctx.cx().region().run(vec![*elem]));
    let cells = lus_core::make::type_con_value(ctx.cx(), list, ctx.cx().region().run(vec![held]));
    Ok((held, cells))
}

/// The type of a local.
pub(crate) fn local_type<'r>(ctx: &Ctx<'_, 'r>, level: Lvl) -> Elab<'r, Value<'r>> {
    ctx.local_at(level)
        .map(|local| local.ty)
        .ok_or(ElabError::Core(CoreError::BadId))
}

/// A token bound to a name the checker makes, around what `body` makes.
pub(crate) fn bound_token<'r>(
    ctx: &mut Ctx<'_, 'r>,
    text: &str,
    (term, ty): (TermId, Value<'r>),
    origin: Origin,
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let here = ctx.locals_len();
    let name = ctx.made_name(text);
    let ty_term = ctx.quote(&ty)?;
    ctx.push_bound(None, name, ty, None);
    let rest = body(ctx);
    ctx.truncate_locals(here);
    Ok(binding(
        ctx,
        name,
        ty_term,
        Written::None,
        term,
        rest?,
        origin,
    ))
}

/// The last steps of a cut around one cell. The cells after it are spelled
/// `drop(.Successor(k), cells)`, by `drop_one_more_is_drop_of_successor` of the prelude, and then the
/// range of one cell is taken as the token at its cell. The pieces of a
/// `Device` have no content to spell.
fn after_cell<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    (single, rest): (Lvl, Lvl),
    (outer, index, to): (&Block<'r>, &Value<'r>, &Value<'r>),
    expected: &Value<'r>,
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let Some(cells) = &outer.cells else {
        return as_cell(ctx, made, single, (outer, index, to), expected, body);
    };
    let builtins = *ctx.cx().signature().builtins();
    let (Some(drop), Some(succ)) = (
        builtins.global(Known::PreludeDrop),
        builtins.ctor(Known::PreludeNaturalSuccessor),
    ) else {
        return Err(made.error());
    };
    let origin = made.at;
    let loc = ctx.loc(origin);
    let (held, _) = cells_types(ctx, &outer.elem)?;
    // drop(1, drop(k, cells)) is drop(.Successor(k), cells).
    let rest_ty = local_type(ctx, rest)?;
    let after = block_of(ctx, made, &rest_ty)?;
    let next = lus_core::make::ctor_value(ctx.cx(), succ, ctx.cx().region().run(vec![*index]));
    let back = applied(ctx, drop, vec![held, next, *cells])?;
    let lemma = stated(
        ctx,
        builtins.global(Known::PreludeDropOneMoreIsDropOfSuccessor),
        &[held, *index, *cells],
        origin,
    )?;
    let rest_term = crate::memory::var(ctx, rest, origin)?;
    let Some(cast) = cast_cells(ctx, origin, rest_term, &after, &back, lemma.0)? else {
        return Err(made.error());
    };
    crate::tokens::used_by(ctx, rest_term, loc, CUT_RANGE);
    let cast_ty = with_cells(ctx, &after, &back)?;
    let place = address_text(ctx, &after.at);
    bound_token(ctx, &place, (cast, cast_ty), origin, &mut |ctx| {
        as_cell(ctx, made, single, (outer, index, to), expected, &mut *body)
    })
}

/// The token at a range of one cell as the token at its cell (`as_cell` of
/// `memory.lus`, `as_cell_device` of `device.lus`), around what `body`
/// makes. The content of an access is spelled `[content_at(cells, k)]`
/// first, by `one_cell_at_index_is_its_content` of the prelude. A `Device` has none to spell.
fn as_cell<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    single: Lvl,
    (outer, index, to): (&Block<'r>, &Value<'r>, &Value<'r>),
    expected: &Value<'r>,
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let Some(moves) = outer.taken.by_range(ctx) else {
        return Err(made.error());
    };
    let origin = made.at;
    let loc = ctx.loc(origin);
    let single_term = crate::memory::var(ctx, single, origin)?;
    let given = match &outer.cells {
        Some(cells) => one_content(ctx, made, (single, single_term), (outer, cells), index)?,
        None => (single_term, local_type(ctx, single)?),
    };
    let (as_cell, by) = moves.as_cell;
    let floor = ctx.request_floor();
    let called = crate::call::apply_named(
        ctx,
        as_cell,
        &[(moves.token, Entry::Term(given.0, given.1))],
        origin,
        by,
    )?;
    crate::tokens::settle_statement(ctx, floor)?;
    crate::tokens::used_by(ctx, single_term, loc, by);
    let place = address_text(ctx, &outer.at);
    let shown = show(ctx, index);
    let text = format!("{place}[{shown}]");
    let labels = vec![text.clone()];
    let name = ctx.made_name(&format!("{text}.cell"));
    with_tuple(
        ctx,
        (called.term, called.result),
        name,
        origin,
        expected,
        Some(&labels),
        &mut |ctx, levels| {
            let [cell] = levels.as_slice() else {
                return Err(ElabError::Core(CoreError::Malformed));
            };
            at_its_index(ctx, made, *cell, (to, by), &text, &mut *body)
        },
    )
}

/// The access to a range of one cell of the array whose content is
/// `cells`, with its content spelled `[content_at(cells, k)]`, by
/// `one_cell_at_index_is_its_content` of the prelude (`lang.md` 2.10): the term and its type.
fn one_content<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    (single, single_term): (Lvl, TermId),
    (outer, cells): (&Block<'r>, &Value<'r>),
    index: &Value<'r>,
) -> Elab<'r, (TermId, Value<'r>)> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(cons), Some(nil), Some(content_at), Some(take_one)) = (
        builtins.ctor(Known::PreludeListPrepend),
        builtins.ctor(Known::PreludeListNil),
        builtins.global(Known::PreludeContentAt),
        builtins.global(Known::PreludeOneCellAtIndexIsItsContent),
    ) else {
        return Err(made.error());
    };
    let origin = made.at;
    let elem = outer.elem;
    let (held, cells_ty) = cells_types(ctx, &elem)?;
    let single_ty = local_type(ctx, single)?;
    let range = block_of(ctx, made, &single_ty)?;
    // take(1, drop(k, cells)) is [content_at(cells, k)].
    let at_index = applied(ctx, content_at, vec![elem, *cells, *index])?;
    let empty = lus_core::make::ctor_value(ctx.cx(), nil, ctx.cx().region().run(vec![held]));
    let alone = lus_core::make::ctor_value(
        ctx.cx(),
        cons,
        ctx.cx().region().run(vec![held, at_index, empty]),
    );
    let elem_ty = type_of(ctx, &elem)?;
    let nat_ty = nat_type(ctx)?;
    let entries = [
        ("T", Entry::Term(ctx.quote(&elem)?, elem_ty)),
        ("c", Entry::Term(ctx.quote(cells)?, cells_ty)),
        ("i", Entry::Term(ctx.quote(index)?, nat_ty)),
    ];
    let floor = ctx.request_floor();
    let lemma = crate::call::apply_named(
        ctx,
        take_one,
        &entries,
        origin,
        "one_cell_at_index_is_its_content",
    )?;
    crate::tokens::settle_statement(ctx, floor)?;
    let Some(cast) = cast_cells(ctx, origin, single_term, &range, &alone, lemma.term)? else {
        return Err(made.error());
    };
    let cast_ty = with_cells(ctx, &range, &alone)?;
    Ok((cast, cast_ty))
}

/// The token at a cell that a cut took out, brought to the address the
/// outermost array gives the cell, around what `body` makes
/// (`lang.md` 2.10): the cell is cell 0 of a range of one cell, which is a
/// cell of the range it was cut from, and so on outwards, by the law
/// `cell_of_offset_range_is_shifted_cell` at each step. The equation between the two addresses
/// is stated, so that the token is known at either, and it is cast along
/// it. `by` names the move that took the cell out.
fn at_its_index<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    cell: Lvl,
    (to, by): (&Value<'r>, &str),
    text: &str,
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(eq), Some(trans)) = (
        builtins.type_con(Known::PreludeEqual),
        builtins.global(Known::PreludeTransitivity),
    ) else {
        return body(ctx);
    };
    let origin = made.at;
    let loc = ctx.loc(origin);
    let ty = local_type(ctx, cell)?;
    let Some((_, args)) = Taken::of_type(ctx, &ty)? else {
        return Err(made.error());
    };
    let (Some(elem), Some(first)) = (args.first(), args.get(1)) else {
        return Err(made.error());
    };
    let ref_ty = crate::memory::ref_of(ctx, *elem)?;
    // The proof that the address the cut gave is `to`, one law at a time.
    let mut current = *first;
    let mut proof: Option<TermId> = None;
    let join = |ctx: &mut Ctx<'_, 'r>,
                proof: Option<TermId>,
                (from, next): (&Value<'r>, &Value<'r>),
                step: TermId|
     -> Elab<'r, TermId> {
        let Some(before) = proof else {
            return Ok(step);
        };
        let mut terms = Vec::with_capacity(6);
        for part in [&ref_ty, first, from, next] {
            terms.push(ctx.quote(part)?);
        }
        terms.push(before);
        terms.push(step);
        let head = ctx.add_mention(lus_core::make::Head::Global(trans), origin);
        let range = ctx.cx_mut().store_mut().add_terms(&terms);
        Ok(ctx.add(Term::App(head, range), origin))
    };
    for _ in 0..crate::path::MAX_PATH {
        let Some(Step::Cell { base, index }) = written_step(ctx, &current)? else {
            break;
        };
        let range = match written_step(ctx, &base)? {
            Some(range @ Step::Range { .. }) => range,
            // A range a call gave is a local, and an equation in scope says
            // which range it is: the cell is the cell of that range, by
            // congruence along it (`lang.md` 2.10).
            _ => {
                let Some((written, range @ Step::Range { .. }, level, flipped)) =
                    crate::address::equated_by(ctx, &base)?
                else {
                    break;
                };
                let Some((step, next)) =
                    cell_of_equated(ctx, &current, (&written, level, flipped), &ref_ty, origin)?
                else {
                    break;
                };
                proof = Some(join(ctx, proof, (&current, &next), step)?);
                current = next;
                range
            }
        };
        let Step::Range {
            base: outer,
            from,
            count,
        } = range
        else {
            break;
        };
        let outer_ty = type_of(ctx, &outer)?;
        let Some((inner, cells)) = crate::memory::pointee(ctx, &outer_ty)?
            .map(|pointed| array_of(ctx, &pointed))
            .transpose()?
            .flatten()
        else {
            break;
        };
        let (law, law_ty) = stated(
            ctx,
            builtins.global(Known::MemoryCellOfOffsetRangeIsShiftedCell),
            &[inner, cells, outer, from, count, index],
            origin,
        )?;
        let Value::TypeCon(_, sides, ..) = ctx.force(&law_ty)? else {
            break;
        };
        let Some(next) = sides.get(2).cloned() else {
            break;
        };
        proof = Some(join(ctx, proof, (&current, &next), law)?);
        current = next;
    }
    // The laws spell the index as a sum: the arithmetic of `lang.md` 3.1
    // says it is the index asked, and the two addresses are then the same
    // by congruence.
    if !crate::call::converts_as_is(ctx, &current, to)?
        && let Some(last) = same_cell(ctx, &current, to, &ref_ty, origin)?
    {
        proof = Some(join(ctx, proof, (&current, to), last)?);
        current = *to;
    }
    let Some(proof) = proof else {
        return body(ctx);
    };
    let fact = lus_core::make::type_con_value(
        ctx.cx(),
        eq,
        ctx.cx().region().run(vec![ref_ty, *first, current]),
    );
    with_fact(ctx, (proof, fact), origin, &mut |ctx| {
        let stated = Lvl(ctx.depth().0.saturating_sub(1));
        let proof = crate::memory::var(ctx, stated, origin)?;
        let term = crate::memory::var(ctx, cell, origin)?;
        let Some((cast, cast_ty)) =
            crate::equal_types::cast_along(ctx, origin, term, &ty, (1, &current), proof)?
        else {
            return Err(made.error());
        };
        crate::tokens::used_by(ctx, term, loc, by);
        bound_token(ctx, text, (cast, cast_ty), origin, &mut *body)
    })
}

/// The proof that the cell `at_cell(base, k)`, with `base` a local, is
/// `at_cell(written, k)`, where the equation at `level` says that `base` is
/// `written` (or, `flipped`, that `written` is `base`): `congruence` along
/// it of `function (b) { at_cell(b, k) }`. With the second cell. `None`
/// where `at` is no cell.
fn cell_of_equated<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: &Value<'r>,
    (written, level, flipped): (&Value<'r>, Lvl, bool),
    ref_ty: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<(TermId, Value<'r>)>> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(cong), Some(at_cell), Some(symmetry)) = (
        builtins.global(Known::PreludeCongruence),
        builtins.global(Known::MemoryAtCell),
        builtins.global(Known::PreludeSymmetry),
    ) else {
        return Ok(None);
    };
    let Some((id, parts)) = call_of(ctx, at)? else {
        return Ok(None);
    };
    let [elem, cells, base, index] = parts.as_slice() else {
        return Ok(None);
    };
    if id != at_cell {
        return Ok(None);
    }
    let base_ty = type_of(ctx, base)?;
    let base_term = ctx.quote(&base_ty)?;
    // The equation, base == written.
    let mut equation = crate::memory::var(ctx, level, origin)?;
    if flipped {
        let terms = [base_term, ctx.quote(written)?, ctx.quote(base)?, equation];
        let head = ctx.add_mention(lus_core::make::Head::Global(symmetry), origin);
        let range = ctx.cx_mut().store_mut().add_terms(&terms);
        equation = ctx.add(Term::App(head, range), origin);
    }
    // function (b: Pointer(Array(T, n))) { at_cell(T, n, b, k) }
    let before = ctx.locals_len();
    let name = ctx.no_name();
    let bound = ctx.push_bound(None, name, base_ty, Some(lus_term::ids::Mark::Erased));
    let body = applied(ctx, at_cell, vec![*elem, *cells, Value::var(bound), *index])
        .and_then(|value| ctx.quote(&value));
    ctx.truncate_locals(before);
    let body = body?;
    let telescope = ctx
        .cx_mut()
        .store_mut()
        .add_telescope(&[lus_term::term::Binder::new(
            name,
            base_term,
            Written::None,
            false,
        )]);
    let family = ctx.add(Term::Lam(telescope, body), origin);
    let ref_term = ctx.quote(ref_ty)?;
    let base_value = ctx.quote(base)?;
    let written_term = ctx.quote(written)?;
    let step = crate::bundled::cong_call(
        ctx,
        cong,
        [
            base_term,
            ref_term,
            family,
            base_value,
            written_term,
            equation,
        ],
        origin,
    )?;
    let next = applied(ctx, at_cell, vec![*elem, *cells, *written, *index])?;
    Ok(Some((step, next)))
}

/// `Natural` of the prelude.
fn nat_type<'r>(ctx: &mut Ctx<'_, 'r>) -> Elab<'r, Value<'r>> {
    let nat = ctx
        .cx()
        .signature()
        .builtins()
        .type_con(Known::PreludeNatural)
        .ok_or(ElabError::Core(CoreError::BadId))?;
    Ok(lus_core::make::type_con_value(
        ctx.cx(),
        nat,
        ctx.cx().region().run(Vec::new()),
    ))
}

/// The type of a value, where the core reads it.
fn type_of<'r>(ctx: &mut Ctx<'_, 'r>, value: &Value<'r>) -> Elab<'r, Value<'r>> {
    crate::memory::type_of_value(ctx, value).ok_or(ElabError::Core(CoreError::Malformed))
}

/// How deep the moves of one mend of an array nest before the checker
/// stops: a guard of its stack, as `MAX_DEPTH` is. Each move is charged to
/// the work of the definition besides.
const MAX_MENDS: u32 = lus_term::error::MAX_DEPTH;

/// The unused token of `taken` in scope at an address, by conversion, or by
/// a proof that its address is the one asked, which is given with it. An
/// access at a range held at a count that 3.1 proves the one asked is read
/// at that count first, and the proof of the counts is given too.
fn found_at<'r>(
    ctx: &mut Ctx<'_, 'r>,
    taken: Taken,
    at: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<FoundPiece<'r>>> {
    let former = taken.former(ctx).ok_or(ElabError::Core(CoreError::BadId))?;
    if let Some((token, _)) = token_at(ctx, (former, taken.arity()), at)? {
        return Ok(Some((token, None, None)));
    }
    let Some(at_ty) = crate::memory::type_of_value(ctx, at) else {
        return Ok(None);
    };
    for token in crate::tokens::unused(ctx)? {
        let Some(args) = arguments_of(ctx, &token.ty, former, taken.arity())? else {
            continue;
        };
        let (Some(cell), Some(address)) = (args.first(), args.get(1)) else {
            continue;
        };
        let held_ty = crate::memory::ref_of(ctx, *cell)?;
        if crate::call::converts_as_is(ctx, &held_ty, &at_ty)? {
            if let Some(Some(proof)) =
                crate::memory::same_or_proved(ctx, at, address, &at_ty, origin)?
            {
                return Ok(Some((token, None, Some(proof))));
            }
            continue;
        }
        // A range held at another count that 3.1 proves the one of the
        // piece is the piece at that count (`lang.md` 3.2).
        if taken != Taken::Access {
            continue;
        }
        let Some((address, count, recount)) = recounted(ctx, cell, (address, at), &at_ty, origin)?
        else {
            continue;
        };
        if let Some(proof) = crate::memory::same_or_proved(ctx, at, &address, &at_ty, origin)? {
            return Ok(Some((token, Some((count, recount)), proof)));
        }
    }
    Ok(None)
}

/// A token in scope that is a piece of a mend: the token, the count it is
/// cast to first with the proof, and the proof its address is cast along.
type FoundPiece<'r> = (Unused<'r>, Option<(Value<'r>, TermId)>, Option<TermId>);

/// The address a token at a range of an array has at the count of the
/// pointer type `at_ty`, where its own count is another that 3.1 proves
/// equal to it (`lang.md` 3.2): that address, the count, and the proof that
/// the token's count is it. `None` where the token's address is no range
/// written `at_offset`, or the counts are not so.
fn recounted<'r>(
    ctx: &mut Ctx<'_, 'r>,
    cell: &Value<'r>,
    (address, asked_at): (&Value<'r>, &Value<'r>),
    at_ty: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<(Value<'r>, Value<'r>, TermId)>> {
    let Some(asked) = crate::memory::pointee(ctx, at_ty)? else {
        return Ok(None);
    };
    let (Some((elem, count)), Some((held_elem, held_count))) =
        (array_of(ctx, &asked)?, array_of(ctx, cell)?)
    else {
        return Ok(None);
    };
    if !crate::call::converts_as_is(ctx, &elem, &held_elem)?
        || !crate::equal_types::is_known(ctx, &count)?
        || !crate::equal_types::is_known(ctx, &held_count)?
    {
        return Ok(None);
    }
    let Some(offset) = offset_of(ctx, address)? else {
        return Ok(None);
    };
    // A whole array is not read at another count: its count is the one of
    // its type.
    if offset_of(ctx, asked_at)?.is_none() || !starts_alike(ctx, asked_at, address, origin)? {
        return Ok(None);
    }
    let nat = nat_type(ctx)?;
    let Rest4::Cast(Along::Argument(proof)) =
        same_by_proof(ctx, &count, &held_count, &nat, origin)?
    else {
        return Ok(None);
    };
    Ok(Some((address_at(ctx, &offset, &count)?, count, proof)))
}

/// A piece of an array as a mend takes it: the token as it stands in
/// scope, and the term and the type it is given as, at the address `at`
/// (`lang.md` 4.6). A piece that a call gave back at another spelling of
/// its address is cast along the proof that the two are one, and one at
/// another count to the count of the piece first (`lang.md` 3.2).
fn piece_at<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    at: &Value<'r>,
    (token, count, proof): &FoundPiece<'r>,
) -> Elab<'r, (TermId, TermId, Value<'r>)> {
    let origin = made.at;
    let (path, _, ty) = crate::tokens::at_path(ctx, token.root, &token.steps, origin)?;
    let (given, ty) = match count {
        Some((count, recount)) => {
            recount_token(ctx, origin, path, &ty, count, *recount)?.ok_or_else(|| made.error())?
        }
        None => (path, ty),
    };
    let Some(proof) = *proof else {
        return Ok((path, given, ty));
    };
    let Some((cast, cast_ty)) =
        crate::equal_types::cast_along(ctx, origin, given, &ty, (1, at), proof)?
    else {
        return Err(made.error());
    };
    Ok((path, cast, cast_ty))
}

/// Where the array at `at` was cut, read off a piece of it of `taken` in
/// scope: the piece, or one it was cut into, is a range of the array, and
/// the range starts at 0 with as many cells as the cut left before it, or
/// starts where the cut was.
fn cut_point<'r>(
    ctx: &mut Ctx<'_, 'r>,
    taken: Taken,
    at: &Value<'r>,
) -> Elab<'r, Option<Value<'r>>> {
    let former = taken.former(ctx).ok_or(ElabError::Core(CoreError::BadId))?;
    // The front of the cut says where it was. The pieces of a back that was
    // cut again start further on, and are read only where no front is here.
    let mut further = None;
    for token in crate::tokens::unused(ctx)? {
        let Some(args) = arguments_of(ctx, &token.ty, former, taken.arity())? else {
            continue;
        };
        let Some(address) = args.get(1) else {
            continue;
        };
        let mut current = written(ctx, address)?;
        for _ in 0..crate::path::MAX_PATH {
            match crate::address::step(ctx, &current)? {
                Some(Step::Range { base, from, count }) => {
                    if crate::call::converts_as_is(ctx, &base, at)? {
                        match ctx.force(&from)? {
                            Value::Nat(number) if *number == BigUint::from(0u32) => {
                                return Ok(Some(count));
                            }
                            _ => further = further.or(Some(from)),
                        }
                        break;
                    }
                    current = written(ctx, &base)?;
                }
                Some(Step::Cell { base, .. }) => current = written(ctx, &base)?,
                // A field or the bytes of a cell ends the array.
                Some(Step::Field { .. } | Step::Bytes { .. }) | None => break,
            }
        }
    }
    Ok(further)
}

/// Where the range at `at` is cut, read off a piece in scope that is
/// written at an address of the array the range is of, and not of the range
/// (`lang.md` 2.10): a token that a call gave back, or a field of a tuple,
/// names its piece that way. A piece that starts where the range does and
/// is written with another count says how many cells the cut left before
/// it, and a piece that starts further on and ends inside the range says
/// where the cut was. `count` is how many cells the range has, and the
/// pieces read are of `taken`.
fn cut_inside<'r>(
    ctx: &mut Ctx<'_, 'r>,
    taken: Taken,
    (at, count): (&Value<'r>, &Value<'r>),
    origin: Origin,
) -> Elab<'r, Option<Value<'r>>> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(former), Some(sub)) = (
        taken.former(ctx),
        builtins.global(Known::PreludeTruncatedDifference),
    ) else {
        return Ok(None);
    };
    let here = inside(ctx, at)?;
    if here.steps == 0 {
        return Ok(None);
    }
    let end = sum(ctx, &here.start, count)?;
    let one = Value::Nat(ctx.cx().region().nat(1u32.into()));
    // The piece that starts the range says how long the front is, as its
    // count is written. One that starts further on is read only where no
    // such piece is here.
    let mut further = None;
    for token in crate::tokens::unused(ctx)? {
        let Some(args) = arguments_of(ctx, &token.ty, former, taken.arity())? else {
            continue;
        };
        let Some(address) = args.get(1) else {
            continue;
        };
        let place = inside(ctx, address)?;
        if place.steps == 0 || !crate::call::converts_as_is(ctx, &place.root, &here.root)? {
            continue;
        }
        let cells = place.count.unwrap_or(one);
        // A piece of no cell names no cut of this range: it is the front of
        // a cut at this start of an array that holds the range, and the
        // range starts after it as much as at it.
        let none = match ctx.force(&cells)? {
            Value::Nat(number) => *number == BigUint::from(0u32),
            _ => {
                let zero = Value::Nat(ctx.cx().region().nat(0u32.into()));
                let at_most = order(ctx, false, &cells, &zero)?;
                proved(ctx, &at_most, origin)?
            }
        };
        if none {
            continue;
        }
        let same_start = crate::call::converts_as_is(ctx, &place.start, &here.start)? || {
            let after = order(ctx, false, &here.start, &place.start)?;
            let before = order(ctx, false, &place.start, &here.start)?;
            proved(ctx, &after, origin)? && proved(ctx, &before, origin)?
        };
        if same_start {
            if crate::call::converts_as_is(ctx, &cells, count)? {
                continue;
            }
            // The back of the cut may have no cell: it is a piece all the
            // same, and the mend takes it.
            let fits = order(ctx, false, &cells, count)?;
            if proved(ctx, &fits, origin)? {
                return Ok(Some(cells));
            }
            continue;
        }
        if further.is_some() {
            continue;
        }
        let after = order(ctx, true, &here.start, &place.start)?;
        if !proved(ctx, &after, origin)? {
            continue;
        }
        let piece_end = sum(ctx, &place.start, &cells)?;
        let within = order(ctx, false, &piece_end, &end)?;
        if proved(ctx, &within, origin)? {
            further = Some(applied(ctx, sub, vec![place.start, here.start])?);
        }
    }
    Ok(further)
}

/// The law that says where a range of a range is in the array the outer
/// range is of (`offset_of_offset` of `memory.lus`), stated for an address,
/// around what `body` makes: a piece in scope that is written at an address
/// of the array is then proved at this one (`lang.md` 3.2).
fn range_in_the_array<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    at: &Value<'r>,
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let builtins = *ctx.cx().signature().builtins();
    let Some(Step::Range {
        base,
        from: inner_from,
        count: inner_count,
    }) = written_step(ctx, at)?
    else {
        return body(ctx);
    };
    let Some(Step::Range {
        base: outer,
        from,
        count,
    }) = written_step(ctx, &base)?
    else {
        return body(ctx);
    };
    let outer_ty = type_of(ctx, &outer)?;
    let Some((elem, cells)) = crate::memory::pointee(ctx, &outer_ty)?
        .map(|pointed| array_of(ctx, &pointed))
        .transpose()?
        .flatten()
    else {
        return body(ctx);
    };
    let law = stated(
        ctx,
        builtins.global(Known::MemoryOffsetOfOffset),
        &[elem, cells, outer, from, count, inner_from, inner_count],
        made.at,
    )?;
    with_fact(ctx, law, made.at, body)
}

/// The laws that say where a cell of a range is in the array the range is
/// of (`cell_of_offset_range_is_shifted_cell` of `memory.lus`), one for each range the address
/// goes through, stated around what `body` makes: an access to that cell
/// that is written at an index of the array is then proved at this address
/// (`lang.md` 3.2).
fn cell_in_the_array<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    at: &Value<'r>,
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let builtins = *ctx.cx().signature().builtins();
    let Some(Step::Cell { base, index }) = written_step(ctx, at)? else {
        return body(ctx);
    };
    let Some(Step::Range {
        base: outer,
        from,
        count,
    }) = written_step(ctx, &base)?
    else {
        return body(ctx);
    };
    let outer_ty = type_of(ctx, &outer)?;
    let Some((elem, cells)) = crate::memory::pointee(ctx, &outer_ty)?
        .map(|pointed| array_of(ctx, &pointed))
        .transpose()?
        .flatten()
    else {
        return body(ctx);
    };
    let law = stated(
        ctx,
        builtins.global(Known::MemoryCellOfOffsetRangeIsShiftedCell),
        &[elem, cells, outer, from, count, index],
        made.at,
    )?;
    let Value::TypeCon(_, sides, ..) = ctx.force(&law.1)? else {
        return body(ctx);
    };
    let Some(next) = sides.get(2).cloned() else {
        return body(ctx);
    };
    with_fact(ctx, law, made.at, &mut |ctx| {
        cell_in_the_array(ctx, made, &next, &mut *body)
    })
}

/// Puts the token of `taken` at the array at `at` back in scope, around
/// what `then` makes, from the pieces it was cut into (`lang.md` 4.6): the
/// two ranges of its last cut, each put back first where it was cut
/// further, are mended (`mend` of `memory.lus`, `mend_device` of
/// `device.lus`), and a range of one cell whose cell was taken out is the
/// token at that cell again (`as_array`, `as_array_device`). The content of
/// an access that is mended is spelled as `lang.md` 2.10 says, by the
/// lemmas of the prelude.
fn restore<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    taken: Taken,
    at: &Value<'r>,
    depth: u32,
    expected: &Value<'r>,
    then: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    if depth >= MAX_MENDS || ctx.cx().charge(lus_core::eval::SEARCH_STEP).is_err() {
        return Err(at_the_most_mends(made.error()));
    }
    let builtins = *ctx.cx().signature().builtins();
    let origin = made.at;
    if found_at(ctx, taken, at, origin)?.is_some() {
        return then(ctx);
    }
    let at_ty = type_of(ctx, at)?;
    let Some(cell) = crate::memory::pointee(ctx, &at_ty)? else {
        return Err(made.error());
    };
    let Some((elem, count)) = array_of(ctx, &cell)? else {
        return Err(made.error());
    };
    let next = depth.saturating_add(1);
    if let Some(k) = cut_point(ctx, taken, at)? {
        let (Some(at_offset), Some(sub)) = (
            builtins.global(Known::MemoryAtOffset),
            builtins.global(Known::PreludeTruncatedDifference),
        ) else {
            return Err(made.error());
        };
        let zero = Value::Nat(ctx.cx().region().nat(0u32.into()));
        let left = applied(ctx, at_offset, vec![elem, count, *at, zero, k])?;
        let after = applied(ctx, sub, vec![count, k])?;
        let right = applied(ctx, at_offset, vec![elem, count, *at, k, after])?;
        return restore(ctx, made, taken, &left, next, expected, &mut |ctx| {
            restore(ctx, made, taken, &right, next, expected, &mut |ctx| {
                mend_two(
                    ctx,
                    made,
                    taken,
                    (at, &k),
                    (&left, &right),
                    expected,
                    &mut *then,
                )
            })
        });
    }
    // The pieces are written at addresses of the array this range is of:
    // the law of each of the two ranges of the cut is stated first.
    if let Some(k) = cut_inside(ctx, taken, (at, &count), origin)? {
        let (Some(at_offset), Some(sub)) = (
            builtins.global(Known::MemoryAtOffset),
            builtins.global(Known::PreludeTruncatedDifference),
        ) else {
            return Err(made.error());
        };
        let zero = Value::Nat(ctx.cx().region().nat(0u32.into()));
        let left = applied(ctx, at_offset, vec![elem, count, *at, zero, k])?;
        let after = applied(ctx, sub, vec![count, k])?;
        let right = applied(ctx, at_offset, vec![elem, count, *at, k, after])?;
        return range_in_the_array(ctx, made, &left, &mut |ctx| {
            range_in_the_array(ctx, made, &right, &mut |ctx| {
                restore(ctx, made, taken, &left, next, expected, &mut |ctx| {
                    restore(ctx, made, taken, &right, next, expected, &mut |ctx| {
                        mend_two(
                            ctx,
                            made,
                            taken,
                            (at, &k),
                            (&left, &right),
                            expected,
                            &mut *then,
                        )
                    })
                })
            })
        });
    }
    // A range of one cell whose cell was taken out.
    let (Some(at_cell), Some(moves), Some(former)) = (
        builtins.global(Known::MemoryAtCell),
        taken.by_range(ctx),
        taken.former(ctx),
    ) else {
        return Err(made.error());
    };
    let access = (former, taken.arity());
    let zero = Value::Nat(ctx.cx().region().nat(0u32.into()));
    let cell_at = applied(ctx, at_cell, vec![elem, count, *at, zero])?;
    let cell_ty = crate::memory::ref_of(ctx, elem)?;
    let cell = (&elem, &cell_at, &cell_ty);
    let globals = (moves, access);
    // A cell that a cut took out of this range is known at this address.
    // One written at an index of the array is proved here by the laws.
    if cell_here(ctx, cell, access, origin)?.is_some() {
        return cell_as_array(ctx, made, (at, &at_ty), cell, globals, expected, then);
    }
    // The cell holds a record that was cut by field: it is mended first, a
    // move of its own written in front of this one (`lang.md` 4.6).
    if let Some(mended) = record_cut_at(ctx, taken, (&cell_at, &cell_ty), origin)? {
        return Err(ElabError::Move(Box::new(Move {
            kind: Kind::Mend(mended),
            ..made.clone()
        })));
    }
    // The cell holds an array whose access was cut: its pieces are mended
    // first, at the address they name it by (`lang.md` 2.10 and 4.6).
    if array_of(ctx, &elem)?.is_some()
        && let Some(array) = array_cut_at(ctx, taken, (&cell_at, &cell_ty), origin)?
    {
        return Err(ElabError::Move(Box::new(Move {
            kind: Kind::MendArray { taken, at: array },
            ..made.clone()
        })));
    }
    cell_in_the_array(ctx, made, &cell_at, &mut |ctx| {
        cell_as_array(ctx, made, (at, &at_ty), cell, globals, expected, &mut *then)
    })
}

/// The array in the cell at `cell_at`, as the pieces cut from it name it,
/// where a token in scope is a cell or a range of it: by conversion, or by
/// a proof that the two addresses are one.
fn array_cut_at<'r>(
    ctx: &mut Ctx<'_, 'r>,
    taken: Taken,
    (cell_at, cell_ty): (&Value<'r>, &Value<'r>),
    origin: Origin,
) -> Elab<'r, Option<Value<'r>>> {
    let Some(former) = taken.former(ctx) else {
        return Ok(None);
    };
    let mut here = |ctx: &mut Ctx<'_, 'r>, base: &Value<'r>| {
        at_or_proved(ctx, base, (cell_at, cell_ty), origin)
    };
    cut_below(ctx, (former, taken.arity()), Through::Arrays, &mut here)
}

/// Whether `address` is the cell at `cell_at`: by conversion, or by a
/// proof that the two addresses are one.
fn at_or_proved<'r>(
    ctx: &mut Ctx<'_, 'r>,
    address: &Value<'r>,
    (cell_at, cell_ty): (&Value<'r>, &Value<'r>),
    origin: Origin,
) -> Elab<'r, bool> {
    Ok(crate::memory::same_or_proved(ctx, cell_at, address, cell_ty, origin)?.is_some())
}

/// The mend by field of the record in the cell at `cell_at`, where it was
/// cut: the shell of its access, or the `Device` of a field of it, is in
/// scope at that address, by conversion or by a proof.
fn record_cut_at<'r>(
    ctx: &mut Ctx<'_, 'r>,
    taken: Taken,
    (cell_at, cell_ty): (&Value<'r>, &Value<'r>),
    origin: Origin,
) -> Elab<'r, Option<Mended<'r>>> {
    match taken {
        // The record is at the address the `Device`s of its fields name it
        // by, which may be another spelling of the cell.
        Taken::Device => {
            let Some(device) = taken.former(ctx) else {
                return Ok(None);
            };
            let mut here = |ctx: &mut Ctx<'_, 'r>, base: &Value<'r>| {
                at_or_proved(ctx, base, (cell_at, cell_ty), origin)
            };
            // The record as its fields name it, `at_cell` folded.
            match cut_below(ctx, (device, 3), Through::Fields, &mut here)? {
                Some(at) => Ok(Some(Mended::Device {
                    at: ctx.force(&at)?,
                })),
                None => Ok(None),
            }
        }
        Taken::Access => {
            let Some(shell) = ctx.cx().signature().builtins().global(Known::MemoryShell) else {
                return Ok(None);
            };
            for token in crate::tokens::unused(ctx)? {
                let Some(args) = arguments_of(ctx, &token.ty, shell, crate::memory::SHELL_ARITY)?
                else {
                    continue;
                };
                let Some(address) = args.get(1) else {
                    continue;
                };
                if at_or_proved(ctx, address, (cell_at, cell_ty), origin)? {
                    return Ok(Some(Mended::Access {
                        shell: Token::of(&token),
                        asked: None,
                        params: Vec::new(),
                        spelled: false,
                    }));
                }
            }
            Ok(None)
        }
    }
}

/// The unused token of a former of `arity` arguments in scope at the cell
/// at `cell_at`, by conversion, or by a proof that its address is that
/// one, which is given with it.
fn cell_here<'r>(
    ctx: &mut Ctx<'_, 'r>,
    (elem, cell_at, cell_ty): (&Value<'r>, &Value<'r>, &Value<'r>),
    (former, arity): (Former, usize),
    origin: Origin,
) -> Elab<'r, Option<(Unused<'r>, Option<TermId>)>> {
    for token in crate::tokens::unused(ctx)? {
        let Some(args) = arguments_of(ctx, &token.ty, former, arity)? else {
            continue;
        };
        let (Some(held), Some(address)) = (args.first(), args.get(1)) else {
            continue;
        };
        if !crate::call::converts_as_is(ctx, held, elem)? {
            continue;
        }
        if let Some(proof) = crate::memory::same_or_proved(ctx, cell_at, address, cell_ty, origin)?
        {
            return Ok(Some((token, proof)));
        }
    }
    Ok(None)
}

/// The token at a cell in scope as the token at the range of one cell at
/// `at` (`as_array` of `memory.lus`, `as_array_device` of `device.lus`),
/// around what `then` makes. The cell is known at the address the
/// outermost array gives it, or at the one a call gave back: the token is
/// cast along the proof that it is cell 0 of this range.
fn cell_as_array<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    (at, at_ty): (&Value<'r>, &Value<'r>),
    (elem, cell_at, cell_ty): (&Value<'r>, &Value<'r>, &Value<'r>),
    (moves, access): (ByRange, (Former, usize)),
    expected: &Value<'r>,
    then: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let origin = made.at;
    let loc = ctx.loc(origin);
    let Some((token, proof)) = cell_here(ctx, (elem, cell_at, cell_ty), access, origin)? else {
        return Err(made.error());
    };
    let (path, _, ty) = crate::tokens::at_path(ctx, token.root, &token.steps, origin)?;
    let (given, given_ty) = match proof {
        None => (path, ty),
        Some(proof) => {
            let Some(cast) =
                crate::equal_types::cast_along(ctx, origin, path, &ty, (1, cell_at), proof)?
            else {
                return Err(made.error());
            };
            cast
        }
    };
    let entries = [
        ("at", Entry::Term(ctx.quote(at)?, *at_ty)),
        (moves.token, Entry::Term(given, given_ty)),
    ];
    let (as_array, name) = moves.as_array;
    let floor = ctx.request_floor();
    let called = crate::call::apply_named(ctx, as_array, &entries, origin, name)?;
    crate::tokens::settle_statement(ctx, floor)?;
    crate::tokens::used_by(ctx, path, loc, name);
    let place = address_text(ctx, at);
    let labels = vec![place.clone()];
    let name = ctx.made_name(&format!("{place}.array"));
    with_tuple(
        ctx,
        (called.term, called.result),
        name,
        origin,
        expected,
        Some(&labels),
        &mut |ctx, _| then(ctx),
    )
}

/// A call of a definition as it is written, when a value is one.
fn folded_call<'r>(
    ctx: &Ctx<'_, 'r>,
    value: &Value<'r>,
) -> Elab<'r, Option<(lus_term::ids::GlobalId, Vec<Value<'r>>)>> {
    let folded = lus_core::eval::force_at_with(ctx.cx(), *value, 0, lus_core::eval::Unfolding::No)?;
    let (id, spine) = match &folded {
        Value::Rigid(Head::Global(id, ..), spine) => (*id, spine),
        Value::Unfold(lus_core::value::UnfoldHead::Global(id, ..), spine, _) => (*id, spine),
        _ => return Ok(None),
    };
    Ok(match spine.as_slice() {
        [lus_core::value::Elim::App(args)] => Some((id, args.to_vec())),
        _ => None,
    })
}

/// The mend of two ranges of the array at `at`, cut at `k`, around what
/// `then` makes (`mend` of `memory.lus`, `mend_device` of `device.lus`).
/// What an access to the array holds then is spelled one way
/// (`lang.md` 2.10): the pieces as they were cut give the content they were
/// cut from, by `take_then_drop_rebuild_list`, `three_pieces_rebuild_list` and `pieces_around_cell_rebuild_list` of the
/// prelude, and with one cell changed they give `update` of it, by
/// `pieces_around_new_value_are_update`.
fn mend_two<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    taken: Taken,
    (at, k): (&Value<'r>, &Value<'r>),
    (left, right): (&Value<'r>, &Value<'r>),
    expected: &Value<'r>,
    then: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let Some(moves) = taken.by_range(ctx) else {
        return Err(made.error());
    };
    let origin = made.at;
    let loc = ctx.loc(origin);
    let (Some(first), Some(second)) = (
        found_at(ctx, taken, left, origin)?,
        found_at(ctx, taken, right, origin)?,
    ) else {
        return Err(made.error());
    };
    let (first_path, first_given, first_ty) = piece_at(ctx, made, left, &first)?;
    let (second_path, second_given, second_ty) = piece_at(ctx, made, right, &second)?;
    let front = block_of(ctx, made, &first_ty)?;
    let back = block_of(ctx, made, &second_ty)?;
    let at_ty = type_of(ctx, at)?;
    let nat_ty = nat_type(ctx)?;
    let entries = [
        ("at", Entry::Term(ctx.quote(at)?, at_ty)),
        ("k", Entry::Term(ctx.quote(k)?, nat_ty)),
        ("left", Entry::Term(first_given, first_ty)),
        ("right", Entry::Term(second_given, second_ty)),
    ];
    let (mend, name) = moves.mend;
    let floor = ctx.request_floor();
    let called = crate::call::apply_named(ctx, mend, &entries, origin, name)?;
    crate::tokens::settle_statement(ctx, floor)?;
    crate::tokens::used_by(ctx, first_path, loc, name);
    crate::tokens::used_by(ctx, second_path, loc, name);
    let place = address_text(ctx, at);
    let labels = vec![place.clone()];
    let name = ctx.made_name(&format!("{place}.mend"));
    with_tuple(
        ctx,
        (called.term, called.result),
        name,
        origin,
        expected,
        Some(&labels),
        &mut |ctx, levels| {
            let [mended] = levels.as_slice() else {
                return Err(ElabError::Core(CoreError::Malformed));
            };
            spelled(ctx, made, *mended, (&front, &back), expected, &mut *then)
        },
    )
}

/// The access a mend gave, with its content spelled as `lang.md` 2.10
/// says, around what `then` makes: a cast along the lemma of the prelude
/// that says so. Where no lemma speaks of the two pieces, the content is
/// the one the mend gave, the two contents one after the other. A `Device`
/// has no content, and stands as the mend gave it.
fn spelled<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    mended: Lvl,
    (front, back): (&Block<'r>, &Block<'r>),
    expected: &Value<'r>,
    then: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let origin = made.at;
    let loc = ctx.loc(origin);
    let (Some(first), Some(second)) = (&front.cells, &back.cells) else {
        return then(ctx);
    };
    let Some((lemma, to)) = spelling(ctx, origin, &front.elem, (first, second))? else {
        return then(ctx);
    };
    let ty = local_type(ctx, mended)?;
    let whole = block_of(ctx, made, &ty)?;
    let term = crate::memory::var(ctx, mended, origin)?;
    let Some(cast) = cast_cells(ctx, origin, term, &whole, &to, lemma)? else {
        return then(ctx);
    };
    crate::tokens::used_by(ctx, term, loc, MEND_RANGE);
    let made_ty = with_cells(ctx, &whole, &to)?;
    let place = address_text(ctx, &whole.at);
    let _ = expected;
    bound_token(ctx, &place, (cast, made_ty), origin, then)
}

/// The content `append(front, back)` of a mend spelled as `lang.md` 2.10
/// says, and the proof that the mend gave that. The front is `take(k,
/// cells)`, and the back the rest of the cells as they were cut, or a cell
/// and then the rest, or a range and then the rest. `None` where no lemma
/// speaks of the two.
fn spelling<'r>(
    ctx: &mut Ctx<'_, 'r>,
    origin: Origin,
    elem: &Value<'r>,
    (front, back): (&Value<'r>, &Value<'r>),
) -> Elab<'r, Option<(TermId, Value<'r>)>> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(take), Some(drop)) = (
        builtins.global(Known::PreludeTake),
        builtins.global(Known::PreludeDrop),
    ) else {
        return Ok(None);
    };
    let (held, _) = cells_types(ctx, elem)?;
    let Some((id, taken)) = folded_call(ctx, front)? else {
        return Ok(None);
    };
    // The front is `take(k, cells)`.
    let [_, k, cells] = taken.as_slice() else {
        return Ok(None);
    };
    if id != take {
        return Ok(None);
    }
    let dropped = |ctx: &mut Ctx<'_, 'r>, value: &Value<'r>, from: &Value<'r>| -> Elab<'r, bool> {
        let Some((id, args)) = folded_call(ctx, value)? else {
            return Ok(false);
        };
        let [_, count, items] = args.as_slice() else {
            return Ok(false);
        };
        Ok(id == drop
            && crate::call::converts_as_is(ctx, count, from)?
            && crate::call::converts_as_is(ctx, items, cells)?)
    };
    // The lemma, and what the content is spelled as. The back of a mend
    // around one cell is the cell and then the cells after it.
    if dropped(ctx, back, k)? {
        let lemma = stated(
            ctx,
            builtins.global(Known::PreludeTakeThenDropRebuildList),
            &[held, *k, *cells],
            origin,
        )?;
        return Ok(Some((lemma.0, *cells)));
    }
    if let Value::Ctor(id, args, ..) = ctx.force(back)?
        && Some(id) == builtins.ctor(Known::PreludeListPrepend)
        && let [_, value, tail] = args.as_ref()
    {
        return around_cell(ctx, origin, (elem, cells, k), value, tail, 0);
    }
    if let Some((id, args)) = folded_call(ctx, back)?
        && Some(id) == builtins.global(Known::PreludeAppend)
        && let [_, middle, tail] = args.as_slice()
        && let Some((id, ranged)) = folded_call(ctx, middle)?
        && id == take
        && let [_, count, _] = ranged.as_slice()
    {
        // Three pieces of a cut around a range, as they were cut:
        // `take(count, drop(k, cells))` and `drop(natural_sum(k, count), cells)`
        // after the front. With the range changed nothing is cast, and the
        // content is the one `lang.md` 2.10 writes.
        let (Some(add), Some(lemma)) = (
            builtins.global(Known::PreludeNaturalSum),
            builtins.global(Known::PreludeThreePiecesRebuildList),
        ) else {
            return Ok(None);
        };
        let from_k = applied(ctx, drop, vec![held, *k, *cells])?;
        let as_cut = applied(ctx, take, vec![held, *count, from_k])?;
        let end = applied(ctx, add, vec![*k, *count])?;
        if !crate::call::converts_as_is(ctx, middle, &as_cut)? || !dropped(ctx, tail, &end)? {
            return Ok(None);
        }
        let lemma = stated(ctx, Some(lemma), &[held, *k, *count, *cells], origin)?;
        return Ok(Some((lemma.0, *cells)));
    }
    Ok(None)
}

/// `equal_lists_give_equal_updates` of the prelude: from a proof of `Equal(from, to)`, one of
/// `Equal(update(from, index, value), update(to, index, value))`. A lemma and
/// no `congruence`: a function over the list would capture `value`, which may
/// hold facts of one thread (`lang.md` 2.5).
fn under_update<'r>(
    ctx: &mut Ctx<'_, 'r>,
    origin: Origin,
    elem: &Value<'r>,
    (from, to): (&Value<'r>, &Value<'r>),
    (index, value): (&Value<'r>, &Value<'r>),
    proof: TermId,
) -> Elab<'r, TermId> {
    let lemma = ctx
        .cx()
        .signature()
        .builtins()
        .global(Known::PreludeEqualListsGiveEqualUpdates)
        .ok_or(ElabError::Core(CoreError::BadId))?;
    let mut terms = Vec::with_capacity(6);
    for value in [elem, from, to, index, value] {
        terms.push(ctx.quote(value)?);
    }
    terms.push(proof);
    Ok(lemma_call(ctx, lemma, &terms, origin))
}

/// A call of a lemma of the prelude, with every argument.
fn lemma_call<'r>(
    ctx: &mut Ctx<'_, 'r>,
    lemma: GlobalId,
    args: &[TermId],
    origin: Origin,
) -> TermId {
    let head = lus_core::make::add_global(ctx.cx_mut(), lemma, origin);
    let range = ctx.cx_mut().store_mut().add_terms(args);
    ctx.add(Term::App(head, range), origin)
}

/// `equal_cells_give_equal_mends` of the prelude: from a proof of `Equal(from, to)` between two
/// contents, one of `Equal(append(front, .Prepend(from, tail)), append(front,
/// .Prepend(to, tail)))`, the pieces around a cell. A lemma and no `cong`: a
/// function over the cell would capture the list, whose contents may hold
/// facts of one thread (`lang.md` 2.5).
fn over_cell<'r>(
    ctx: &mut Ctx<'_, 'r>,
    origin: Origin,
    elem: &Value<'r>,
    (front, tail): (&Value<'r>, &Value<'r>),
    (from, to): (&Value<'r>, &Value<'r>),
    proof: TermId,
) -> Elab<'r, TermId> {
    let lemma = ctx
        .cx()
        .signature()
        .builtins()
        .global(Known::PreludeEqualCellsGiveEqualMends)
        .ok_or(ElabError::Core(CoreError::BadId))?;
    let mut terms = Vec::with_capacity(6);
    for value in [elem, front, from, to, tail] {
        terms.push(ctx.quote(value)?);
    }
    terms.push(proof);
    Ok(lemma_call(ctx, lemma, &terms, origin))
}

/// `transitivity` of the prelude between two proofs over lists of contents:
/// `Equal(a, b)` and `Equal(b, c)` give `Equal(a, c)`. `None` where the prelude has
/// no `transitivity`.
fn joined<'r>(
    ctx: &mut Ctx<'_, 'r>,
    origin: Origin,
    elem: &Value<'r>,
    (a, b, c): (&Value<'r>, &Value<'r>, &Value<'r>),
    ab: TermId,
    bc: TermId,
) -> Elab<'r, Option<TermId>> {
    let Some(trans) = ctx
        .cx()
        .signature()
        .builtins()
        .global(Known::PreludeTransitivity)
    else {
        return Ok(None);
    };
    let (_, cells_ty) = cells_types(ctx, elem)?;
    let terms = vec![
        ctx.quote(&cells_ty)?,
        ctx.quote(a)?,
        ctx.quote(b)?,
        ctx.quote(c)?,
        ab,
        bc,
    ];
    let head = ctx.add_mention(lus_core::make::Head::Global(trans), origin);
    let range = ctx.cx_mut().store_mut().add_terms(&terms);
    Ok(Some(ctx.add(Term::App(head, range), origin)))
}

/// How many cells after the one taken a mend spells as written, one inside
/// the other: a guard of the stack of the checker.
const MAX_LATER: u32 = lus_term::error::MAX_DEPTH;

/// The content of a mend around the cell at `k` of `cells`, with `value`
/// in the cell and `tail` after it, spelled as `lang.md` 2.10 says, and the
/// proof that the mend gave that: `append(take(k, cells), .Prepend(value,
/// tail))` is the list where the cells after the one taken are as they were
/// cut, `drop(.Successor(k), cells)`, by `pieces_around_cell_rebuild_list` or `pieces_around_new_value_are_update`. Each cell
/// after it that was written, `update(rest, m, later)` in the tail, comes
/// out of the mend, by `update_after_cell_moves_into_pieces`, at its index in the list:
/// `update(.., natural_sum(.Successor(k), m), later)`. `None` for any other tail.
fn around_cell<'r>(
    ctx: &mut Ctx<'_, 'r>,
    origin: Origin,
    (elem, cells, k): (&Value<'r>, &Value<'r>, &Value<'r>),
    value: &Value<'r>,
    tail: &Value<'r>,
    depth: u32,
) -> Elab<'r, Option<(TermId, Value<'r>)>> {
    if depth >= MAX_LATER {
        return Ok(None);
    }
    let builtins = *ctx.cx().signature().builtins();
    let (
        Some(drop),
        Some(succ),
        Some(append),
        Some(nil),
        Some(content_at),
        Some(update),
        Some(take),
        Some(add),
    ) = (
        builtins.global(Known::PreludeDrop),
        builtins.ctor(Known::PreludeNaturalSuccessor),
        builtins.global(Known::PreludeAppend),
        builtins.ctor(Known::PreludeListNil),
        builtins.global(Known::PreludeContentAt),
        builtins.global(Known::PreludeUpdate),
        builtins.global(Known::PreludeTake),
        builtins.global(Known::PreludeNaturalSum),
    )
    else {
        return Ok(None);
    };
    let (held, cells_ty) = cells_types(ctx, elem)?;
    let nat_ty = nat_type(ctx)?;
    let next = lus_core::make::ctor_value(ctx.cx(), succ, ctx.cx().region().run(vec![*k]));
    // `append([], rest)` is `rest`.
    let tail = match folded_call(ctx, tail)? {
        Some((id, args)) if id == append => match args.as_slice() {
            [_, left, right] if matches!(ctx.force(left)?, Value::Ctor(id, ..) if id == nil) => {
                *right
            }
            _ => *tail,
        },
        _ => *tail,
    };
    let called = folded_call(ctx, &tail)?;
    if let Some((id, args)) = &called
        && *id == drop
        && let [_, count, items] = args.as_slice()
        && crate::call::converts_as_is(ctx, count, &next)?
        && crate::call::converts_as_is(ctx, items, cells)?
    {
        let as_cut = applied(ctx, content_at, vec![*elem, *cells, *k])?;
        let unchanged = crate::call::converts_as_is(ctx, value, &as_cut)?;
        // A cell whose content an opening brought to `.Initialized` of a value,
        // and that holds it still, is mended as it was cut: the pieces are
        // the ones as cut along the equation of the opening.
        let back = match unchanged {
            true => None,
            false => crate::memory::opened_back(ctx, value, &as_cut, origin)?,
        };
        let unchanged = unchanged || back.is_some();
        let mut entries = vec![
            ("T", Entry::Term(ctx.quote(elem)?, type_of(ctx, elem)?)),
            ("c", Entry::Term(ctx.quote(cells)?, cells_ty)),
            ("i", Entry::Term(ctx.quote(k)?, nat_ty)),
        ];
        let (global, name, to) = match unchanged {
            true => (
                builtins.global(Known::PreludePiecesAroundCellRebuildList),
                "pieces_around_cell_rebuild_list",
                *cells,
            ),
            false => {
                entries.push(("value", Entry::Term(ctx.quote(value)?, held)));
                let written = applied(ctx, update, vec![*elem, *cells, *k, *value])?;
                (
                    builtins.global(Known::PreludePiecesAroundNewValueAreUpdate),
                    "pieces_around_new_value_are_update",
                    written,
                )
            }
        };
        let floor = ctx.request_floor();
        let lemma = crate::call::apply_named(
            ctx,
            global.ok_or(ElabError::Core(CoreError::BadId))?,
            &entries,
            origin,
            name,
        )?;
        crate::tokens::settle_statement(ctx, floor)?;
        let Some(back) = back else {
            return Ok(Some((lemma.term, to)));
        };
        let pieces = |ctx: &mut Ctx<'_, 'r>, cell: &Value<'r>| -> Elab<'r, Value<'r>> {
            let front = applied(ctx, take, vec![held, *k, *cells])?;
            let cons = builtins
                .ctor(Known::PreludeListPrepend)
                .ok_or(ElabError::Core(CoreError::BadId))?;
            let with = lus_core::make::ctor_value(
                ctx.cx(),
                cons,
                ctx.cx().region().run(vec![held, *cell, tail]),
            );
            applied(ctx, append, vec![held, front, with])
        };
        let found = pieces(ctx, value)?;
        let cut = pieces(ctx, &as_cut)?;
        let front = applied(ctx, take, vec![held, *k, *cells])?;
        let along = over_cell(ctx, origin, elem, (&front, &tail), (value, &as_cut), back)?;
        let proof = joined(ctx, origin, elem, (&found, &cut, &to), along, lemma.term)?;
        return Ok(proof.map(|proof| (proof, to)));
    }
    let Some((id, args)) = called else {
        return Ok(None);
    };
    let [_, rest, m, later] = args.as_slice() else {
        return Ok(None);
    };
    let Some(after) = builtins.global(Known::PreludeUpdateAfterCellMovesIntoPieces) else {
        return Ok(None);
    };
    if id != update {
        return Ok(None);
    }
    let Some((inner, to_inner)) =
        around_cell(ctx, origin, (elem, cells, k), value, rest, depth + 1)?
    else {
        return Ok(None);
    };
    // update_after_cell_moves_into_pieces: the change after the cell comes out of the mend.
    let entries = [
        ("T", Entry::Term(ctx.quote(elem)?, type_of(ctx, elem)?)),
        ("c", Entry::Term(ctx.quote(cells)?, cells_ty)),
        ("i", Entry::Term(ctx.quote(k)?, nat_ty)),
        ("value", Entry::Term(ctx.quote(value)?, held)),
        ("rest", Entry::Term(ctx.quote(rest)?, cells_ty)),
        ("m", Entry::Term(ctx.quote(m)?, nat_ty)),
        ("later", Entry::Term(ctx.quote(later)?, held)),
    ];
    let floor = ctx.request_floor();
    let outer = crate::call::apply_named(
        ctx,
        after,
        &entries,
        origin,
        "update_after_cell_moves_into_pieces",
    )?;
    crate::tokens::settle_statement(ctx, floor)?;
    let index = applied(ctx, add, vec![next, *m])?;
    let front = applied(ctx, take, vec![held, *k, *cells])?;
    let cons = builtins
        .ctor(Known::PreludeListPrepend)
        .ok_or(ElabError::Core(CoreError::BadId))?;
    let with_rest = lus_core::make::ctor_value(
        ctx.cx(),
        cons,
        ctx.cx().region().run(vec![held, *value, *rest]),
    );
    let with_later = lus_core::make::ctor_value(
        ctx.cx(),
        cons,
        ctx.cx().region().run(vec![held, *value, tail]),
    );
    let before = applied(ctx, append, vec![held, front, with_rest])?;
    let whole = applied(ctx, append, vec![held, front, with_later])?;
    let lifted = under_update(
        ctx,
        origin,
        elem,
        (&before, &to_inner),
        (&index, later),
        inner,
    )?;
    let middle = applied(ctx, update, vec![*elem, before, index, *later])?;
    let to = applied(ctx, update, vec![*elem, to_inner, index, *later])?;
    let proof = joined(
        ctx,
        origin,
        elem,
        (&whole, &middle, &to),
        outer.term,
        lifted,
    )?;
    Ok(proof.map(|proof| (proof, to)))
}

/// The proof that two cells of one array are one cell, where their indices
/// are the same number: `congruence` of the prelude over the index, along the
/// equation the arithmetic of `lang.md` 3.1 proves. `None` where the two
/// are not cells of one array, or the indices are not proved the same.
fn same_cell<'r>(
    ctx: &mut Ctx<'_, 'r>,
    from: &Value<'r>,
    to: &Value<'r>,
    ref_ty: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<TermId>> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(eq), Some(cong), Some(at_cell)) = (
        builtins.type_con(Known::PreludeEqual),
        builtins.global(Known::PreludeCongruence),
        builtins.global(Known::MemoryAtCell),
    ) else {
        return Ok(None);
    };
    let (Some((id, here)), Some((other, there))) = (call_of(ctx, from)?, call_of(ctx, to)?) else {
        return Ok(None);
    };
    let ([elem, cells, base, index], [_, _, asked_base, asked]) =
        (here.as_slice(), there.as_slice())
    else {
        return Ok(None);
    };
    if id != at_cell || other != at_cell || !crate::call::converts_as_is(ctx, base, asked_base)? {
        return Ok(None);
    }
    let nat_ty = nat_type(ctx)?;
    let goal = lus_core::make::type_con_value(
        ctx.cx(),
        eq,
        ctx.cx().region().run(vec![nat_ty, *index, *asked]),
    );
    let crate::holes::Asked::Proved(numbers) = ctx.ask_quietly(&goal, origin)? else {
        return Ok(None);
    };
    // function (j: Natural) { at_cell(T, n, base, j) }
    let nat_term = ctx.quote(&nat_ty)?;
    let before = ctx.locals_len();
    let name = ctx.no_name();
    let level = ctx.push_bound(None, name, nat_ty, Some(lus_term::ids::Mark::Erased));
    let body = applied(ctx, at_cell, vec![*elem, *cells, *base, Value::var(level)])
        .and_then(|value| ctx.quote(&value));
    ctx.truncate_locals(before);
    let body = body?;
    let telescope = ctx
        .cx_mut()
        .store_mut()
        .add_telescope(&[lus_term::term::Binder::new(
            name,
            nat_term,
            Written::None,
            false,
        )]);
    let family = ctx.add(Term::Lam(telescope, body), origin);
    let ref_ty = ctx.quote(ref_ty)?;
    let index = ctx.quote(index)?;
    let asked = ctx.quote(asked)?;
    Ok(Some(crate::bundled::cong_call(
        ctx,
        cong,
        [nat_term, ref_ty, family, index, asked, numbers],
        origin,
    )?))
}

// ---- a cell and its bytes --------------------------------------------------------

/// The type of the cell and the argument of an address written as a call
/// of this function of `bytes.lus`: `T` and `at` of `bytes_of(at)`, `T` and
/// `raw` of `value_at(raw)`.
fn address_under<'r>(
    ctx: &Ctx<'_, 'r>,
    global: Option<lus_term::ids::GlobalId>,
    at: &Value<'r>,
) -> Elab<'r, Option<(Value<'r>, Value<'r>)>> {
    Ok(match call_of(ctx, at)? {
        Some((id, args)) if Some(id) == global => match args.as_slice() {
            [cell, inner] => Some((*cell, *inner)),
            _ => None,
        },
        _ => None,
    })
}

/// LUS4018 for a request at a narrower cell, `retype(U, at)`, where
/// `bytes.lus` is not in the program: the read goes through the bytes of the
/// cell, and the moves and laws that take it there are of that module
/// (`lang.md` 2.10). `None` for any other address.
fn narrower_with_no_bytes<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<Kind<'r>>> {
    let Some(retype) = ctx.cx().signature().builtins().global(Known::MemoryRetype) else {
        return Ok(None);
    };
    let written = crate::address::written(ctx, at)?;
    if let Some(crate::address::Step::Cell { .. }) = crate::address::step(ctx, &written)? {
        return Ok(None);
    }
    let Some((id, args)) = call_of(ctx, &written)? else {
        return Ok(None);
    };
    let [cell, small, ..] = args.as_slice() else {
        return Ok(None);
    };
    if id != retype || crate::call::converts_as_is(ctx, cell, small)? {
        return Ok(None);
    }
    let place = address_text(ctx, at);
    Err(ElabError::of(
        Diagnostic::new(
            codes::NO_ACCESS_HERE,
            ctx.loc(origin),
            format!(
                "`{place}` is a narrower cell of a cell held: it is read through the bytes of that cell, by the moves of `bytes.lus`, which this program does not bring into scope: write `bytes = std.bytes;`"
            ),
        )
        .with_data("address", Data::str(place)),
    ))
}

/// A cell at `retype(U, at)`, where `at` is the address of a cell of
/// another type `T` that `U` is no larger than: the first `size(U)` bytes of
/// that cell, taken as a cell of `U` (`lang.md` 2.10). C reads a narrower
/// integer out of a wider one so, through a union or `memcpy`.
pub(crate) struct Narrow<'r> {
    /// `T`, the type of the cell.
    pub cell: Value<'r>,
    /// The address of the cell of `T`.
    pub inner: Value<'r>,
    /// The range of its first `size(U)` bytes.
    pub raw: Value<'r>,
    /// The arguments of `retype` as written: `T`, `U`, the address and `fits`.
    pub args: [Value<'r>; 4],
}

/// The [`Narrow`] an address is, read as it is written. `None` for any other
/// address, and for a `retype` to the same type, which is the address itself.
pub(crate) fn narrow_of<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<Narrow<'r>>> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(retype), Some(law), Some(value_at)) = (
        builtins.global(Known::MemoryRetype),
        builtins.global(Known::BytesPrefixIsRetype),
        builtins.global(Known::BytesValueAt),
    ) else {
        return Ok(None);
    };
    let written = crate::address::written(ctx, at)?;
    // A cell of an array is `retype` of a range of one cell to its element:
    // the cell, no narrower one.
    if let Some(crate::address::Step::Cell { .. }) = crate::address::step(ctx, &written)? {
        return Ok(None);
    }
    let Some((id, args)) = call_of(ctx, &written)? else {
        return Ok(None);
    };
    let [cell, small, inner, fits] = args.as_slice() else {
        return Ok(None);
    };
    if id != retype || crate::call::converts_as_is(ctx, cell, small)? {
        return Ok(None);
    }
    // The range is read off the law: `value_at(U, raw) == retype(U, at)`.
    let (_, said) = stated(ctx, Some(law), &[*cell, *small, *inner, *fits], origin)?;
    let Value::TypeCon(_, sides, ..) = ctx.force(&said)? else {
        return Ok(None);
    };
    let Some(left) = sides.get(1).copied() else {
        return Ok(None);
    };
    let Some((_, raw)) = address_under(ctx, Some(value_at), &left)? else {
        return Ok(None);
    };
    Ok(Some(Narrow {
        cell: *cell,
        inner: *inner,
        raw,
        args: [*cell, *small, *inner, *fits],
    }))
}

/// The bytes a cell at `value_at(raw)` stands over: `raw`.
pub fn bytes_under<'r>(ctx: &Ctx<'_, 'r>, at: &Value<'r>) -> Elab<'r, Option<Value<'r>>> {
    let value_at = ctx.cx().signature().builtins().global(Known::BytesValueAt);
    Ok(address_under(ctx, value_at, at)?.map(|(_, raw)| raw))
}

/// Whether an access in scope is to the bytes of the cell of `cell` at
/// `at`, whole or as pieces: an access in the array at `bytes_of(at)`, or,
/// where `at` is `value_at(raw)`, in the array that `raw` is or is a range
/// of (`lang.md` 4.6). A write over such bytes reads none of them.
pub fn bytes_held<'r>(ctx: &mut Ctx<'_, 'r>, cell: &Value<'r>, at: &Value<'r>) -> Elab<'r, bool> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(access), Some(bytes_of)) = (
        builtins.global(Known::MemoryAccess),
        builtins.global(Known::BytesBytesOf),
    ) else {
        return Ok(false);
    };
    let bytes = applied(ctx, bytes_of, vec![*cell, *at])?;
    let mut roots = vec![inside(ctx, &bytes)?.root];
    if let Some(raw) = bytes_under(ctx, at)? {
        roots.push(inside(ctx, &raw)?.root);
    }
    for token in crate::tokens::unspent_of(ctx, access)? {
        let Some(args) = arguments_of(ctx, &token.ty, access, 4)? else {
            continue;
        };
        let Some(address) = args.get(1) else {
            continue;
        };
        let root = inside(ctx, address)?.root;
        for one in &roots {
            if crate::call::converts_as_is(ctx, &root, one)? {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// The move that answers a request between a cell and its bytes
/// (`lang.md` 4.6). A request at `bytes_of(at)`, or at a range or a cell of
/// it, takes the access to the cell at `at` as the access to its bytes. A
/// request at a cell whose bytes are held, at `value_at(raw)` or at the
/// cell the bytes are `bytes_of`, takes them as the access to the cell:
/// their pieces are mended first, and bytes that are `.Uninitialized` are spread.
/// Where `empties` is set the request reads no byte, since it asks the cell
/// empty or ends it: bytes that are full are forgotten first, as any
/// content of class `free` is (`lang.md` 2.10), and owe no `Valid`.
/// `Ok(None)` where no such move answers.
pub fn bytes_move<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: &Value<'r>,
    held: &[Unused<'r>],
    empties: bool,
    origin: Origin,
) -> Elab<'r, Option<Kind<'r>>> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(access), Some(bytes_of)) = (
        builtins.global(Known::MemoryAccess),
        builtins.global(Known::BytesBytesOf),
    ) else {
        return narrower_with_no_bytes(ctx, at, origin);
    };
    let asked = inside(ctx, at)?;
    let mut tokens = Vec::new();
    for token in held {
        let Some(args) = arguments_of(ctx, &token.ty, access, 4)? else {
            continue;
        };
        let [_, address, content, part] = args.as_slice() else {
            continue;
        };
        let place = inside(ctx, address)?;
        let whole = crate::memory::is_whole(ctx, part)?;
        tokens.push((token, ctx.force(address)?, *content, place, whole));
    }
    if let Some(kind) = cell_over_bytes(ctx, at, &asked, &None, held)? {
        return Ok(Some(kind));
    }
    // A narrower cell of a cell held: the cell is taken as its bytes, the
    // first of them are cut off, and they are taken as the cell asked
    // (`lang.md` 2.10).
    if let Some(narrow) = narrow_of(ctx, at, origin)? {
        let bytes = crate::memory::applied(ctx, bytes_of, vec![narrow.cell, narrow.inner])?;
        for (token, address, ..) in &tokens {
            if crate::call::converts_as_is(ctx, address, &narrow.raw)? {
                return Ok(Some(Kind::AsValue {
                    token: Token::of(token),
                    cell: narrow.args[1],
                    to: Some(*at),
                    raw: None,
                }));
            }
        }
        for (token, address, ..) in &tokens {
            if crate::call::converts_as_is(ctx, address, &narrow.inner)? {
                return Ok(Some(Kind::AsBytes {
                    token: Token::of(token),
                }));
            }
        }
        for (_, address, ..) in &tokens {
            if crate::call::converts_as_is(ctx, address, &bytes)? {
                return array_move(ctx, Taken::Access, &narrow.raw, held, origin);
            }
        }
    }
    if let Some((_, of)) = address_under(ctx, Some(bytes_of), &asked.root)? {
        // The bytes, or pieces of them, are held already: what is asked of
        // them is cut or mended as of any array.
        for (_, _, _, place, _) in &tokens {
            if crate::call::converts_as_is(ctx, &place.root, &asked.root)? {
                return Ok(None);
            }
        }
        for (token, address, _, _, _) in &tokens {
            if crate::call::converts_as_is(ctx, address, &of)? {
                return Ok(Some(Kind::AsBytes {
                    token: Token::of(token),
                }));
            }
        }
        return Ok(None);
    }
    let over = address_under(ctx, builtins.global(Known::BytesValueAt), at)?;
    // A cell over bytes is held, and the request is at those bytes or at
    // another cell over them: the cell is taken as its bytes first, mended
    // from its fields where it was cut.
    if let Some(kind) = cell_over_bytes(ctx, at, &asked, &over, held)? {
        return Ok(Some(kind));
    }
    for (token, address, content, place, whole) in &tokens {
        // The bytes that are asked may be a range of an array: the access
        // to that very range is the bytes of the cell, and is no piece to
        // mend. It is at the range by conversion, or by a proof it is cast
        // along.
        let exact = match &over {
            Some((_, raw)) if place.steps > 0 => {
                let raw_ty = type_of(ctx, raw)?;
                crate::memory::at_this_address(ctx, raw, address, &raw_ty, origin)?
            }
            _ => None,
        };
        let (cell, to) = match (&over, address_under(ctx, Some(bytes_of), &place.root)?) {
            (Some((cell, _)), _) if exact.is_some() => (*cell, None),
            (Some((cell, raw)), _) if crate::call::converts_as_is(ctx, &place.root, raw)? => {
                (*cell, None)
            }
            (_, Some((cell, of))) if crate::call::converts_as_is(ctx, &of, at)? => {
                (cell, Some(*at))
            }
            _ => continue,
        };
        let raw = match (&over, exact) {
            (Some((_, raw)), Some(true)) => Some(*raw),
            _ => None,
        };
        let exact = exact.is_some();
        if place.steps > 0 && !exact {
            return Ok(Some(Kind::MendArray {
                taken: Taken::Access,
                at: place.root,
            }));
        }
        let uninit = crate::memory::is_uninit(ctx, content)?;
        let forgets = empties && !no_byte_defined(ctx, &token.ty)?;
        // `as_uninitialized` takes the whole access, and so does forgetting what
        // the bytes hold: parts of them held apart are joined first
        // (`lang.md` 4.6).
        if (uninit || forgets) && !whole {
            for (other, other_address, ..) in &tokens {
                if std::ptr::eq(*other, *token) {
                    continue;
                }
                if crate::call::converts_as_is(ctx, other_address, address)? {
                    return Ok(Some(Kind::Join {
                        left: Token::of(token),
                        right: Token::of(other),
                    }));
                }
            }
        }
        if uninit {
            return Ok(Some(Kind::Spread {
                token: Token::of(token),
            }));
        }
        if forgets {
            return Ok(Some(Kind::ForgetCells {
                token: Token::of(token),
            }));
        }
        return Ok(Some(Kind::AsValue {
            token: Token::of(token),
            cell,
            to,
            raw,
        }));
    }
    Ok(None)
}

/// The move that takes a cell at `value_at(raw)` back to its bytes, where
/// the request is at `raw`, at a range or a cell of it, at another cell
/// over `raw`, or at the cell that `raw` is the bytes of (`lang.md` 4.6).
/// The access to the cell is taken as its bytes, and where the cell was cut
/// by field its shell mends it first. `over` is the type and the bytes of a
/// request at `value_at(raw)`.
fn cell_over_bytes<'r>(
    ctx: &mut Ctx<'_, 'r>,
    at: &Value<'r>,
    asked: &Inside<'r>,
    over: &Option<(Value<'r>, Value<'r>)>,
    held: &[Unused<'r>],
) -> Elab<'r, Option<Kind<'r>>> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(access), Some(bytes_of)) = (
        builtins.global(Known::MemoryAccess),
        builtins.global(Known::BytesBytesOf),
    ) else {
        return Ok(None);
    };
    for token in held {
        // An access has four arguments, and a shell five.
        for (former, arity) in [
            (Some(access), 4),
            (
                builtins.global(Known::MemoryShell),
                crate::memory::SHELL_ARITY,
            ),
        ] {
            let Some(former) = former else {
                continue;
            };
            let Some(args) = arguments_of(ctx, &token.ty, former, arity)? else {
                continue;
            };
            let Some(address) = args.get(1) else {
                continue;
            };
            // A narrower cell stands over the first bytes of its cell
            // (`lang.md` 2.10).
            let raw = match address_under(ctx, builtins.global(Known::BytesValueAt), address)? {
                Some((_, raw)) => raw,
                None => match narrow_of(ctx, address, Origin::CHECKER)? {
                    Some(narrow) => narrow.raw,
                    None => continue,
                },
            };
            // The request is answered by this very cell, by a cut or as
            // it is: nothing goes through the bytes.
            if crate::call::converts_as_is(ctx, address, at)? {
                continue;
            }
            // The bytes of the cell may be a range of an array: what is
            // asked is told by the array they are in.
            let root = inside(ctx, &raw)?.root;
            let same_bytes = crate::call::converts_as_is(ctx, &root, &asked.root)?
                || match over {
                    Some((_, other)) => {
                        let other = inside(ctx, other)?.root;
                        crate::call::converts_as_is(ctx, &root, &other)?
                    }
                    None => false,
                }
                || match address_under(ctx, Some(bytes_of), &root)? {
                    Some((_, of)) => crate::call::converts_as_is(ctx, &of, at)?,
                    None => false,
                };
            if !same_bytes {
                continue;
            }
            return Ok(Some(match former == access {
                true => Kind::AsBytes {
                    token: Token::of(token),
                },
                false => Kind::Mend(Mended::Access {
                    shell: Token::of(token),
                    asked: None,
                    params: Vec::new(),
                    spelled: false,
                }),
            }));
        }
    }
    Ok(None)
}

/// Whether the access to an array, of this type, holds `[.Uninitialized; n]`: no
/// cell of it is full.
fn no_byte_defined<'r>(ctx: &mut Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, bool> {
    let Some(access) = ctx.cx().signature().builtins().global(Known::MemoryAccess) else {
        return Ok(false);
    };
    let Some(args) = arguments_of(ctx, ty, access, 4)? else {
        return Ok(false);
    };
    let [cells_ty, _, content, _] = args.as_slice() else {
        return Ok(false);
    };
    let Some((elem, count)) = array_of(ctx, cells_ty)? else {
        return Ok(false);
    };
    let empty = crate::memory::empty_cells(ctx, &elem, &count)?;
    match crate::memory::held_value(ctx, content)? {
        Some(cells) => crate::call::converts_as_is(ctx, &cells, &empty),
        None => Ok(false),
    }
}

/// LUS4019: an empty cell and its bytes are one access to the other at part
/// 1 only (`lang.md` 2.10).
fn empty_below_whole<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    place: &str,
    part: &Value<'r>,
) -> ElabError<'r> {
    let names = ctx.names();
    let shown = ctx.show(part, &names);
    let binder = &made.binder;
    ElabError::of(
        Diagnostic::new(
            codes::ACCESS_NOT_WHOLE,
            ctx.loc(made.at),
            format!(
                "`{binder}` asks `{place}`, which is not known to hold a value, as its bytes \
                 or as the cell over them, and its access is below part 1: {shown} is here"
            ),
        )
        .with_data("binder", Data::str(binder))
        .with_data("part", Data::str(shown)),
    )
}

/// LUS4019: what a cell holds is forgotten through its whole access only:
/// below part 1 another holder reads it (`lang.md` 2.10 and 4.6).
pub(crate) fn forgets_below_whole<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    place: &str,
    part: &Value<'r>,
) -> ElabError<'r> {
    let names = ctx.names();
    let shown = ctx.show(part, &names);
    let binder = &made.binder;
    ElabError::of(
        Diagnostic::new(
            codes::ACCESS_NOT_WHOLE,
            ctx.loc(made.at),
            format!(
                "`{binder}` asks `{place}` empty, and its access is below part 1: what it \
                 holds is forgotten through the whole access, since another part reads it: \
                 {shown} is here"
            ),
        )
        .with_data("binder", Data::str(binder))
        .with_data("part", Data::str(shown)),
    )
}

/// LUS4019: a cell that is not known to be full all the way down is its
/// bytes at part 1 only: an array inside it may have an empty cell
/// (`lang.md` 4.6).
fn array_cells_below_whole<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    place: &str,
    part: &Value<'r>,
) -> ElabError<'r> {
    let names = ctx.names();
    let shown = ctx.show(part, &names);
    let binder = &made.binder;
    ElabError::of(
        Diagnostic::new(
            codes::ACCESS_NOT_WHOLE,
            ctx.loc(made.at),
            format!(
                "`{binder}` asks `{place}` as its bytes, and its access is below part 1: \
                 the value it holds is not known to be full all the way down, and an \
                 array inside it may have an empty cell: {shown} is here"
            ),
        )
        .with_data("binder", Data::str(binder))
        .with_data("part", Data::str(shown)),
    )
}

/// The access to a cell as the access to its bytes, around what `body`
/// makes: `as_bytes` of `bytes.lus` at part 1, and `as_full_bytes` below it,
/// where the cell holds a value with no empty cell in it (`Filled`). A cell
/// that may be empty, as a whole or in an array inside it, is its bytes at
/// part 1 only. `placed` of `memory.lus` says
/// first that the address of the cell is aligned for its type, and
/// `bytes_keep_alignment` states the same of the address of its bytes, so the
/// way back finds its `Aligned` (`lang.md` 4.6).
/// `Empty(access, some, params)` in front of `body`: the cell taken at the
/// other of its two types (`lang.md` 2.10). The new access is bound
/// under the name of the one it takes.
fn empty<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    token: &Token,
    (some, params): (&Value<'r>, &[Value<'r>]),
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let origin = made.at;
    let loc = ctx.loc(origin);
    let (path, _, _) = crate::tokens::at_path(ctx, token.root, &token.steps, origin)?;
    let mut parts = Vec::with_capacity(params.len().saturating_add(1));
    parts.push(ctx.quote(some)?);
    for param in params {
        parts.push(ctx.quote(param)?);
    }
    let range = ctx.cx_mut().store_mut().add_terms(&parts);
    let form = Form::Empty(path, range);
    let Ok(made_ty) = form_judged(ctx, form)? else {
        return Err(made.error());
    };
    crate::tokens::used_by(ctx, path, loc, EMPTY);
    let form = ctx.cx_mut().store_mut().add_form(form);
    let value = ctx.add(Term::Form(form), origin);
    let here = ctx.locals_len();
    let place = crate::tokens::path_text(ctx, token.root, &token.steps);
    let name = ctx.made_name(&place);
    let ty = ctx.quote(&made_ty)?;
    let back = crate::memory::at_some_type(ctx, &made_ty)?;
    ctx.push_bound(None, name, made_ty, None);
    let rest = body(ctx);
    ctx.truncate_locals(here);
    let rest = rest?;
    let ty = match back {
        true => bare_address(ctx, ty, origin)?,
        false => ty,
    };
    Ok(binding(ctx, name, ty, Written::None, value, rest, origin))
}

/// The type of an access taken back at the some-type, with its address
/// bare (`lang.md` 2.10). The address of the access `Empty` took may be
/// an unknown when the move is read, which unification solves later to
/// the address at the full type, `At`. The core leaves out the values of
/// an `At` it sees, and this leaves them out of the solution.
///
/// # Cost
///
/// One zonk of the type, and a look at its address.
fn bare_address<'r>(ctx: &mut Ctx<'_, 'r>, ty: TermId, origin: Origin) -> Elab<'r, TermId> {
    let depth = ctx.depth();
    let ty = lus_core::zonk::zonk(ctx.cx_mut(), depth, ty)?;
    let store = ctx.cx().store();
    let Some(Term::App(fun, args)) = store.term(ty) else {
        return Ok(ty);
    };
    let mut parts = store.terms(args).to_vec();
    let Some(Term::Form(form)) = parts.get(1).and_then(|at| store.term(*at)) else {
        return Ok(ty);
    };
    let Some(Form::At(place, _)) = store.form(form) else {
        return Ok(ty);
    };
    parts[1] = place;
    let args = ctx.cx_mut().store_mut().add_terms(&parts);
    Ok(ctx.add(Term::App(fun, args), origin))
}

fn as_bytes<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    token: &Token,
    expected: &Value<'r>,
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(access), Some(placed), Some(whole_bytes), Some(full_bytes), Some(aligned_bytes)) = (
        builtins.global(Known::MemoryAccess),
        builtins.global(Known::MemoryPlaced),
        builtins.global(Known::BytesAsBytes),
        builtins.global(Known::BytesAsFullBytes),
        builtins.global(Known::BytesBytesKeepAlignment),
    ) else {
        return Err(made.error());
    };
    let origin = made.at;
    let loc = ctx.loc(origin);
    let (path, _, ty) = crate::tokens::at_path(ctx, token.root, &token.steps, origin)?;
    let Some(args) = arguments_of(ctx, &ty, access, 4)? else {
        return Err(made.error());
    };
    let [cell, at, content, part] = args.as_slice() else {
        return Err(made.error());
    };
    let place = address_text(ctx, at);
    // Below part 1 the cell is full all the way down: an empty cell of an
    // array type inside it is its bytes at part 1 only (`lang.md` 4.6).
    let mut filled = None;
    let as_bytes = if crate::memory::is_whole(ctx, part)? {
        whole_bytes
    } else if let Some(item) = held_value(ctx, content)? {
        let Some(former) = builtins.global(Known::PreludeFilled) else {
            return Err(made.error());
        };
        let goal = crate::memory::applied(ctx, former, vec![*cell, item])?;
        match ctx.ask_quietly(&goal, origin)? {
            // It is asked again where the call stands, under the binders
            // the facts below bring.
            crate::holes::Asked::Proved(_) => filled = Some(goal),
            crate::holes::Asked::Waits(_) | crate::holes::Asked::Refuted(_) => {
                return Err(array_cells_below_whole(ctx, made, &place, part));
            }
        }
        full_bytes
    } else {
        return Err(empty_below_whole(ctx, made, &place, part));
    };
    // What follows the fact: `held` is the access `placed` gave back here,
    // and none where the fact was stated already and the token stands as
    // it did.
    let mut rest = |ctx: &mut Ctx<'_, 'r>, held: Option<Lvl>, aligned: Lvl| -> Elab<'r, TermId> {
        {
            let aligned_term = crate::memory::var(ctx, aligned, origin)?;
            let aligned_ty = local_type(ctx, aligned)?;
            let cell_ty = type_of(ctx, cell)?;
            let at_ty = crate::memory::ref_of(ctx, *cell)?;
            let entries = [
                ("T", Entry::Term(ctx.quote(cell)?, cell_ty)),
                ("at", Entry::Term(ctx.quote(at)?, at_ty)),
                ("aligned", Entry::Term(aligned_term, aligned_ty)),
            ];
            let floor = ctx.request_floor();
            let fact = crate::call::apply_named(
                ctx,
                aligned_bytes,
                &entries,
                origin,
                "bytes_keep_alignment",
            )?;
            crate::tokens::settle_statement(ctx, floor)?;
            with_fact(ctx, (fact.term, fact.result), origin, &mut |ctx| {
                let (held_term, held_ty) = match held {
                    Some(held) => (
                        crate::memory::var(ctx, held, origin)?,
                        local_type(ctx, held)?,
                    ),
                    None => {
                        let (path, _, ty) =
                            crate::tokens::at_path(ctx, token.root, &token.steps, origin)?;
                        (path, ty)
                    }
                };
                let floor = ctx.request_floor();
                let mut entries = vec![("access", Entry::Term(held_term, held_ty))];
                if let Some(goal) = &filled {
                    let crate::holes::Asked::Proved(proof) = ctx.ask(goal, origin)? else {
                        return Err(made.error());
                    };
                    entries.push(("filled", Entry::Term(proof, *goal)));
                }
                let called = crate::call::apply_named(ctx, as_bytes, &entries, origin, "as_bytes")?;
                crate::tokens::settle_statement(ctx, floor)?;
                crate::tokens::used_by_kept(ctx, held_term, loc, "as_bytes");
                let text = format!("bytes_of({place})");
                let labels = vec![text.clone()];
                let name = ctx.made_name(&format!("{text}.bytes"));
                with_tuple(
                    ctx,
                    (called.term, called.result),
                    name,
                    origin,
                    expected,
                    Some(&labels),
                    &mut |ctx, levels| {
                        // The bytes of the cell over some bytes are those
                        // bytes: bytes_of(value_at(raw)) is raw, and the
                        // bytes of a narrower cell the first bytes of its cell.
                        let [given] = levels.as_slice() else {
                            return body(ctx);
                        };
                        let (law, raw) = match (
                            address_under(ctx, builtins.global(Known::BytesValueAt), at)?,
                            narrow_of(ctx, at, origin)?,
                        ) {
                            (Some((over, raw)), _) => (
                                stated(
                                    ctx,
                                    builtins.global(Known::BytesBytesOfValueAtIsItself),
                                    &[over, raw],
                                    origin,
                                )?,
                                raw,
                            ),
                            (None, Some(narrow)) => (
                                stated(
                                    ctx,
                                    builtins.global(Known::BytesBytesOfRetypeIsPrefix),
                                    &narrow.args,
                                    origin,
                                )?,
                                narrow.raw,
                            ),
                            (None, None) => return body(ctx),
                        };
                        let given_term = crate::memory::var(ctx, *given, origin)?;
                        let given_ty = local_type(ctx, *given)?;
                        let Some(cast) = cast_token(
                            ctx,
                            origin,
                            given_term,
                            &given_ty,
                            (1, &raw),
                            Along::Argument(law.0),
                        )?
                        else {
                            return Err(made.error());
                        };
                        // A narrower cell that holds the value its bytes were read
                        // as gives those bytes back (`lang.md` 2.10).
                        let cast = match narrow_of(ctx, at, origin)? {
                            Some(_) => match (
                                bytes_read_back(ctx, content, origin)?,
                                block_in(ctx, &cast.1)?,
                            ) {
                                (Some((bytes, proof)), Some(whole)) => {
                                    let Some(term) =
                                        cast_cells(ctx, origin, cast.0, &whole, &bytes, proof)?
                                    else {
                                        return Err(made.error());
                                    };
                                    (term, with_cells(ctx, &whole, &bytes)?)
                                }
                                _ => cast,
                            },
                            None => cast,
                        };
                        crate::tokens::used_by_kept(ctx, given_term, loc, "as_bytes");
                        let text = address_text(ctx, &raw);
                        bound_token(ctx, &text, cast, origin, &mut *body)
                    },
                )
            })
        }
    };
    // The fact the checker stated of the token where it came into scope is
    // read (`lang.md` 4.6): `placed` is called once for one address.
    if let Some(aligned) = crate::facts::aligned_in_scope(ctx, cell, at)? {
        return rest(ctx, None, aligned);
    }
    let floor = ctx.request_floor();
    let called = crate::call::apply_named(
        ctx,
        placed,
        &[("access", Entry::Term(path, ty))],
        origin,
        "placed",
    )?;
    crate::tokens::settle_statement(ctx, floor)?;
    crate::tokens::used_by_kept(ctx, path, loc, "as_bytes");
    let labels = vec![place.clone()];
    let name = ctx.made_name(&format!("{place}.placed"));
    crate::facts::quiet(ctx);
    with_tuple(
        ctx,
        (called.term, called.result),
        name,
        origin,
        expected,
        Some(&labels),
        &mut |ctx, levels| {
            let [held, aligned, ..] = levels.as_slice() else {
                return Err(ElabError::Core(CoreError::Malformed));
            };
            crate::facts::placed_here(ctx, *held, cell, at);
            rest(ctx, Some(*held), *aligned)
        },
    )
}

/// Where `content` is `.Initialized(from_bytes(valid))`, the bytes `valid`
/// is of and the proof that the bytes of that value are they: the law
/// `bytes_of_valid_value`, which owes that no byte of the layout is free.
fn bytes_read_back<'r>(
    ctx: &mut Ctx<'_, 'r>,
    content: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<(Value<'r>, TermId)>> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(from_bytes), Some(law)) = (
        builtins.global(Known::BytesFromBytes),
        builtins.global(Known::BytesBytesOfValidValue),
    ) else {
        return Ok(None);
    };
    let Some(item) = held_value(ctx, content)? else {
        return Ok(None);
    };
    // `from_bytes(valid)` as written, or `valid.value`, what it unfolds to.
    let (bytes, valid) = match call_of(ctx, &item)? {
        Some((id, args)) if id == from_bytes => match args.as_slice() {
            [_, bytes, valid] => (*bytes, *valid),
            _ => return Ok(None),
        },
        _ => match ctx.force(&item)? {
            Value::Rigid(head, spine)
                if matches!(spine.as_slice(), [lus_core::value::Elim::Proj(0, _)]) =>
            {
                let record = Value::Rigid(head, lus_core::value::Spine::new());
                let Some(valid_ty) = ctx.cx().signature().builtins().type_con(Known::BytesValid)
                else {
                    return Ok(None);
                };
                let record_ty = type_of(ctx, &record)?;
                match ctx.force(&record_ty)? {
                    Value::TypeCon(id, args, ..) if id == valid_ty => match args.as_ref() {
                        [_, bytes] => (*bytes, record),
                        _ => return Ok(None),
                    },
                    _ => return Ok(None),
                }
            }
            _ => return Ok(None),
        },
    };
    let (bytes, valid) = (&bytes, &valid);
    let valid_ty = type_of(ctx, valid)?;
    let term = ctx.quote(valid)?;
    let floor = ctx.request_floor();
    let called = match crate::call::apply_named(
        ctx,
        law,
        &[("valid", Entry::Term(term, valid_ty))],
        origin,
        "bytes_of_valid_value",
    ) {
        Ok(called) => called,
        // A layout with a free byte: the bytes are not given back.
        Err(_) => return Ok(None),
    };
    crate::tokens::settle_statement(ctx, floor)?;
    Ok(Some((*bytes, called.term)))
}

/// The access to bytes as the access to a cell of `cell` over them, around
/// what `body` makes: `as_uninitialized` of `bytes.lus` where the bytes are all
/// `.Uninitialized`, and `as_value` where they are not, which owes that they are
/// `Valid` at the type, and `Kept`: below part 1 another holder keeps the
/// bytes, so they are the bytes of the value they make. The call leaves
/// `Kept` to its hole, which reads the part of the access (`lang.md` 3.5).
/// Each owes that the address is aligned for it (`lang.md` 4.6). Where the bytes are those of the cell at `to`, the
/// access is brought to that address by the law `value_at_of_bytes_is_itself`.
fn as_value<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    token: &Token,
    (cell, to, asked_raw): (&Value<'r>, Option<&Value<'r>>, Option<&Value<'r>>),
    expected: &Value<'r>,
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    // The first bytes of a cell taken as a narrower cell are at the address
    // of the cell: the fact is stated first, and the arithmetic reads from
    // it that they are aligned for the narrower type (`lang.md` 2.10).
    if let Some(to) = to
        && let Some(narrow) = narrow_of(ctx, to, made.at)?
    {
        // The proof that the bytes are a value of the narrower type is
        // bound by a name: the cell holds `from_bytes` of it, and the way back
        // reads from it that the bytes of that value are those bytes.
        let (_, _, ty) = crate::tokens::at_path(ctx, token.root, &token.steps, made.at)?;
        let access = ctx.cx().signature().builtins().global(Known::MemoryAccess);
        let content = match access {
            Some(access) => {
                arguments_of(ctx, &ty, access, 4)?.and_then(|args| args.get(2).copied())
            }
            None => None,
        };
        let valid = match content {
            Some(content) => owed_valid(ctx, cell, &content, made.at)?,
            None => None,
        };
        let args = narrow.args;
        let mut with_address = |ctx: &mut Ctx<'_, 'r>| -> Elab<'r, TermId> {
            let law = ctx
                .cx()
                .signature()
                .builtins()
                .global(Known::BytesAddressOfPrefixIsAddress);
            let fact = stated(ctx, law, &args, made.at)?;
            with_fact(ctx, fact, made.at, &mut |ctx| {
                as_value_at(
                    ctx,
                    made,
                    token,
                    (cell, Some(to), asked_raw),
                    expected,
                    &mut *body,
                )
            })
        };
        return match valid {
            Some(Entry::Term(term, ty)) => with_fact(ctx, (term, ty), made.at, &mut with_address),
            _ => with_address(ctx),
        };
    }
    as_value_at(ctx, made, token, (cell, to, asked_raw), expected, body)
}

/// [`as_value`], with the facts it needs in scope.
fn as_value_at<'r>(
    ctx: &mut Ctx<'_, 'r>,
    made: &Move<'r>,
    token: &Token,
    (cell, to, asked_raw): (&Value<'r>, Option<&Value<'r>>, Option<&Value<'r>>),
    expected: &Value<'r>,
    body: Rest<'_, 'r>,
) -> Elab<'r, TermId> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(access), Some(as_value), Some(as_uninit)) = (
        builtins.global(Known::MemoryAccess),
        builtins.global(Known::BytesAsValue),
        builtins.global(Known::BytesAsUninitialized),
    ) else {
        return Err(made.error());
    };
    let origin = made.at;
    let loc = ctx.loc(origin);
    let (path, _, mut ty) = crate::tokens::at_path(ctx, token.root, &token.steps, origin)?;
    let mut given = path;
    // The bytes are at the address that is asked by a proof: the access is
    // brought to it first.
    if let Some(asked) = asked_raw {
        let Some(held) = arguments_of(ctx, &ty, access, 4)?.and_then(|args| args.get(1).cloned())
        else {
            return Err(made.error());
        };
        let raw_ty = type_of(ctx, asked)?;
        let crate::memory::Same::Proved(proof) =
            crate::memory::same_address(ctx, asked, &held, &raw_ty, origin)?
        else {
            return Err(made.error());
        };
        let Some((cast, cast_ty)) =
            crate::equal_types::cast_along(ctx, origin, given, &ty, (1, asked), proof)?
        else {
            return Err(made.error());
        };
        given = cast;
        ty = cast_ty;
    }
    let Some(args) = arguments_of(ctx, &ty, access, 4)? else {
        return Err(made.error());
    };
    let [bytes_ty, raw, content, part] = args.as_slice() else {
        return Err(made.error());
    };
    let Some((byte, count)) = array_of(ctx, bytes_ty)? else {
        return Err(made.error());
    };
    let _ = (byte, count, content);
    let nothing = no_byte_defined(ctx, &ty)?;
    if nothing && !crate::memory::is_whole(ctx, part)? {
        let place = address_text(ctx, raw);
        return Err(empty_below_whole(ctx, made, &place, part));
    }
    let (global, name) = match nothing {
        true => (as_uninit, "as_uninitialized"),
        false => (as_value, "as_value"),
    };
    let cell_ty = type_of(ctx, cell)?;
    let mut entries = vec![
        ("T", Entry::Term(ctx.quote(cell)?, cell_ty)),
        ("access", Entry::Term(given, ty)),
    ];
    // The proof that the bytes are a value, where it was made here.
    let mut proved = None;
    if !nothing && let Some(valid) = owed_valid(ctx, cell, content, origin)? {
        // As a value: the term stands at this depth, and the law below is
        // written under the binding of the access.
        if let Entry::Term(term, _) = &valid {
            proved = Some(ctx.eval(*term)?);
        }
        entries.push(("valid", valid));
    }
    let content = *content;
    let floor = ctx.request_floor();
    let called = match crate::call::apply_named(ctx, global, &entries, origin, name) {
        Ok(called) => called,
        // The bytes are not as many as the type has: the request has its
        // error.
        Err(ElabError::Mismatch(_)) => return Err(made.error()),
        Err(other) => return Err(other),
    };
    crate::tokens::settle_statement(ctx, floor)?;
    crate::tokens::used_by_kept(ctx, path, loc, name);
    let place = match to {
        Some(to) => address_text(ctx, to),
        None => {
            let raw = address_text(ctx, raw);
            format!("value_at({raw})")
        }
    };
    let labels = vec![place.clone()];
    let bound = ctx.made_name(&format!("{place}.{name}"));
    with_tuple(
        ctx,
        (called.term, called.result),
        bound,
        origin,
        expected,
        Some(&labels),
        &mut |ctx, levels| {
            let [given] = levels.as_slice() else {
                return body(ctx);
            };
            let given_term = crate::memory::var(ctx, *given, origin)?;
            let given_ty = local_type(ctx, *given)?;
            let mut token = (given_term, given_ty);
            let mut changed = false;
            // The bytes of a value of the type are that value.
            if let Some(valid) = &proved
                && let Some(same) = value_of_its_bytes(ctx, cell, &content, valid, origin)?
            {
                let Some(cast) = cast_token(
                    ctx,
                    origin,
                    token.0,
                    &token.1,
                    (CONTENT, &same.0),
                    Along::Argument(same.1),
                )?
                else {
                    return Err(made.error());
                };
                token = cast;
                changed = true;
            }
            if let Some(to) = to {
                // value_at(bytes_of(at)) is at, and the cell over the first
                // bytes of a cell is the narrower cell at it.
                let law = match narrow_of(ctx, to, origin)? {
                    Some(narrow) => stated(
                        ctx,
                        builtins.global(Known::BytesPrefixIsRetype),
                        &narrow.args,
                        origin,
                    )?,
                    None => stated(
                        ctx,
                        builtins.global(Known::BytesValueAtOfBytesIsItself),
                        &[*cell, *to],
                        origin,
                    )?,
                };
                let Some(cast) = cast_token(
                    ctx,
                    origin,
                    token.0,
                    &token.1,
                    (1, to),
                    Along::Argument(law.0),
                )?
                else {
                    return Err(made.error());
                };
                token = cast;
                changed = true;
            }
            if !changed {
                return body(ctx);
            }
            crate::tokens::used_by_kept(ctx, given_term, loc, name);
            bound_token(ctx, &place, token, origin, &mut *body)
        },
    )
}

/// The place of the content among the arguments of `Access`.
const CONTENT: usize = 2;

/// Where the bytes held are `to_bytes(item)` of a filled `item` of the type
/// of the cell, the content `.Initialized(item)` and the proof that the content
/// `as_value` gives, `.Initialized(valid.value)`, which is `from_bytes(valid)`, is
/// that one: `congruence` of the prelude over the law `from_to_bytes` (`lang.md`
/// 3.5). `None` for any other bytes, and where `item` is not known to be
/// filled: a value with an empty cell in it may have the bytes of another.
fn value_of_its_bytes<'r>(
    ctx: &mut Ctx<'_, 'r>,
    cell: &Value<'r>,
    content: &Value<'r>,
    valid: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<(Value<'r>, TermId)>> {
    let builtins = *ctx.cx().signature().builtins();
    let (Some(to_bytes), Some(law), Some(cong), Some(held), Some(init), Some(filled)) = (
        builtins.global(Known::BytesToBytes),
        builtins.global(Known::BytesFromToBytes),
        builtins.global(Known::PreludeCongruence),
        builtins.type_con(Known::PreludeContent),
        builtins.ctor(Known::PreludeContentInitialized),
        builtins.global(Known::PreludeFilled),
    ) else {
        return Ok(None);
    };
    let Some(bytes) = held_value(ctx, content)? else {
        return Ok(None);
    };
    // Forcing stops at a call of `to_bytes`: it is read as it is written.
    let folded = ctx.force(&bytes)?;
    let (Value::Rigid(Head::Global(id, ..), spine)
    | Value::Unfold(UnfoldHead::Global(id, ..), spine, _)) = &folded
    else {
        return Ok(None);
    };
    let [lus_core::value::Elim::App(args)] = spine.as_slice() else {
        return Ok(None);
    };
    let [of, item] = args.as_ref() else {
        return Ok(None);
    };
    if *id != to_bytes || !crate::call::converts_as_is(ctx, of, cell)? {
        return Ok(None);
    }
    let goal = applied(ctx, filled, vec![*cell, *item])?;
    let crate::holes::Asked::Proved(filled) = ctx.ask_quietly(&goal, origin)? else {
        return Ok(None);
    };
    let terms = [
        ctx.quote(cell)?,
        ctx.quote(item)?,
        filled,
        ctx.quote(valid)?,
    ];
    let law = stated_terms(ctx, Some(law), &terms, origin)?;
    // Eq(from_bytes(valid), item): its sides are what `congruence` goes between.
    let Value::TypeCon(_, sides, ..) = ctx.force(&law.1)? else {
        return Ok(None);
    };
    let [_, from, _] = sides.as_ref() else {
        return Ok(None);
    };
    let held_ty =
        lus_core::make::type_con_value(ctx.cx(), held, ctx.cx().region().run(vec![*cell]));
    let cell_term = ctx.quote(cell)?;
    // function (item: T) { .Initialized(item) }
    let before = ctx.locals_len();
    let name = ctx.no_name();
    let level = ctx.push_bound(None, name, *cell, Some(lus_term::ids::Mark::Erased));
    let full = lus_core::make::ctor_value(
        ctx.cx(),
        init,
        ctx.cx().region().run(vec![*cell, Value::var(level)]),
    );
    let body = ctx.quote(&full);
    ctx.truncate_locals(before);
    let body = body?;
    let telescope = ctx
        .cx_mut()
        .store_mut()
        .add_telescope(&[lus_term::term::Binder::new(
            name,
            cell_term,
            Written::None,
            false,
        )]);
    let family = ctx.add(Term::Lam(telescope, body), origin);
    let held_ty_term = ctx.quote(&held_ty)?;
    let from_term = ctx.quote(from)?;
    let item_term = ctx.quote(item)?;
    let proof = crate::bundled::cong_call(
        ctx,
        cong,
        [cell_term, held_ty_term, family, from_term, item_term, law.0],
        origin,
    )?;
    let to = lus_core::make::ctor_value(ctx.cx(), init, ctx.cx().region().run(vec![*cell, *item]));
    Ok(Some((to, proof)))
}

/// The `Valid(T, bytes)` that `as_value` owes (`lang.md` 3.5), as the
/// entry of its call: a fact in scope of that type, and with none the goal
/// decided here by looking at the type, which fails with LUS3005. The
/// content of the cell names the proof, so it is made before the call and
/// not left to a hole. A goal that waits for an unknown is left out, and
/// the hole the call makes for it is decided when the unknown is.
fn owed_valid<'r>(
    ctx: &mut Ctx<'_, 'r>,
    cell: &Value<'r>,
    content: &Value<'r>,
    origin: Origin,
) -> Elab<'r, Option<Entry<'r>>> {
    let bytes = match held_value(ctx, content)? {
        Some(bytes) => bytes,
        None => *content,
    };
    let Some(valid) = ctx.cx().signature().builtins().type_con(Known::BytesValid) else {
        return Ok(None);
    };
    let goal =
        lus_core::make::type_con_value(ctx.cx(), valid, ctx.cx().region().run([*cell, bytes]));
    let locals: Vec<(Lvl, Value)> = ctx
        .locals()
        .iter()
        .filter(|local| local.kind.binds())
        .map(|local| (local.level, local.ty))
        .collect();
    for (level, ty) in locals.into_iter().rev() {
        if crate::call::converts_as_is(ctx, &ty, &goal)? {
            let term = crate::memory::var(ctx, level, origin)?;
            return Ok(Some(Entry::Term(term, ty)));
        }
    }
    match ctx.ask(&goal, origin)? {
        crate::holes::Asked::Proved(proof) => Ok(Some(Entry::Term(proof, goal))),
        crate::holes::Asked::Waits(_) => Ok(None),
        crate::holes::Asked::Refuted(error) => {
            let loc = ctx.loc(origin);
            Err(ElabError::of(crate::holes::diagnostic(loc, &error)))
        }
    }
}

#[cfg(test)]
mod tests {
    use lus_diag::span::{FileId, Loc, Span};

    use super::*;

    fn at() -> Loc {
        Loc::new(FileId::new(0), Span::new(0, 1))
    }

    #[test]
    fn a_request_left_at_the_limit_of_moves_decides_nothing() {
        let error = ElabError::of(Diagnostic::new(codes::NO_ACCESS_HERE, at(), "no access"));
        let ElabError::Plain(made) = at_the_most_moves(error) else {
            panic!("the error is no longer the one of the request");
        };
        // A limit never answers that the program is wrong (`lang.md` 3.1).
        assert_eq!(made.code, codes::TERM_TOO_DEEP);
        assert_eq!(made.message, "no access");
        assert!(
            made.notes.iter().any(|note| note
                .message
                .contains("moves the checker wrote in front of this statement")),
            "{:?}",
            made.notes
        );
    }

    #[test]
    fn a_request_left_at_the_limit_of_one_mend_decides_nothing() {
        let error = ElabError::of(Diagnostic::new(codes::NO_ACCESS_HERE, at(), "no access"));
        let ElabError::Plain(made) = at_the_most_mends(error) else {
            panic!("the error is no longer the one of the request");
        };
        assert_eq!(made.code, codes::TERM_TOO_DEEP);
        assert_eq!(made.message, "no access");
        assert!(
            made.notes.iter().any(|note| note
                .message
                .contains("moves nested in one mend of an array")),
            "{:?}",
            made.notes
        );
    }

    #[test]
    fn a_fact_left_unstated_at_the_limit_is_its_own_limit() {
        let error = ElabError::of(Diagnostic::new(codes::TERM_TOO_DEEP, at(), "the facts"));
        let ElabError::Plain(made) = at_the_most_moves(error) else {
            panic!("the error is no longer the one of the facts");
        };
        assert!(made.notes.is_empty(), "{:?}", made.notes);
    }
}
