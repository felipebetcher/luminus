//! Async functions (`lang.md` 2.5): what the checker makes of
//! `name = async function (params) -> R { ... e.await ... }`.
//!
//! The parser puts eleven definitions before the program's: `name#plain`,
//! `name#Arguments`, `name#Frame`, `name#Held`, `name#State`, `name#Output`,
//! `name#Children`, `name#Kids`, `name#Asks`, `name#start` and `name#step`,
//! with `name#afterN` for each `await` and `name#loopN` for each loop that
//! holds one before the step, each bound to the [`Expr::Machine`] of its
//! part, and `name#future` after it. The program's own definition is the
//! record `std.driver.Machine` of
//! them. Each part is elaborated from a tree this module builds, read in
//! place of the module's ([`Ctx::set_lowered`]), and is checked as any
//! definition is: by the passes over the core and by the kernel. Nothing here
//! is trusted: a wrong tree is refused where it is checked.
//!
//! - `name#plain` is the body as the program wrote it, in a plain function
//!   given a function that answers a request and one that awaits a future:
//!   each `e.await` on a request is `want#k = e` and a call of `perform#`,
//!   each on a future a call of `child#`. It is the body checked as any
//!   body. Where each `await` stands, the checker notes what is in scope
//!   ([`Seen`]).
//! - From what was noted, each `await` is a constructor of `name#Frame`,
//!   which keeps in the program what the code after it reads, and erased what
//!   only the request names, and a case of `name#Held`, the equation of the
//!   parameters it keeps to the arguments. An `await` on a future keeps
//!   erased the child's arguments and state in its constructor. A stop on a
//!   request whose kind the code shows holds its mail first in its
//!   constructor, `fm#: std.driver.MailOf(.K)`, where the function has no
//!   keys and no token is live across the stop. `name#State` is the frame and what is held, over the arguments.
//! - `name#Asks` gives, of each state, the request it waits on, rebuilt from
//!   what the state holds, or the child's; `name#Output` the type of the
//!   result.
//! - `name#Children` is the record of the slots of the children: one
//!   `std.driver.Slot` for each callee, which its awaits hold in turn, the
//!   cells of the frame, and the mails that lie in no constructor of the
//!   frame. `name#Kids` is what the task holds of its frame in each state:
//!   the tokens of the fields of the state but the mail of the stop, with
//!   the shell of the frame, and the cut of the slot of the child it awaits,
//!   at the child's full type, or the empty access (`lang.md` 2.10).
//! - `name#start` builds the first state from the arguments in the cell of
//!   the state, with the equation that it waits on nothing yet.
//! - `name#step` is the body cut at each `await`, of the type of the field
//!   `step` of `std.driver.Machine`: from the state in the frame it runs to
//!   the next `await`, writes the state with the request in the mail of its
//!   stop, cuts it, and hands up the kind, the mail and the access to it, or
//!   runs to the end and writes the result. Where it resumes it reads the
//!   tag of the state through the shell, takes back the access to the mail
//!   from what woke it, reads the frame whole, mended at the reply, and
//!   takes the reply out of the mail it read. At an `await`
//!   on a future the child is started in its slot and stepped there by
//!   `std.driver.step_machine`, its state and its mail never copied into
//!   the task's: the task waits on what the child waits on, which its state
//!   keeps, and goes on with the child's result where the child ends.
//!   The statements after a `match` that holds an `await` are written again
//!   in each branch, and after each exit of a binding, so that each `await`
//!   ends its block.
//! - `name#afterN` is the code after the `await` numbered `N`, written once:
//!   a function of what its state keeps and of the reply or the child's
//!   result, which the step calls in tail position where it resumes the
//!   stop and where a child ends at its first step (`lang.md` 2.5).
//! - `name#loopN` is the loop numbered `N` that holds an `await`, run from
//!   given states, with the code after it at each exit: a function the step
//!   calls where the code enters the loop and where a turn that a stop cut
//!   reaches `self`. Inside it a loop and the code after an `await` are
//!   written in place, so that no part calls one that calls it back; the
//!   cell, the result and the slots the stop or the end writes are states
//!   of the loop (`lang.md` 2.14). A part calls only parts that stand later
//!   in the source, before it in the order of the definitions.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use lus_core::eval::Cx;
use lus_core::quote::{QuoteMode, quote};
use lus_core::rebuild::map_children;
use lus_core::value::Value;
use lus_core::zonk::zonk;
use lus_diag::codes;
use lus_diag::diagnostic::{Data, Diagnostic};
use lus_diag::span::Span;
use lus_syntax::ast::{
    Arg, Ast, AstBuilder, Binder, Branch, CtorDecl, Expr, ExprId, FieldPat, FunctionData, Ident,
    LoopData, LoopState, MACHINE_LIMIT, MachinePart, Mark, Pat, PatId, Range, Stmt, StmtId,
    TypeDefData,
};
use lus_syntax::intern::Symbol;
use lus_term::children::{Child, children};
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{GlobalId, Ix, Lvl, TermId};
use lus_term::term::Term;

use crate::ctx::{Ctx, LocalKind};
use crate::error::{Elab, ElabError};
use crate::session::ModuleId;

/// Which definition of an async function is elaborated: one of its parts, or
/// the record of them, the program's own definition.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Part {
    /// One of the parts the parser wrote a definition for.
    Of(MachinePart),
    /// The definition the program wrote: the record of the parts.
    Record,
}

/// What the checker learned of one async function, kept from the definition
/// of one part to the next.
#[derive(Default)]
pub struct Machine<'s> {
    /// The tree of `name#plain`, once built.
    plain: Option<Built<'s>>,
    /// The tree of the other parts, built once from what the plain function
    /// showed.
    parts: Option<Built<'s>>,
    /// What the checker saw at each `await` of the plain function, by its
    /// number in the order of the source.
    seen: BTreeMap<usize, Seen>,
    /// What the checker saw where each `loop` that holds an `await` starts,
    /// before its first values, by its number in the order of the source.
    entries: BTreeMap<usize, Seen>,
    /// Whether building the other parts failed: its error was reported for
    /// the first part that asked, and the others are not checked.
    failed: bool,
    /// What building the tree of the other parts read of the signature: a
    /// part that reads the tree reads it too.
    parts_reads: Vec<lus_term::read_set::Read>,
}

/// Makes the machine of the async function at `key` when the run has none:
/// a part taken whole from what an earlier run kept stands where its
/// definition would have made it, so the machines after it keep their
/// numbers.
pub(crate) fn enter(ctx: &mut Ctx<'_, '_>, key: (ModuleId, ExprId)) {
    ctx.machines_mut().entry(key).or_default();
}

/// The async function a statement is a part of, or the record of, by its
/// module and the expression of the function, and whether it is the plain
/// function.
pub(crate) fn of_statement(ctx: &Ctx<'_, '_>, stmt: StmtId) -> Option<((ModuleId, ExprId), bool)> {
    let Stmt::Def {
        value: Some(value), ..
    } = ctx.stmt(stmt)
    else {
        return None;
    };
    match ctx.expr(value) {
        Expr::Machine { function, part } => {
            Some(((ctx.module(), function), part == MachinePart::Plain))
        }
        Expr::Async(_) => Some(((ctx.module(), value), false)),
        _ => None,
    }
}

/// The async function whose plain function is the global `global`.
pub(crate) fn of_plain(ctx: &Ctx<'_, '_>, global: GlobalId) -> Option<(ModuleId, ExprId)> {
    let item = ctx.item_of_global(global)?;
    let session = ctx.session();
    let stmt = session
        .items(item.module)
        .get(item.index as usize)?
        .definition;
    let ast = &session.module(item.module)?.ast;
    let Stmt::Def {
        value: Some(value), ..
    } = *ast.stmt(stmt)
    else {
        return None;
    };
    match ast.expr(value) {
        Expr::Machine {
            function,
            part: MachinePart::Plain,
        } => Some((item.module, *function)),
        _ => None,
    }
}

/// What the plain function of an async function saw, as an entry of a
/// statement keeps it: each term by the place a map gives it, each name by
/// its text, each site by its place in the statement.
#[derive(Clone, Debug, Default)]
pub(crate) struct KeptSeen {
    awaits: BTreeMap<usize, Seen<u32, String, (u32, u32)>>,
    loops: BTreeMap<usize, Seen<u32, String, (u32, u32)>>,
}

lus_image::image_struct!(KeptSeen { awaits, loops });

lus_image::image_struct!(Seen<T, N, P> {
    depth,
    locals,
    unused,
    want,
    child,
    args,
    cells,
    places,
    frames
});

lus_image::image_struct!(SeenLocal<T, N> {
    sym,
    ty,
    value,
    held,
    zero,
    token,
    origin
});

lus_image::image_struct!(SeenPlace<T, N, P> {
    sym,
    cell,
    site,
    ty,
    held
});

lus_image::image_enum!(Held {
    0 = Erased,
    1 = Once,
    2 = Many,
    3 = Token
});

lus_image::image_enum!(CellHeld {
    0 = Full,
    1 = Empty,
    2 = Other
});

/// What the plain function of the async function at `key` saw, kept:
/// `term` places a term, `site` a span. `None` when the run has no machine
/// for it, or a term or a site has no place.
pub(crate) fn kept_seen(
    ctx: &Ctx<'_, '_>,
    key: (ModuleId, ExprId),
    term: &mut dyn FnMut(TermId) -> Option<u32>,
    site: &dyn Fn(Span) -> Option<(u32, u32)>,
) -> Option<KeptSeen> {
    let machine = ctx.machines().get(&key)?;
    let text = |sym: &Symbol| Some(ctx.session().interner.get(*sym).to_string());
    let site = |span: &Span| site(*span);
    let mut kept = KeptSeen::default();
    for (at, seen) in &machine.seen {
        let image = seen.map(&mut |found| term(*found), &text, &site)?;
        kept.awaits.insert(*at, image);
    }
    for (at, seen) in &machine.entries {
        let image = seen.map(&mut |found| term(*found), &text, &site)?;
        kept.loops.insert(*at, image);
    }
    Some(kept)
}

/// Makes again what the plain function of the async function at `key`
/// saw, from what an entry kept: `term` gives the term at a place, `site`
/// the span. The machine is made when the run has none.
pub(crate) fn restore_seen(
    ctx: &mut Ctx<'_, '_>,
    key: (ModuleId, ExprId),
    kept: &KeptSeen,
    term: &dyn Fn(u32) -> Option<TermId>,
    site: &dyn Fn((u32, u32)) -> Option<Span>,
) -> Option<()> {
    // A name the source wrote is in the table of names already.
    let interner = &ctx.session().interner;
    let sym = |text: &String| interner.find(text);
    let site = |at: &(u32, u32)| site(*at);
    let mut seen = BTreeMap::new();
    for (at, image) in &kept.awaits {
        seen.insert(*at, image.map(&mut |found| term(*found), &sym, &site)?);
    }
    let mut entries = BTreeMap::new();
    for (at, image) in &kept.loops {
        entries.insert(*at, image.map(&mut |found| term(*found), &sym, &site)?);
    }
    let machine = ctx.machines_mut().entry(key).or_default();
    machine.seen = seen;
    machine.entries = entries;
    Some(())
}

/// Writes out what each `await` of the plain function of `function` saw,
/// with every unknown it names replaced by its solution: once the definition
/// ends, its unknowns let go of their scopes, and the other parts read what
/// was seen after that.
///
/// # Cost
///
/// One [`zonk_seen`] for each `await` of the function and each loop that
/// holds one: a zonk of the type and the value of each local in scope there.
///
/// # Called by
///
/// `crate::top::item_statement`, where the plain function is checked.
pub(crate) fn settle_seen<'r>(ctx: &mut Ctx<'_, 'r>, function: ExprId) -> Elab<'r, ()> {
    let key = (ctx.module(), function);
    let Some(machine) = ctx.machines_mut().get_mut(&key) else {
        return Ok(());
    };
    let seen = std::mem::take(&mut machine.seen);
    let entries = std::mem::take(&mut machine.entries);
    let mut settled = BTreeMap::new();
    for (at, one) in seen {
        settled.insert(at, zonk_seen(ctx, one)?);
    }
    let mut entered = BTreeMap::new();
    for (at, one) in entries {
        entered.insert(at, zonk_seen(ctx, one)?);
    }
    if let Some(machine) = ctx.machines_mut().get_mut(&key) {
        machine.seen = settled;
        machine.entries = entered;
    }
    Ok(())
}

/// A tree built for some parts of an async function.
struct Built<'s> {
    tree: &'s Ast,
    /// Its number among the trees of the run, which keeps its origins apart.
    number: u32,
    /// The declared type and the value of each part it holds.
    defs: BTreeMap<Part, (Option<ExprId>, ExprId)>,
    /// What each `Expr::Core` of the tree stands for, by its number.
    cores: Vec<Core>,
    /// In the tree of the plain function: the number of the `await` each
    /// marker stands for.
    marks: BTreeMap<ExprId, usize>,
}

/// A term of the plain function, and how each local it names is reached
/// where an `Expr::Core` stands for it.
#[derive(Clone)]
struct Core {
    /// The term, with every unknown replaced.
    term: TermId,
    /// How many binders of the plain function it stands under.
    depth: u32,
    /// How each local of the plain function is reached, by its level.
    reach: Rc<BTreeMap<u32, Reach>>,
}

/// How a local of the plain function is reached in another part.
#[derive(Clone)]
enum Reach {
    /// By a name in scope there.
    Name(Symbol),
    /// By its value, a term under as many binders as its level.
    Value(TermId),
    /// By a field of a name in scope: a parameter, by its number among the
    /// fields of `arguments#`, and its name.
    Field(Symbol, u32, Symbol),
    /// The cell of a local in the frame, which a term names only by its
    /// address: by the name in scope that is the address.
    Cell(Symbol),
}

/// What is in scope where an `await` of the plain function stands, written
/// as terms of the plain function, before its unknowns are replaced.
///
/// A term is a `T`, a name an `N` and a site a `P`: in the run, a term, a
/// symbol and a span; kept, a place a map gives the term, the text of the
/// name and a place in the statement ([`KeptSeen`]).
#[derive(Clone, Debug)]
struct Seen<T = TermId, N = Symbol, P = Span> {
    /// How many locals were in scope, binding or not: the level the next
    /// one takes.
    depth: u32,
    /// The locals that bind, by their level.
    locals: BTreeMap<u32, SeenLocal<T, N>>,
    /// The tokens nothing used yet, each as its local, how many fields into
    /// it, and its path as a message writes it, but the ones the driver gives
    /// a step: a `Host` and the `Mask` of the thread.
    unused: Vec<(u32, usize, String)>,
    /// The request, as the call that answers it in the plain function takes
    /// it, with how many binders it stands under there.
    want: Option<(T, u32)>,
    /// For an `await` on a future: the machine, as the call of `child#` in
    /// the plain function names it, with how many binders it stands under.
    child: Option<(T, u32)>,
    /// For an `await` on a future: the child's arguments, as the call of
    /// `child#` in the plain function names them, with how many binders they
    /// stand under.
    args: Option<(T, u32)>,
    /// The levels of what the cells of the locals with an address gave. A
    /// cell is of the frame of the function that runs (`lang.md` 2.10): the
    /// state keeps the local by value, and the step gives it a cell of its
    /// own where it binds it again.
    cells: BTreeSet<u32>,
    /// The levels of the locals with an address: a read of one uses the
    /// access of its cell.
    places: BTreeSet<u32>,
    /// The locals with an address a binding of the source made, by the
    /// level of their value: the ones whose cell the frame may hold.
    frames: BTreeMap<u32, SeenPlace<T, N, P>>,
}

impl<T, N, P> Seen<T, N, P> {
    /// The same, with each term, name and site written another way;
    /// `None` when one of them cannot be.
    fn map<U, M, Q>(
        &self,
        term: &mut dyn FnMut(&T) -> Option<U>,
        name: &dyn Fn(&N) -> Option<M>,
        site: &dyn Fn(&P) -> Option<Q>,
    ) -> Option<Seen<U, M, Q>> {
        let sym = |found: &Option<N>| match found {
            Some(found) => name(found).map(Some),
            None => Some(None),
        };
        let mut locals = BTreeMap::new();
        for (level, local) in &self.locals {
            let value = match &local.value {
                Some(value) => Some(term(value)?),
                None => None,
            };
            let local = SeenLocal {
                sym: sym(&local.sym)?,
                ty: term(&local.ty)?,
                value,
                held: local.held,
                zero: local.zero,
                token: local.token,
                origin: local.origin.clone(),
            };
            locals.insert(*level, local);
        }
        let mut under = |found: &Option<(T, u32)>| match found {
            Some((at, depth)) => term(at).map(|at| Some((at, *depth))),
            None => Some(None),
        };
        let (want, child, args) = (under(&self.want)?, under(&self.child)?, under(&self.args)?);
        let mut frames = BTreeMap::new();
        for (level, place) in &self.frames {
            let ty = match &place.ty {
                Some(ty) => Some(term(ty)?),
                None => None,
            };
            let place = SeenPlace {
                sym: sym(&place.sym)?,
                cell: place.cell,
                site: site(&place.site)?,
                ty,
                held: place.held,
            };
            frames.insert(*level, place);
        }
        Some(Seen {
            depth: self.depth,
            locals,
            unused: self.unused.clone(),
            want,
            child,
            args,
            cells: self.cells.clone(),
            places: self.places.clone(),
            frames,
        })
    }
}

/// A local with an address where an `await` stands, as the frame of the
/// task may hold its cell (`lang.md` 2.10, 4.11).
#[derive(Clone, Debug)]
struct SeenPlace<T = TermId, N = Symbol, P = Span> {
    /// Its name, or none for the cell of an `alloca`.
    sym: Option<N>,
    /// The level of what its cell gave.
    cell: u32,
    /// The statement that bound it.
    site: P,
    /// The type of its cell, under as many binders as the level of its
    /// value, where it is the type of the local.
    ty: Option<T>,
    /// What its cell holds there.
    held: CellHeld,
}

/// What the cell of a local with an address holds where an `await` stands,
/// by the access in scope.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum CellHeld {
    /// A value: `.Initialized(v)`.
    Full,
    /// Nothing: `.Uninitialized`.
    Empty,
    /// No access is in scope, or its content is neither.
    Other,
}

/// One local where an `await` stands.
#[derive(Clone, Debug)]
struct SeenLocal<T = TermId, N = Symbol> {
    sym: Option<N>,
    /// Its type, under as many binders as its level.
    ty: T,
    /// Its value, for a transparent binding, under as many binders as its
    /// level.
    value: Option<T>,
    held: Held,
    /// Whether its type is of class `ghost`, so that a field holds it erased
    /// with no mark (`lang.md` 1.2).
    zero: bool,
    /// Whether its type is of class `tracked`: a token, held erased or not.
    token: bool,
    /// Where a local with no name comes from, as an error lists it: "the
    /// `proof` that `.Yes = i < n` leaves out at line 12" (`lang.md` 3.1).
    origin: Option<String>,
}

/// How a local is held.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Held {
    /// Erased.
    Erased,
    /// In the program, used once.
    Once,
    /// In the program, as many times as it likes.
    Many,
    /// A token.
    Token,
}

/// The first number a mark of the plain tree takes for a `loop`: the
/// numbers below are the `await`s'.
const LOOP_MARK: usize = 1 << 20;

/// The names the checker gives the binders it adds, which no source can
/// write, so no name of the program is hidden by one.
const PERFORM: &str = "perform#";
const CHILD: &str = "child#";
/// The thread and the `Mask` the driver gives a step: a body finds the
/// `Mask` by its type and never names either, so a definition of the
/// program named `thread` or `root` stays its own (`lang.md` 2.5).
const THREAD: &str = "thread#";
const ROOT: &str = "root#";
/// The state a step is at, erased: a body never names it.
const STATE: &str = "state#";
/// The access to the mail of a stop at the reply the driver wrote over its
/// request (`lang.md` 4.11).
const POST: &str = "post#";
/// The access to the mail at the request a stop asks: a token is found by
/// its type, so it has a name of its own where `post#` may be in scope
/// already.
const ASKING: &str = "asking#";

/// The field of the record of slots that is the mail of the requests of
/// one kind, which every stop of the function that awaits a request of that
/// kind and holds no mail of its own writes its request into (`lang.md`
/// 4.11).
fn mail_field(kind: &str) -> String {
    format!("m#{kind}")
}

/// The field of the constructor of a stop that holds the mail of its
/// request, `std.driver.MailOf(.K)` (`lang.md` 2.5, 4.11).
const STOP_MAIL: &str = "fm#";

/// A byte in a constructor of a frame held cut that has no other field in
/// the program: the shell the step reads the tag through is what a cut by
/// field leaves (`lang.md` 2.10). The constructor of a stop that holds its
/// mail is larger, so the frame has room for it.
const NO_BYTE: &str = "z#";

/// The address of the frame where `name#Asks`, `name#Kids` and `name#start`
/// bind it; each binds [`SLOTS`] to the address of its record of slots.
const FRAME_AT: &str = "fr#";

/// The first state, as `name#start` writes it.
const FIRST: &str = "first#";

/// What woke the step, as its binder takes it: the step binds `got#` to it
/// at the state it reads off its frame.
const GOT: &str = "got0#";

/// The names of what the driver gives a step and takes back at each exit:
/// none of them is kept in a state (`lang.md` 4.2, 4.8). `done` is the
/// trace the `Host` is given at.
const GIVEN: [&str; 4] = [THREAD, "done", "host", ROOT];

/// A family of a machine, as `std.driver.Machine` names it.
#[derive(Clone, Copy)]
enum Family {
    State,
    Output,
    Awaiting,
    Slots,
    SlotAccess,
}

// ---- the entry points --------------------------------------------------------

/// The tree, its number, the declared type and the value of one part of the
/// async function whose `async` node is `function`, for the definition of
/// that part to be elaborated from. The plain function's tree is built
/// first; the others once the plain function is elaborated, from what it
/// showed at each `await`.
///
/// # Cost
///
/// The plain tree copies the body once. The other parts copy each piece of
/// the body once for each path that reaches it after a `match` that holds an
/// `await`, and read the scope noted at each `await`: linear in the locals
/// there, with one zonk of each type kept. Both are built once per function
/// and run, and each later part is a lookup.
///
/// # Called by
///
/// `crate::top::item_statement`.
pub fn prepare<'s, 'r>(
    ctx: &mut Ctx<'s, 'r>,
    function: ExprId,
    part: Part,
) -> Elab<'r, (&'s Ast, u32, Option<ExprId>, ExprId)> {
    let key = (ctx.module(), function);
    let number = numbered(ctx, key);
    if !ctx.machines().contains_key(&key) {
        ctx.machines_mut().insert(key, Machine::default());
    }
    let Some(src) = ctx.module_ast() else {
        return Err(never(ctx, function, "an async function in no module"));
    };
    let root = function;
    let built = build_part(ctx, key, function, (src, root), part, number);
    let Some((tree, number, defs)) = built? else {
        return Err(never(
            ctx,
            function,
            "a tree of an async function that was not built",
        ));
    };
    match defs.get(&part) {
        Some((ty, value)) => Ok((tree, number, *ty, *value)),
        None => Err(never(
            ctx,
            function,
            "a part of an async function with no definition",
        )),
    }
}

/// The first number of the trees of the machine at `key`: its place among
/// the machines of the run, the next one when it has none yet, three
/// numbers to each.
fn numbered(ctx: &Ctx<'_, '_>, key: (ModuleId, ExprId)) -> u32 {
    let index = ctx.machines().keys().position(|known| *known == key);
    let index = index.unwrap_or(ctx.machines().len());
    u32::try_from(index)
        .unwrap_or(u32::MAX / 4)
        .saturating_mul(3)
}

/// The number of the tree of the plain function of the machine at `key`,
/// which a source expression of it names.
pub(crate) fn plain_tree(ctx: &Ctx<'_, '_>, key: (ModuleId, ExprId)) -> u32 {
    numbered(ctx, key).saturating_add(2)
}

/// The number of the tree of the parts of the machine at `key` but its
/// plain function, which a source expression of one of them names.
pub(crate) fn parts_tree(ctx: &Ctx<'_, '_>, key: (ModuleId, ExprId)) -> u32 {
    numbered(ctx, key).saturating_add(3)
}

/// The tree of a part, built when it is first asked for: the plain
/// function's, or the other parts' once the plain function is checked.
#[allow(clippy::type_complexity)]
fn build_part<'s, 'r>(
    ctx: &mut Ctx<'s, 'r>,
    key: (ModuleId, ExprId),
    function: ExprId,
    (src, root): (&'s Ast, ExprId),
    part: Part,
    number: u32,
) -> Elab<'r, Option<(&'s Ast, u32, BTreeMap<Part, (Option<ExprId>, ExprId)>)>> {
    Ok(match part {
        Part::Of(MachinePart::Plain) => {
            if ctx
                .machines()
                .get(&key)
                .is_none_or(|known| known.plain.is_none())
            {
                let made = build_plain(ctx, function, (src, root), number.saturating_add(2))?;
                if let Some(known) = ctx.machines_mut().get_mut(&key) {
                    known.plain = Some(made);
                }
            }
            plain_of(ctx, key)
        }
        _ => {
            // A part reads what the plain function saw, which the tree of
            // the parts is built from.
            if let Some(global) =
                plain_item(ctx, function).and_then(|item| ctx.global_of_item(item))
            {
                lus_term::read_set::note(|| {
                    lus_term::read_set::Read::Derived(lus_term::read_set::Derived::Seen, global)
                });
            }
            // A part that failed and left no type is the cause of what the
            // parts after it, which read it, would say: they are not
            // checked because of it (`lang.md` section 8).
            if let Some(failed) = failed_before(ctx, function, part) {
                return Err(ElabError::NotChecked(
                    crate::error::NotCheckedBecause::Item(failed),
                ));
            }
            // One cause is reported once: the parts after the first that
            // failed are not checked because of it (`lang.md` section 8).
            if ctx.machines().get(&key).is_some_and(|known| known.failed) {
                return Err(match plain_item(ctx, function) {
                    Some(item) => {
                        ElabError::NotChecked(crate::error::NotCheckedBecause::Item(item))
                    }
                    None => never(ctx, function, "an async function with no plain function"),
                });
            }
            if ctx
                .machines()
                .get(&key)
                .is_none_or(|known| known.parts.is_none())
            {
                // What the build reads is noted apart, for each part that
                // reads the tree after it.
                lus_term::read_set::start();
                let made = build_parts(ctx, key, function, (src, root), parts_tree(ctx, key));
                let reads = lus_term::read_set::finish();
                let made = match made {
                    Ok(made) => made,
                    Err(error) => {
                        if let Some(known) = ctx.machines_mut().get_mut(&key) {
                            known.failed = true;
                        }
                        return Err(error);
                    }
                };
                if let Some(known) = ctx.machines_mut().get_mut(&key) {
                    known.parts = Some(made);
                    known.parts_reads = reads;
                }
            } else if let Some(known) = ctx.machines().get(&key) {
                lus_term::read_set::note_all(&known.parts_reads);
            }
            parts_of(ctx, key)
        }
    })
}

/// The tree of the plain function of a machine, with its number and its
/// definitions.
#[allow(clippy::type_complexity)]
fn plain_of<'s, 'r>(
    ctx: &Ctx<'s, 'r>,
    key: (ModuleId, ExprId),
) -> Option<(&'s Ast, u32, BTreeMap<Part, (Option<ExprId>, ExprId)>)> {
    let built = ctx.machines().get(&key)?.plain.as_ref()?;
    Some((built.tree, built.number, built.defs.clone()))
}

/// The tree of the other parts of a machine, with its number and its
/// definitions.
#[allow(clippy::type_complexity)]
fn parts_of<'s, 'r>(
    ctx: &Ctx<'s, 'r>,
    key: (ModuleId, ExprId),
) -> Option<(&'s Ast, u32, BTreeMap<Part, (Option<ExprId>, ExprId)>)> {
    let built = ctx.machines().get(&key)?.parts.as_ref()?;
    Some((built.tree, built.number, built.defs.clone()))
}

/// `await` where it is elaborated (`lang.md` 2.5). In the plain function of
/// an async body it is the marker the tree writes before the call that
/// answers the request: the checker notes what is in scope there, and the
/// marker is `Unit`. Anywhere else it is LUS0005: no async body stops there.
///
/// # Cost
///
/// One quote of the type of each local in scope, and of the value of each
/// transparent binding, and one [`crate::tokens::unused`], which reads the
/// scope once. Once per `await` of each attempt at the plain function.
///
/// # Called by
///
/// `crate::expr::infer`.
pub fn await_here<'r>(
    ctx: &mut Ctx<'_, 'r>,
    expr: ExprId,
    request: ExprId,
) -> Elab<'r, (TermId, Value<'r>)> {
    let found = ctx.lowered().and_then(|(tree, _)| {
        ctx.machines().iter().find_map(|(key, machine)| {
            let plain = machine.plain.as_ref()?;
            if !std::ptr::eq(plain.tree, tree) {
                return None;
            }
            plain.marks.get(&expr).map(|at| (*key, *at))
        })
    });
    let Some((key, at)) = found.filter(|(_, at)| *at < LOOP_MARK) else {
        let name = ctx
            .definition()
            .map(|definition| ctx.text(definition.sym).to_string());
        return Err(outside_async(ctx, ctx.expr_loc(expr), name.as_deref()));
    };
    let _ = request;
    let seen = see(ctx)?;
    if let Some(machine) = ctx.machines_mut().get_mut(&key) {
        machine.seen.insert(at, seen);
    }
    let loc = ctx.expr_loc(expr);
    let (unit, ctor) = crate::block::unit_of(ctx, loc)?;
    let origin = ctx.origin_of_expr(expr);
    let term = ctx.add_mention(lus_core::make::Head::Ctor(ctor), origin);
    let ty = ctx.add_mention(lus_core::make::Head::Former(unit), origin);
    let ty = ctx.eval(ty)?;
    Ok((term, ty))
}

/// A `loop` where it is elaborated: in the plain function of an async body,
/// one that holds an `await`, the checker notes what is in scope where it
/// starts, before its first values. The step enters the loop through a
/// function of that scope (`lang.md` 2.5). Anywhere else it does nothing.
///
/// # Cost
///
/// A lookup of the tree being elaborated; in a plain function, one
/// [`see`] for each loop that holds an `await`, at each attempt.
///
/// # Called by
///
/// `crate::loops::infer_loop` and `crate::loops::check_loop`.
pub fn loop_here<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId) -> Elab<'r, ()> {
    let found = ctx.lowered().and_then(|(tree, _)| {
        ctx.machines().iter().find_map(|(key, machine)| {
            let plain = machine.plain.as_ref()?;
            if !std::ptr::eq(plain.tree, tree) {
                return None;
            }
            plain.marks.get(&expr).map(|at| (*key, *at))
        })
    });
    let Some((key, at)) = found.filter(|(_, at)| *at >= LOOP_MARK) else {
        return Ok(());
    };
    let seen = see(ctx)?;
    if let Some(machine) = ctx.machines_mut().get_mut(&key) {
        machine.entries.insert(at - LOOP_MARK, seen);
    }
    Ok(())
}

/// `Expr::Core` where it is elaborated: the term it stands for, with each
/// local of the plain function reached as its entry says, and its type.
///
/// # Cost
///
/// One walk of the term as a tree, a node shared in the store once per place
/// it is read from, and one lookup of a local by name for each variable; a
/// transparent binding is walked again where it is reached. Then one
/// evaluation and one inference of the result's type through
/// [`type_of_core`], as [`crate::expr::infer`] reads it.
///
/// # Called by
///
/// `crate::expr::infer`.
pub fn core_here<'r>(ctx: &mut Ctx<'_, 'r>, expr: ExprId, number: u32) -> Elab<'r, TermId> {
    let found = ctx.lowered().and_then(|(tree, _)| {
        ctx.machines().values().find_map(|machine| {
            let parts = machine.parts.as_ref()?;
            if !std::ptr::eq(parts.tree, tree) {
                return None;
            }
            parts.cores.get(number as usize).cloned()
        })
    });
    let Some(core) = found else {
        return Err(never(
            ctx,
            expr,
            "a term of an async function that was not kept",
        ));
    };
    let origin = ctx.origin_of_expr(expr);
    let mut walk = Reaching {
        ctx,
        reach: &core.reach,
        origin,
    };
    walk.term(core.term, core.depth, 0, 0)
}

/// Rebuilds a term of the plain function where an `Expr::Core` stands.
struct Reaching<'c, 's, 'r> {
    ctx: &'c mut Ctx<'s, 'r>,
    reach: &'c BTreeMap<u32, Reach>,
    origin: lus_term::ids::Origin,
}

impl<'r> Reaching<'_, '_, 'r> {
    /// `term`, written under `depth` binders of the plain function and
    /// `inside` of its own, as it reads where the elaboration stands, under
    /// `inside` binders.
    fn term(&mut self, term: TermId, depth: u32, inside: u32, rec: u32) -> Elab<'r, TermId> {
        if rec >= MAX_DEPTH {
            return Err(ElabError::Core(CoreError::TooDeep));
        }
        let node = self
            .ctx
            .cx()
            .store()
            .term(term)
            .ok_or(ElabError::Core(CoreError::BadId))?;
        // The address of a cell in the frame, by the local that holds it.
        if let Term::Proj(base, 0, _) = node
            && let Some(Term::Var(Ix(ix))) = self.ctx.cx().store().term(base)
            && ix >= inside
            && let Some(level) = depth.checked_sub((ix - inside).saturating_add(1))
            && let Some(Reach::Cell(address)) = self.reach.get(&level).cloned()
        {
            let here = self.named(address)?;
            let at = self.ctx.depth();
            return Ok(lus_core::weaken::weaken(
                self.ctx.cx_mut(),
                here,
                at,
                inside,
            )?);
        }
        if let Term::Var(Ix(ix)) = node {
            if ix < inside {
                return Ok(term);
            }
            let outer = ix - inside;
            let Some(level) = depth.checked_sub(outer.saturating_add(1)) else {
                return Err(ElabError::Core(CoreError::BadId));
            };
            let here = self.local(level, rec)?;
            let at = self.ctx.depth();
            return Ok(lus_core::weaken::weaken(
                self.ctx.cx_mut(),
                here,
                at,
                inside,
            )?);
        }
        // The children are rebuilt first, since the walk needs the context
        // that `map_children` holds while it runs; it then takes them in the
        // order `children` gave them.
        let list: Vec<Child> = children(self.ctx.cx().store(), self.ctx.cx().signature(), node)?
            .into_iter()
            .collect();
        let mut rebuilt = Vec::with_capacity(list.len());
        for child in &list {
            let under = inside.saturating_add(child.binders);
            rebuilt.push(self.term(child.term, depth, under, rec + 1)?);
        }
        let mut at = 0usize;
        let mut give = |_: &mut Cx<'r>, _: Child| -> Result<TermId, CoreError> {
            let done = rebuilt.get(at).copied().ok_or(CoreError::BadId)?;
            at += 1;
            Ok(done)
        };
        match map_children(self.ctx.cx_mut(), node, &mut give)? {
            Some(moved) => Ok(self.ctx.add(moved, self.origin)),
            None => Ok(term),
        }
    }

    /// The term a local of the plain function at `level` is here, under no
    /// binder of the term.
    fn local(&mut self, level: u32, rec: u32) -> Elab<'r, TermId> {
        let Some(how) = self.reach.get(&level).cloned() else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        match how {
            Reach::Name(sym) => self.named(sym),
            Reach::Value(value) => self.term(value, level, 0, rec + 1),
            Reach::Field(base, number, field) => {
                let base = self.named(base)?;
                let name = self.ctx.name(field);
                Ok(self.ctx.add(Term::Proj(base, number, name), self.origin))
            }
            Reach::Cell(_) => Err(ElabError::Core(CoreError::BadId)),
        }
    }

    /// The variable of the innermost local of that name in scope.
    fn named(&mut self, sym: Symbol) -> Elab<'r, TermId> {
        let Some(at) = self.ctx.lookup_local(sym) else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        let level = self
            .ctx
            .local(at)
            .map(|local| local.level.0)
            .ok_or(ElabError::Core(CoreError::BadId))?;
        let depth = self.ctx.depth().0;
        let ix = depth
            .checked_sub(level.saturating_add(1))
            .ok_or(ElabError::Core(CoreError::BadId))?;
        Ok(self.ctx.add(Term::Var(Ix(ix)), self.origin))
    }
}

/// The value a branch's index unification gave the pattern variable at
/// `level`, where it names only the locals before it: in the branch the
/// variable is that value, as a transparent binding is, and a state that
/// keeps what is typed by it keeps it as that value (`lang.md` 2.6).
fn solved<'r>(ctx: &mut Ctx<'_, 'r>, level: Lvl) -> Elab<'r, Option<TermId>> {
    let Some(value) = ctx.cx().def(level).cloned() else {
        return Ok(None);
    };
    let depth = ctx.depth();
    let whole = quote(ctx.cx_mut(), depth, &value, QuoteMode::Folded)?;
    if free_levels(ctx.cx(), whole, depth.0)?
        .iter()
        .any(|named| *named >= level.0)
    {
        return Ok(None);
    }
    Ok(Some(quote(ctx.cx_mut(), level, &value, QuoteMode::Folded)?))
}

/// What is in scope where the elaboration stands, as [`Seen`] keeps it. The
/// request is read later, off the call that answers it.
fn see<'r>(ctx: &mut Ctx<'_, 'r>) -> Elab<'r, Seen> {
    let locals: Vec<_> = ctx
        .locals()
        .iter()
        .filter(|local| local.kind.binds())
        .cloned()
        .collect();
    let mut kept = BTreeMap::new();
    for local in locals {
        let level = local.level;
        let ty = quote(ctx.cx_mut(), level, &local.ty, QuoteMode::Folded)?;
        let value = match &local.kind {
            LocalKind::Defined(value) => {
                Some(quote(ctx.cx_mut(), level, value, QuoteMode::Folded)?)
            }
            LocalKind::Bound => solved(ctx, level)?,
            _ => None,
        };
        let held = if local.tracked {
            Held::Token
        } else if local.in_program && local.once {
            Held::Once
        } else if local.in_program {
            Held::Many
        } else {
            Held::Erased
        };
        let class = crate::roles::class_here(ctx, &local.ty)?;
        let zero = class == lus_core::class::Class4::Zero;
        let token = class == lus_core::class::Class4::Tracked;
        let origin = match (local.sym, local.anonymous) {
            (None, Some(anonymous)) => Some(crate::hypotheses::origin_text(ctx, anonymous)),
            _ => None,
        };
        kept.insert(
            level.0,
            SeenLocal {
                sym: local.sym,
                ty,
                value,
                held,
                zero,
                token,
                origin,
            },
        );
    }
    let mut unused = Vec::new();
    for token in crate::tokens::unused(ctx)? {
        if !given(ctx, &token.ty)? {
            unused.push((token.root.0, token.steps.len(), token.text.clone()));
        }
    }
    let levels = crate::memory::cell_levels(ctx);
    let places = levels.iter().map(|(value, _)| value.0).collect();
    let cells = levels.into_iter().map(|(_, cell)| cell.0).collect();
    let mut frames = BTreeMap::new();
    for place in crate::memory::places(ctx)? {
        // The cell of an `alloca` has no name of the source, and no local
        // but the cell.
        let alloca = place.value == place.cell;
        let sym = match alloca {
            true => None,
            false => match place.sym {
                Some(sym) => Some(sym),
                None => continue,
            },
        };
        let level = place.value;
        // The cell has the type of the local where it leaves no parameter
        // out (`lang.md` 2.10).
        let ty = match ctx.local(level.0 as usize) {
            Some(_) if alloca => Some(quote(ctx.cx_mut(), level, &place.ty, QuoteMode::Folded)?),
            Some(local) => {
                let local_ty = local.ty;
                let of_cell = quote(ctx.cx_mut(), level, &place.ty, QuoteMode::Folded)?;
                let of_local = quote(ctx.cx_mut(), level, &local_ty, QuoteMode::Folded)?;
                (of_cell == of_local).then_some(of_cell)
            }
            None => None,
        };
        let held = match crate::memory::held_at(ctx, &place.at)? {
            Some((content, _)) if crate::memory::is_uninit(ctx, &content)? => CellHeld::Empty,
            Some((content, _)) if crate::memory::held_value(ctx, &content)?.is_some() => {
                CellHeld::Full
            }
            _ => CellHeld::Other,
        };
        frames.insert(
            level.0,
            SeenPlace {
                sym,
                cell: place.cell.0,
                site: place.site.span,
                ty,
                held,
            },
        );
    }
    Ok(Seen {
        depth: ctx.depth().0,
        locals: kept,
        unused,
        want: None,
        child: None,
        args: None,
        cells,
        places,
        frames,
    })
}

/// Whether a token is one the driver gives a step and takes back at each
/// exit: a `Host` or a `Mask` (`lang.md` 4.2, 4.8). It is found again after
/// the stop and never kept in a state.
fn given<'r>(ctx: &Ctx<'_, 'r>, ty: &Value<'r>) -> Elab<'r, bool> {
    use lus_core::value::Head;
    use lus_term::library::Known;
    let builtins = ctx.cx().signature().builtins();
    let host = builtins.global(Known::EffectsHost);
    let mask = builtins.global(Known::InvariantMask);
    Ok(match ctx.force(ty)? {
        Value::Rigid(Head::Global(id, ..), _)
        | Value::Unfold(lus_core::value::UnfoldHead::Global(id, ..), _, _) => {
            Some(id) == host || Some(id) == mask
        }
        _ => false,
    })
}

// ---- errors ------------------------------------------------------------------

/// LUS0005 for an `async` that stands before no definition of the top
/// level, or a limit of the machine.
fn not_here<'r>(ctx: &Ctx<'_, 'r>, loc: lus_diag::span::Loc, why: &str) -> ElabError<'r> {
    let _ = ctx;
    ElabError::of(
        Diagnostic::new(codes::STATEMENT_NOT_ALLOWED, loc, why.to_string())
            .with_data("place", Data::str(why)),
    )
}

/// LUS2043 for an `await` where no state of a machine stands (`lang.md`
/// 2.5): what the error says, why, and the code to write instead.
fn no_stop<'r>(loc: lus_diag::span::Loc, message: String, why: &str, fix: String) -> ElabError<'r> {
    ElabError::of(
        Diagnostic::new(codes::AWAIT_WHERE_NO_STATE_STANDS, loc, message)
            .with_data("why", Data::str(why))
            .with_data("fix", Data::str(fix)),
    )
}

/// LUS2043 for an `await` outside an async body: in the definition `name`,
/// which is no async function, or in none.
fn outside_async<'r>(
    ctx: &Ctx<'_, 'r>,
    loc: lus_diag::span::Loc,
    name: Option<&str>,
) -> ElabError<'r> {
    let _ = ctx;
    let (message, fix) = match name {
        Some(name) => (
            format!("`await` outside an async function: `{name}` is not `async`"),
            format!(
                "write `{name} = async function (...) -> T {{ ... }}`, or await in an async function that calls it"
            ),
        ),
        None => (
            "`await` outside an async function".to_string(),
            "await in the body of an async function".to_string(),
        ),
    };
    no_stop(
        loc,
        message,
        "an `await` stops the task, and only an async function has a state to stop in",
        fix,
    )
}

/// LUS2044 for what lives across an `await` and cannot be kept in a state
/// (`lang.md` 2.5).
fn not_kept<'r>(ctx: &Ctx<'_, 'r>, at: ExprId, why: String) -> ElabError<'r> {
    ElabError::of(
        Diagnostic::new(
            codes::NOT_KEPT_ACROSS_AN_AWAIT,
            ctx.expr_loc(at),
            why.clone(),
        )
        .with_data("reason", Data::str(&why)),
    )
}

/// What LUS2044 says of what the driver gives a step (`lang.md` 2.5).
const GIVEN_WHY: &str = "a step starts with the `Host`, the `Mask` and the thread the driver holds, at the trace it holds, so a state keeps none of them";

/// LUS2044 for what cannot live across an `await` (`lang.md` 2.5): what the
/// error says, why, and the code to write instead.
fn cannot_keep<'r>(
    ctx: &Ctx<'_, 'r>,
    at: ExprId,
    message: String,
    why: &str,
    fix: String,
) -> ElabError<'r> {
    ElabError::of(
        Diagnostic::new(codes::NOT_KEPT_ACROSS_AN_AWAIT, ctx.expr_loc(at), message)
            .with_data("why", Data::str(why))
            .with_data("fix", Data::str(fix)),
    )
}

/// A place no program reaches.
fn never<'r>(ctx: &Ctx<'_, 'r>, at: ExprId, what: &str) -> ElabError<'r> {
    ElabError::never_reached(ctx.expr_loc(at), what)
}

// ---- building trees ----------------------------------------------------------

/// A tree being built for parts of an async function, with the module's tree
/// to copy the program's nodes from. Every node the checker writes stands
/// where the async function is written, and the tree marks it as made; a
/// copy keeps the place of the node it copies, and is the program's.
struct Gen<'a> {
    out: AstBuilder,
    src: &'a Ast,
    interner: &'a lus_syntax::intern::Interner,
    span: Span,
    /// The plain tree only: each `await` of the program by its node, with
    /// its number, and each marker written with the number it stands for.
    plain: Option<(BTreeMap<ExprId, usize>, BTreeMap<ExprId, usize>)>,
    /// The `Expr::Core` terms written so far.
    cores: Vec<Core>,
    /// The name of the async function, which stands for a name that was not
    /// interned.
    fallback: Symbol,
    /// The `await`s of the source on a future, by their nodes: the call of an
    /// async function, or a local bound to one (`lang.md` 2.5).
    futures: BTreeSet<ExprId>,
    /// The plain tree only: each `loop` of the source that holds an
    /// `await`, by its node, with its number. Its copy is marked with
    /// [`LOOP_MARK`] and the number, where the checker notes the scope.
    plain_loops: BTreeMap<ExprId, usize>,
    /// The names a copy reads as fields of `arguments#`: the parameters, where a
    /// type of the frame names them (`lang.md` 4.11).
    through_args: BTreeSet<Symbol>,
}

/// Where a copy found an `await` it cannot write in that tree.
struct Misplaced(ExprId);

impl<'a> Gen<'a> {
    fn new(
        src: &'a Ast,
        interner: &'a lus_syntax::intern::Interner,
        span: Span,
        fallback: Symbol,
    ) -> Self {
        Gen {
            out: AstBuilder::new(src.file),
            src,
            interner,
            span,
            plain: None,
            cores: Vec::new(),
            fallback,
            futures: BTreeSet::new(),
            plain_loops: BTreeMap::new(),
            through_args: BTreeSet::new(),
        }
    }

    /// The symbol of a name the parser interned for the checker. The parser
    /// interned every name of `MACHINE_NAMES` and of `MachinePart::numbered`
    /// where `async` stands, and the names of the definitions; a missing one
    /// is a fault of the compiler, and the name of the function stands in,
    /// which the checker then refuses where it is read.
    fn sym(&self, text: &str) -> Symbol {
        self.interner.find(text).unwrap_or(self.fallback)
    }

    fn ident(&self, text: &str) -> Ident {
        Ident::new(self.sym(text), self.span)
    }

    fn expr(&mut self, expr: Expr) -> ExprId {
        self.out.add_made_expr(expr, self.span)
    }

    fn name(&mut self, text: &str) -> ExprId {
        let ident = self.ident(text);
        self.expr(Expr::Name(ident))
    }

    fn name_of(&mut self, sym: Symbol) -> ExprId {
        self.expr(Expr::Name(Ident::new(sym, self.span)))
    }

    /// `a.b.c`.
    fn path(&mut self, parts: &[&str]) -> ExprId {
        let mut at = self.name(parts.first().copied().unwrap_or("std"));
        for part in parts.iter().skip(1) {
            let field = self.ident(part);
            at = self.expr(Expr::Path { base: at, field });
        }
        at
    }

    fn field(&mut self, base: ExprId, text: &str) -> ExprId {
        let field = self.ident(text);
        self.expr(Expr::Path { base, field })
    }

    fn ctor(&mut self, text: &str) -> ExprId {
        let ident = self.ident(text);
        self.expr(Expr::Ctor(ident))
    }

    /// A number, as its digits are written.
    fn number(&mut self, digits: &str) -> ExprId {
        let digits = self.sym(digits);
        self.expr(Expr::Number(digits))
    }

    fn arg(&self, name: Option<&str>, value: ExprId) -> Arg {
        Arg {
            name: name.map(|text| self.ident(text)),
            value,
        }
    }

    fn call(&mut self, head: ExprId, args: &[Arg]) -> ExprId {
        let args = self.out.add_args(args);
        self.expr(Expr::Call { head, args })
    }

    fn tuple(&mut self, args: &[Arg]) -> ExprId {
        let args = self.out.add_args(args);
        self.expr(Expr::Tuple(args))
    }

    /// A tuple of erased entries, as what a state holds: by position where
    /// there are two or more, since such a tuple takes no entry by name,
    /// and by name where there is one, which a bare value would not make a
    /// tuple (`lang.md` 2.13). The entries are in the order of the type.
    fn held_tuple(&mut self, args: &[Arg]) -> ExprId {
        if args.len() < 2 {
            return self.tuple(args);
        }
        let list: Vec<Arg> = args.iter().map(|arg| Arg { name: None, ..*arg }).collect();
        self.tuple(&list)
    }

    fn block(&mut self, stmts: &[StmtId], tail: Option<ExprId>) -> ExprId {
        let stmts = self.out.add_stmt_list(stmts);
        self.expr(Expr::Block { stmts, tail })
    }

    fn marked(&mut self, mark: Mark, inner: ExprId) -> ExprId {
        self.expr(Expr::Marked { mark, inner })
    }

    fn core(&mut self, core: Core) -> ExprId {
        let number = u32::try_from(self.cores.len()).unwrap_or(u32::MAX);
        self.cores.push(core);
        self.expr(Expr::Core(number))
    }

    fn binder(&self, text: &str, ty: ExprId) -> Binder {
        Binder {
            name: self.ident(text),
            ty,
            default: None,
        }
    }

    fn binder_of(&self, sym: Symbol, ty: ExprId) -> Binder {
        Binder {
            name: Ident::new(sym, self.span),
            ty,
            default: None,
        }
    }

    fn tuple_type(&mut self, binders: &[Binder]) -> ExprId {
        let binders = self.out.add_binders(binders);
        self.expr(Expr::TupleType(binders))
    }

    /// A function type, or a function with a body.
    fn function(
        &mut self,
        params: &[Binder],
        result: Option<ExprId>,
        body: Option<ExprId>,
    ) -> ExprId {
        let params = self.out.add_binders(params);
        let id = self.out.add_function(FunctionData {
            label: None,
            params,
            variadic: None,
            result,
            body,
        });
        self.expr(Expr::Function(id))
    }

    /// A lambda over patterns, each by name or by position.
    fn lambda(&mut self, params: &[(Option<&str>, PatId)], body: ExprId) -> ExprId {
        let fields: Vec<FieldPat> = params
            .iter()
            .map(|(name, pat)| FieldPat {
                is_pub: false,
                name: name.map(|text| self.ident(text)),
                pat: *pat,
            })
            .collect();
        let params = self.out.add_field_pats(&fields);
        self.expr(Expr::Lambda { params, body })
    }

    fn type_def(
        &mut self,
        mark: Option<Mark>,
        params: &[Binder],
        ctors: &[(Symbol, Vec<Binder>)],
    ) -> ExprId {
        let params = self.out.add_binders(params);
        let decls: Vec<CtorDecl> = ctors
            .iter()
            .map(|(name, fields)| {
                let fields = self.out.add_binders(fields);
                CtorDecl {
                    is_pub: false,
                    name: Ident::new(*name, self.span),
                    fields,
                    ty: None,
                    span: self.span,
                }
            })
            .collect();
        let ctors = self.out.add_ctors(&decls);
        let id = self.out.add_type_def(TypeDefData {
            label: None,
            params,
            ctors,
        });
        let def = self.expr(Expr::TypeDef(id));
        match mark {
            Some(mark) => self.marked(mark, def),
            None => def,
        }
    }

    fn matching(&mut self, scrutinee: ExprId, branches: &[(PatId, ExprId)]) -> ExprId {
        let list: Vec<Branch> = branches
            .iter()
            .map(|(pat, body)| Branch {
                pat: *pat,
                body: *body,
            })
            .collect();
        let branches = self.out.add_branches(&list);
        self.expr(Expr::Match {
            scrutinee,
            branches,
        })
    }

    fn pat_name(&mut self, sym: Symbol) -> PatId {
        self.out
            .add_made_pat(Pat::Name(Ident::new(sym, self.span)), self.span)
    }

    fn pat_named(&mut self, text: &str) -> PatId {
        let sym = self.sym(text);
        self.pat_name(sym)
    }

    /// `.Name(field = pattern, ...)`, or `.Name` with no field.
    fn pat_ctor(&mut self, text: &str, fields: &[(Symbol, PatId)]) -> PatId {
        self.pat_ctor_with(text, fields, &BTreeSet::new())
    }

    /// The same, with each field of `erased` written `name = pattern`, after
    /// the others: an implicit field is never bound by its bare name, and
    /// is written after the fields that run (`lang.md` 2.6).
    fn pat_ctor_with(
        &mut self,
        text: &str,
        fields: &[(Symbol, PatId)],
        erased: &BTreeSet<Symbol>,
    ) -> PatId {
        let mut fields = fields.to_vec();
        fields.sort_by_key(|(name, _)| erased.contains(name));
        let list: Vec<FieldPat> = fields
            .iter()
            .map(|(name, pat)| FieldPat {
                is_pub: false,
                name: match erased.contains(name) {
                    true => Some(Ident::new(*name, self.span)),
                    false => self.field_label(*name, *pat),
                },
                pat: *pat,
            })
            .collect();
        let parens = !list.is_empty();
        let fields = self.out.add_field_pats(&list);
        let name = self.ident(text);
        self.out.add_made_pat(
            Pat::Ctor {
                name,
                fields,
                parens,
            },
            self.span,
        )
    }

    /// The label of a field of a pattern: none where the pattern is the bare
    /// name of the field, which binds it by that name (`lang.md` 2.6).
    fn field_label(&self, name: Symbol, pat: PatId) -> Option<Ident> {
        match *self.out.pat(pat) {
            Pat::Name(bound) if bound.sym == name => None,
            _ => Some(Ident::new(name, self.span)),
        }
    }

    /// `(field = pattern, ...)`, or `(pattern, ...)` by position.
    fn pat_tuple(&mut self, fields: &[(Option<Symbol>, PatId)]) -> PatId {
        let list: Vec<FieldPat> = fields
            .iter()
            .map(|(name, pat)| FieldPat {
                is_pub: false,
                name: name.and_then(|sym| self.field_label(sym, *pat)),
                pat: *pat,
            })
            .collect();
        let fields = self.out.add_field_pats(&list);
        self.out.add_made_pat(Pat::Tuple(fields), self.span)
    }

    fn let_stmt(
        &mut self,
        pat: PatId,
        ty: Option<ExprId>,
        value: ExprId,
        exits: Option<Range<Branch>>,
    ) -> StmtId {
        self.out.add_stmt(
            Stmt::Let {
                pat,
                ty,
                value,
                exits,
            },
            self.span,
        )
    }

    fn expr_stmt(&mut self, value: ExprId) -> StmtId {
        self.out.add_stmt(Stmt::Expr(value), self.span)
    }

    fn write(&mut self, target: ExprId, value: ExprId) -> StmtId {
        self.out.add_stmt(Stmt::Write { target, value }, self.span)
    }

    // ---- copies of the program's nodes ---------------------------------------

    /// A copy of an expression of the module's tree. In the plain tree each
    /// `await` that stands as a statement or a tail is written as the request
    /// bound to `want#k`, the marker, and the call that answers it; any other
    /// `await` is misplaced.
    fn copy_expr(&mut self, id: ExprId) -> Result<ExprId, Misplaced> {
        let span = self.src.expr_span(id);
        let expr = match *self.src.expr(id) {
            Expr::Name(name) if self.through_args.contains(&name.sym) => {
                let base = self.name("args#");
                let path = Expr::Path { base, field: name };
                return Ok(self.out.add_made_expr(path, span));
            }
            leaf @ (Expr::Error
            | Expr::Type
            | Expr::SelfFn
            | Expr::SelfType
            | Expr::Name(_)
            | Expr::Number(_)
            | Expr::Negative(_)
            | Expr::Str(_)
            | Expr::Hole
            | Expr::Given
            | Expr::Ctor(_)
            | Expr::Core(_)
            | Expr::Machine { .. }) => leaf,
            Expr::Marked { mark, inner } => Expr::Marked {
                mark,
                inner: self.copy_expr(inner)?,
            },
            Expr::Const(inner) => Expr::Const(self.copy_expr(inner)?),
            Expr::Deref(inner) => Expr::Deref(self.copy_expr(inner)?),
            Expr::AddressOf(inner) => Expr::AddressOf(self.copy_expr(inner)?),
            Expr::InFrame(inner) => Expr::InFrame(self.copy_expr(inner)?),
            Expr::Async(_) | Expr::Await(_) => return Err(Misplaced(id)),
            Expr::Path { base, field } => Expr::Path {
                base: self.copy_expr(base)?,
                field,
            },
            Expr::Index { base, index } => Expr::Index {
                base: self.copy_expr(base)?,
                index: self.copy_expr(index)?,
            },
            Expr::Call { head, args } => Expr::Call {
                head: self.copy_expr(head)?,
                args: self.copy_args(args)?,
            },
            Expr::Binary { op, lhs, rhs } => Expr::Binary {
                op,
                lhs: self.copy_expr(lhs)?,
                rhs: self.copy_expr(rhs)?,
            },
            Expr::TupleType(binders) => Expr::TupleType(self.copy_binders(binders)?),
            Expr::Tuple(args) => Expr::Tuple(self.copy_args(args)?),
            Expr::List(elems) => {
                let list: Vec<ExprId> = self.src.expr_list(elems).to_vec();
                let mut copied = Vec::with_capacity(list.len());
                for elem in list {
                    copied.push(self.copy_expr(elem)?);
                }
                Expr::List(self.out.add_expr_list(&copied))
            }
            Expr::Repeat { value, count } => Expr::Repeat {
                value: self.copy_expr(value)?,
                count: self.copy_expr(count)?,
            },
            Expr::Block { stmts, tail } => return self.copy_block(id, stmts, tail),
            Expr::TypeDef(data) => {
                let Some(data) = self.src.type_def(data).copied() else {
                    return Ok(self.out.add_expr(Expr::Error, span));
                };
                let params = self.copy_binders(data.params)?;
                let decls: Vec<CtorDecl> = self.src.ctors(data.ctors).to_vec();
                let mut ctors = Vec::with_capacity(decls.len());
                for decl in decls {
                    ctors.push(CtorDecl {
                        fields: self.copy_binders(decl.fields)?,
                        ty: self.copy_opt(decl.ty)?,
                        ..decl
                    });
                }
                let ctors = self.out.add_ctors(&ctors);
                Expr::TypeDef(self.out.add_type_def(TypeDefData {
                    params,
                    ctors,
                    ..data
                }))
            }
            Expr::Function(data) => {
                let Some(data) = self.src.function(data).copied() else {
                    return Ok(self.out.add_expr(Expr::Error, span));
                };
                let params = self.copy_binders(data.params)?;
                let result = self.copy_opt(data.result)?;
                let body = self.copy_opt(data.body)?;
                Expr::Function(self.out.add_function(FunctionData {
                    params,
                    result,
                    body,
                    ..data
                }))
            }
            Expr::Lambda { params, body } => Expr::Lambda {
                params: self.copy_field_pats(params)?,
                body: self.copy_expr(body)?,
            },
            Expr::Match {
                scrutinee,
                branches,
            } => Expr::Match {
                scrutinee: self.copy_expr(scrutinee)?,
                branches: self.copy_branches(branches)?,
            },
            Expr::Loop(data) => {
                let Some(data) = self.src.loop_data(data).copied() else {
                    return Ok(self.out.add_expr(Expr::Error, span));
                };
                let states: Vec<LoopState> = self.src.loop_states(data.states).to_vec();
                let mut copied = Vec::with_capacity(states.len());
                for state in states {
                    copied.push(LoopState {
                        name: state.name,
                        ty: self.copy_opt(state.ty)?,
                        start: self.copy_opt(state.start)?,
                    });
                }
                let states = self.out.add_loop_states(&copied);
                let body = self.copy_expr(data.body)?;
                let made = Expr::Loop(self.out.add_loop(LoopData {
                    states,
                    body,
                    ..data
                }));
                let made = self.out.add_expr(made, span);
                if let (Some(number), Some((_, marks))) =
                    (self.plain_loops.get(&id).copied(), self.plain.as_mut())
                {
                    marks.insert(made, LOOP_MARK + number);
                }
                return Ok(made);
            }
        };
        Ok(self.out.add_expr(expr, span))
    }

    fn copy_opt(&mut self, id: Option<ExprId>) -> Result<Option<ExprId>, Misplaced> {
        id.map(|id| self.copy_expr(id)).transpose()
    }

    /// A block. In the plain tree, an `await` that is the value of one of its
    /// statements or its tail is written as [`Gen::await_parts`] says.
    fn copy_block(
        &mut self,
        id: ExprId,
        stmts: Range<StmtId>,
        tail: Option<ExprId>,
    ) -> Result<ExprId, Misplaced> {
        let span = self.src.expr_span(id);
        let list: Vec<StmtId> = self.src.stmt_list(stmts).to_vec();
        let mut out = Vec::with_capacity(list.len());
        for stmt in list {
            if self.plain.is_some() {
                match *self.src.stmt(stmt) {
                    Stmt::Let {
                        pat,
                        ty,
                        value,
                        exits,
                    } if await_around(self.src, value).is_some() => {
                        let Some((node, around)) = await_around(self.src, value) else {
                            return Err(Misplaced(value));
                        };
                        let call = self.await_parts(node, &mut out)?;
                        let call = self.bound_reply(node, call, &mut out);
                        let call = self.around(call, &around)?;
                        let pat = self.copy_pat(pat)?;
                        let ty = self.copy_opt(ty)?;
                        let exits = exits.map(|exits| self.copy_branches(exits)).transpose()?;
                        let span = self.src.stmt_span(stmt);
                        out.push(self.out.add_stmt(
                            Stmt::Let {
                                pat,
                                ty,
                                value: call,
                                exits,
                            },
                            span,
                        ));
                        continue;
                    }
                    Stmt::Expr(value) if await_around(self.src, value).is_some() => {
                        let Some((node, around)) = await_around(self.src, value) else {
                            return Err(Misplaced(value));
                        };
                        let call = self.await_parts(node, &mut out)?;
                        let call = self.around_bound(node, call, &around, &mut out)?;
                        let span = self.src.stmt_span(stmt);
                        out.push(self.out.add_stmt(Stmt::Expr(call), span));
                        continue;
                    }
                    _ => {}
                }
            }
            out.push(self.copy_stmt(stmt)?);
        }
        let awaited = tail
            .filter(|_| self.plain.is_some())
            .and_then(|tail| await_around(self.src, tail));
        let tail = match (awaited, tail) {
            (Some((node, around)), _) => {
                let call = self.await_parts(node, &mut out)?;
                Some(self.around_bound(node, call, &around, &mut out)?)
            }
            (None, Some(tail)) => Some(self.copy_expr(tail)?),
            (None, None) => None,
        };
        let stmts = self.out.add_stmt_list(&out);
        Ok(self.out.add_expr(Expr::Block { stmts, tail }, span))
    }

    /// In the plain tree, the statement in front of an `e.await` and the call
    /// that stands for it: the marker, where the checker notes the scope, and
    /// `perform#(want = e).reply`. The reply's type names the request as
    /// written, so a `match` on it sees its constructors, as the step's does
    /// (`lang.md` 2.6).
    fn await_parts(&mut self, node: ExprId, out: &mut Vec<StmtId>) -> Result<ExprId, Misplaced> {
        let Expr::Await(request) = *self.src.expr(node) else {
            return Err(Misplaced(node));
        };
        let Some(at) = self
            .plain
            .as_ref()
            .and_then(|(numbers, _)| numbers.get(&node).copied())
        else {
            return Err(Misplaced(node));
        };
        let span = self.span;
        self.span = self.src.expr_span(node);
        // The marker holds nothing the checker reads: the request is read
        // where the call that answers it stands.
        let child = self.futures.contains(&node);
        let value = match child {
            true => self.copy_expr(request)?,
            false => self.request_value(at, request, out)?,
        };
        let nothing = self.expr(Expr::Type);
        let marker = self.expr(Expr::Await(nothing));
        if let Some((_, marks)) = self.plain.as_mut() {
            marks.insert(marker, at);
        }
        out.push(self.expr_stmt(marker));
        // A future is awaited by `child#(fut = e).value`, a request by
        // `perform#(want = e).reply`.
        let (callee, entry, field) = match child {
            true => (CHILD, "fut", "value"),
            false => (PERFORM, "want", "reply"),
        };
        let callee = self.name(callee);
        // A bare name of the entry's own name fills it by that name
        // (`lang.md` 2.13): a parameter `fut` is given as `fut`.
        let named = match *self.out.tree().expr(value) {
            Expr::Name(name) => self.interner.get(name.sym) != entry,
            _ => true,
        };
        let arg = self.arg(named.then_some(entry), value);
        let call = self.call(callee, &[arg]);
        let reply = self.field(call, field);
        self.span = span;
        Ok(reply)
    }

    /// In the plain tree, the reply bound to `reply#k` first, so that the
    /// program's pattern is matched on a variable, as the step matches it:
    /// the leaves of a race are then known by the request (`lang.md` 2.6).
    fn bound_reply(&mut self, node: ExprId, call: ExprId, out: &mut Vec<StmtId>) -> ExprId {
        let at = self
            .plain
            .as_ref()
            .and_then(|(numbers, _)| numbers.get(&node).copied())
            .unwrap_or(0);
        let reply = self.sym(&format!("reply#{at}"));
        let pat = self.pat_name(reply);
        let field = match self.futures.contains(&node) {
            true => self.sym("value"),
            false => self.sym("reply"),
        };
        let pat = self.pat_tuple(&[(Some(field), pat)]);
        // The call itself, without `.reply`: the tuple pattern takes the
        // reply apart from the tokens, which are found again.
        let call = match *self.out.tree().expr(call) {
            Expr::Path { base, .. } => base,
            _ => call,
        };
        out.push(self.let_stmt(pat, None, call, None));
        self.name_of(reply)
    }

    /// In the plain tree, the value of an `await` given what stands around it
    /// (`lang.md` 2.5): the fields read off it, and the `match` on it, its
    /// branches copied.
    fn around(&mut self, value: ExprId, around: &Around) -> Result<ExprId, Misplaced> {
        let mut value = value;
        for field in &around.fields {
            value = self.expr(Expr::Path {
                base: value,
                field: *field,
            });
        }
        match around.matched {
            Some(branches) => {
                let branches = self.copy_branches(branches)?;
                Ok(self.expr(Expr::Match {
                    scrutinee: value,
                    branches,
                }))
            }
            None => Ok(value),
        }
    }

    /// The same where the `await`'s value is not bound by the program: the
    /// call itself where nothing stands around it, and the reply bound first
    /// where something does, as [`Gen::bound_reply`] binds it.
    fn around_bound(
        &mut self,
        node: ExprId,
        call: ExprId,
        around: &Around,
        out: &mut Vec<StmtId>,
    ) -> Result<ExprId, Misplaced> {
        if around.fields.is_empty() && around.matched.is_none() {
            return Ok(call);
        }
        let reply = self.bound_reply(node, call, out);
        self.around(reply, around)
    }

    /// The request of the `await` numbered `at`, as the call that answers it
    /// takes it. A constructor written out is the request itself. A call
    /// that builds one is an action, whose result is a new value only its
    /// type speaks of (rule 6 of `lang.md` 1.3): it gives the request and an
    /// equation to the request it built, and the equation is taken apart
    /// here, so that the reply names what was asked (`lang.md` 2.6):
    ///
    /// ```text
    /// asked#k: (want: std.driver.Request, same: Eq(want, _)) = e;
    /// (want = want#k, same = same#k) = asked#k;
    /// .Reflexivity = same#k;
    /// ```
    fn request_value(
        &mut self,
        at: usize,
        request: ExprId,
        out: &mut Vec<StmtId>,
    ) -> Result<ExprId, Misplaced> {
        let built_by_a_call = match *self.src.expr(request) {
            Expr::Call { head, .. } => !matches!(self.src.expr(head), Expr::Ctor(_)),
            _ => false,
        };
        let value = self.copy_expr(request)?;
        if !built_by_a_call {
            return Ok(value);
        }
        let asked = self.sym(&format!("asked#{at}"));
        let want = self.sym(&format!("want#{at}"));
        let same = self.sym(&format!("same#{at}"));
        let request_type = self.request_type();
        let want_binder = self.binder("want", request_type);
        let eq = self.name("Equal");
        let want_name = self.name("want");
        let hole = self.expr(Expr::Hole);
        let args = [self.arg(None, want_name), self.arg(None, hole)];
        let eq = self.call(eq, &args);
        let same_binder = self.binder("same", eq);
        let ty = self.tuple_type(&[want_binder, same_binder]);
        let pat = self.pat_name(asked);
        out.push(self.let_stmt(pat, Some(ty), value, None));
        let want_pat = self.pat_name(want);
        let same_pat = self.pat_name(same);
        let want_label = self.sym("want");
        let same_label = self.sym("same");
        let pat = self.pat_tuple(&[(Some(want_label), want_pat), (Some(same_label), same_pat)]);
        let asked_name = self.name_of(asked);
        out.push(self.let_stmt(pat, None, asked_name, None));
        let refl = self.pat_ctor("Reflexivity", &[]);
        let same_name = self.name_of(same);
        out.push(self.let_stmt(refl, None, same_name, None));
        Ok(self.name_of(want))
    }

    /// `std.driver.Request`.
    fn request_type(&mut self) -> ExprId {
        self.path(&["std", "driver", "Request"])
    }

    fn copy_stmt(&mut self, id: StmtId) -> Result<StmtId, Misplaced> {
        let span = self.src.stmt_span(id);
        let stmt = match *self.src.stmt(id) {
            Stmt::Error => Stmt::Error,
            Stmt::Def {
                is_pub,
                name,
                ty,
                value,
            } => Stmt::Def {
                is_pub,
                name,
                ty: self.copy_opt(ty)?,
                value: self.copy_opt(value)?,
            },
            Stmt::Extern {
                is_pub,
                name,
                ty,
                symbol,
            } => Stmt::Extern {
                is_pub,
                name,
                ty: self.copy_expr(ty)?,
                symbol,
            },
            Stmt::Let {
                pat,
                ty,
                value,
                exits,
            } => Stmt::Let {
                pat: self.copy_pat(pat)?,
                ty: self.copy_opt(ty)?,
                value: self.copy_expr(value)?,
                exits: exits.map(|exits| self.copy_branches(exits)).transpose()?,
            },
            Stmt::Write { target, value } => Stmt::Write {
                target: self.copy_expr(target)?,
                value: self.copy_expr(value)?,
            },
            Stmt::Expr(value) => Stmt::Expr(self.copy_expr(value)?),
        };
        Ok(self.out.add_stmt(stmt, span))
    }

    fn copy_pat(&mut self, id: PatId) -> Result<PatId, Misplaced> {
        let span = self.src.pat_span(id);
        let pat = match *self.src.pat(id) {
            leaf @ (Pat::Error | Pat::Wildcard | Pat::Name(_)) => leaf,
            Pat::Ctor {
                name,
                fields,
                parens,
            } => Pat::Ctor {
                name,
                fields: self.copy_field_pats(fields)?,
                parens,
            },
            Pat::Tuple(fields) => Pat::Tuple(self.copy_field_pats(fields)?),
            Pat::As { pat, name } => Pat::As {
                pat: self.copy_pat(pat)?,
                name,
            },
            Pat::Or { left, right } => Pat::Or {
                left: self.copy_pat(left)?,
                right: self.copy_pat(right)?,
            },
        };
        Ok(self.out.add_pat(pat, span))
    }

    fn copy_args(&mut self, range: Range<Arg>) -> Result<Range<Arg>, Misplaced> {
        let list: Vec<Arg> = self.src.args(range).to_vec();
        let mut copied = Vec::with_capacity(list.len());
        for arg in list {
            copied.push(Arg {
                name: arg.name,
                value: self.copy_expr(arg.value)?,
            });
        }
        Ok(self.out.add_args(&copied))
    }

    fn copy_binders(&mut self, range: Range<Binder>) -> Result<Range<Binder>, Misplaced> {
        let list: Vec<Binder> = self.src.binders(range).to_vec();
        let mut copied = Vec::with_capacity(list.len());
        for binder in list {
            copied.push(Binder {
                name: binder.name,
                ty: self.copy_expr(binder.ty)?,
                default: self.copy_opt(binder.default)?,
            });
        }
        Ok(self.out.add_binders(&copied))
    }

    fn copy_branches(&mut self, range: Range<Branch>) -> Result<Range<Branch>, Misplaced> {
        let list: Vec<Branch> = self.src.branches(range).to_vec();
        let mut copied = Vec::with_capacity(list.len());
        for branch in list {
            copied.push(Branch {
                pat: self.copy_pat(branch.pat)?,
                body: self.copy_expr(branch.body)?,
            });
        }
        Ok(self.out.add_branches(&copied))
    }

    fn copy_field_pats(&mut self, range: Range<FieldPat>) -> Result<Range<FieldPat>, Misplaced> {
        let list: Vec<FieldPat> = self.src.field_pats(range).to_vec();
        let mut copied = Vec::with_capacity(list.len());
        for field in list {
            copied.push(FieldPat {
                pat: self.copy_pat(field.pat)?,
                ..field
            });
        }
        Ok(self.out.add_field_pats(&copied))
    }

    /// The tree, closed on the definitions given, kept for the run.
    fn finish<'s>(self, top: &[StmtId]) -> (&'s Ast, Vec<Core>) {
        let mut out = self.out;
        let top = out.add_stmt_list(top);
        // A tree the checker built lives as long as the run reads the core
        // made from it, whose origins point into it; the run ends with the
        // process, so it is never freed.
        let tree: &'s Ast = Box::leak(Box::new(out.finish(top)));
        (tree, self.cores)
    }
}

// ---- the plain function ------------------------------------------------------

/// The parts of the function an `async` node holds.
fn function_of<'r>(
    ctx: &Ctx<'_, 'r>,
    src: &Ast,
    function: ExprId,
) -> Elab<'r, (FunctionData, ExprId, ExprId)> {
    let inner = match *src.expr(function) {
        Expr::Async(inner) => inner,
        _ => return Err(never(ctx, function, "a part of no async function")),
    };
    let data = match *src.expr(inner) {
        Expr::Function(id) => src.function(id).copied(),
        _ => None,
    };
    let Some(data) = data else {
        return Err(not_here(
            ctx,
            ctx.expr_loc(function),
            "`async` stands before `function`",
        ));
    };
    let (Some(body), Some(result)) = (data.body, data.result) else {
        return Err(not_here(
            ctx,
            ctx.expr_loc(function),
            "an async function has a body and a result type",
        ));
    };
    Ok((data, body, result))
}

/// The `await`s of a body on a future (`lang.md` 2.5): of a call of an
/// async function of this module or of another, or of a function declared to
/// give a `Future`, of a local the body binds to such a call, and of a
/// parameter or a local whose written type is a `Future`. The checker tells
/// them apart from the `await`s of a request here, by what the source writes
/// and what the callees declare.
///
/// # Cost
///
/// One walk of the body, and for each call it meets a lookup among the items
/// of the module the callee is in.
///
/// # Called by
///
/// [`build_plain`], [`build_parts`].
fn future_awaits<'r>(
    ctx: &mut Ctx<'_, 'r>,
    src: &Ast,
    params: Range<Binder>,
    body: ExprId,
) -> BTreeSet<ExprId> {
    use lus_syntax::ast::NodeId;
    let mut bound: BTreeSet<Symbol> = src
        .binders(params)
        .iter()
        .filter(|binder| written_future(ctx, src, binder.ty))
        .map(|binder| binder.name.sym)
        .collect();
    let mut todo = vec![NodeId::Expr(body)];
    while let Some(node) = todo.pop() {
        if let NodeId::Stmt(id) = node
            && let Stmt::Let { pat, ty, value, .. } = *src.stmt(id)
            && let Pat::Name(name) = *src.pat(pat)
            && (gives_a_future(ctx, src, value)
                || ty.is_some_and(|ty| written_future(ctx, src, ty)))
        {
            bound.insert(name.sym);
        }
        src.children_into(node, &mut todo);
    }
    lus_syntax::ast::async_awaits(src, body)
        .into_iter()
        .filter(|node| match *src.expr(*node) {
            Expr::Await(inner) => {
                gives_a_future(ctx, src, inner)
                    || matches!(*src.expr(inner), Expr::Name(name) if bound.contains(&name.sym))
            }
            _ => false,
        })
        .collect()
}

/// Whether an expression is a call that gives a future: of an async
/// function, or of a function whose declared result is a `Future`, as a
/// helper that builds one is (`lang.md` 2.5).
fn gives_a_future<'r>(ctx: &mut Ctx<'_, 'r>, src: &Ast, expr: ExprId) -> bool {
    use lus_term::library::Known;
    if calls_an_async_function(ctx, src, expr) {
        return true;
    }
    let Expr::Call { head, .. } = *src.expr(expr) else {
        return false;
    };
    let Some(global) = crate::names::global_named(ctx, head) else {
        return false;
    };
    let cx = ctx.cx();
    let Some(future) = cx.signature().builtins().type_con(Known::DriverFuture) else {
        return false;
    };
    let Some(decl) = cx.signature().global(global) else {
        return false;
    };
    let Some(Term::Pi(_, result, _)) = cx.store().term(decl.ty) else {
        return false;
    };
    let head = match cx.store().term(result) {
        Some(Term::App(head, _)) => cx.store().term(head),
        other => other,
    };
    // A marked former is named by the global of its definition.
    match head {
        Some(Term::TypeCon(id, ..)) => id == future,
        Some(Term::Global(id, ..)) => {
            ctx.item_of_global(id)
                .and_then(|item| ctx.type_of_item(item))
                == Some(future)
        }
        _ => false,
    }
}

/// Whether a binder of this written type is a key of an async function: of
/// sort `Type`, of any class, or of type `constant T` (`lang.md` 2.15).
fn is_key(src: &Ast, ty: ExprId) -> bool {
    let prefix = crate::function::read_prefix(src, ty);
    if prefix.key.is_some() {
        return true;
    }
    match *src.expr(prefix.ty) {
        Expr::Marked { inner, .. } => matches!(src.expr(inner), Expr::Type),
        Expr::Type => true,
        _ => false,
    }
}

/// LUS2018 for a key of an async function after a binder that is not one:
/// the keys pick the machine, so no other parameter stands before them
/// (`lang.md` 2.5).
fn late_key<'r>(ctx: &Ctx<'_, 'r>, src: &Ast, binder: &Binder) -> ElabError<'r> {
    let name = ctx.text(binder.name.sym).to_string();
    ElabError::of(
        Diagnostic::new(
            codes::PREFIX_DOES_NOT_FIT,
            ctx.loc_of_span(src.expr_span(binder.ty)),
            format!("the key `{name}` of an async function stands after a parameter that is not one"),
        )
        .with_data(
            "why",
            Data::str("the keys of an async function are parameters of its machine, and the other parameters are its arguments, read at those keys"),
        )
        .with_data(
            "fix",
            Data::str(format!("move `{name}` before the parameters that are not keys")),
        ),
    )
}

/// Whether a written type is a `Future` of `driver.lus`, applied or not.
fn written_future<'r>(ctx: &Ctx<'_, 'r>, src: &Ast, ty: ExprId) -> bool {
    use lus_term::library::Known;
    let mut head = ty;
    loop {
        match *src.expr(head) {
            Expr::Marked { inner, .. } => head = inner,
            Expr::Call { head: called, .. } => {
                head = called;
                break;
            }
            _ => break,
        }
    }
    let future = ctx
        .cx()
        .signature()
        .builtins()
        .type_con(Known::DriverFuture);
    future.is_some() && crate::names::type_named(ctx, head) == future
}

/// Whether an expression is a call of an async function: its callee names a
/// definition that has a `#future` beside it.
fn calls_an_async_function<'r>(ctx: &mut Ctx<'_, 'r>, src: &Ast, expr: ExprId) -> bool {
    let Expr::Call { head, .. } = *src.expr(expr) else {
        return false;
    };
    // A name in scope, of this module or taken from another, or a path to
    // another module's.
    if let Some(global) = crate::names::global_named(ctx, head)
        && future_of(ctx, global).is_some()
    {
        return true;
    }
    let (module, name) = match *src.expr(head) {
        Expr::Name(name) => (ctx.module(), name.sym),
        Expr::Path { base, field } => match crate::names::module_of(ctx, base) {
            Ok(Some(module)) => (module, field.sym),
            _ => return false,
        },
        _ => return false,
    };
    let interner = &ctx.session().interner;
    let wanted = format!("{}{}", interner.get(name), MachinePart::Future.suffix());
    ctx.session()
        .items(module)
        .iter()
        .any(|item| interner.get(item.name.sym) == wanted)
}

/// The binders the driver gives a step: `thread`, `done`, `host` and
/// `root`, with the types `StepOf` gives them. A step takes no `Blocking`
/// (`lang.md` 4.11). The `Host` is at the trace
/// `done` (`lang.md` 4.2).
fn given_binders(tree: &mut Gen) -> Vec<Binder> {
    let thread = tree.path(&["std", "invariant", "ThreadId"]);
    let list = tree.name("List");
    let event = tree.path(&["std", "effects", "Event"]);
    let arg = tree.arg(None, event);
    let done_ty = tree.call(list, &[arg]);
    let host = tree.path(&["std", "effects", "Host"]);
    let done = tree.name("done");
    let arg = tree.arg(None, done);
    let host = tree.call(host, &[arg]);
    let root = mask_type(tree);
    vec![
        tree.binder(THREAD, thread),
        tree.binder("done", done_ty),
        tree.binder("host", host),
        tree.binder(ROOT, root),
    ]
}

/// What the driver gives a step, as a part after an `await` or of a loop
/// takes it: the thread, the trace `done` the step started at, what the
/// step did before the part, `ran#`, and the `Host` behind both, and the
/// mask. The part's result is the step's, at the same `done`, so a call of
/// it in tail position is the step's result as it is; `ran#` is found where
/// the part is called, as the trace of a state of a loop is (`lang.md` 4.2).
fn piece_given(tree: &mut Gen) -> Vec<Binder> {
    let thread = tree.path(&["std", "invariant", "ThreadId"]);
    let list = tree.name("List");
    let event = tree.path(&["std", "effects", "Event"]);
    let arg = tree.arg(None, event);
    let done_ty = tree.call(list, &[arg]);
    let list = tree.name("List");
    let event = tree.path(&["std", "effects", "Event"]);
    let arg = tree.arg(None, event);
    let ran_ty = tree.call(list, &[arg]);
    let append = tree.name("append");
    let ran = tree.name(RAN);
    let done = tree.name("done");
    let list = [tree.arg(None, ran), tree.arg(None, done)];
    let trace = tree.call(append, &list);
    let host = tree.path(&["std", "effects", "Host"]);
    let arg = tree.arg(None, trace);
    let host = tree.call(host, &[arg]);
    let root = mask_type(tree);
    vec![
        tree.binder(THREAD, thread),
        tree.binder("done", done_ty),
        tree.binder(RAN, ran_ty),
        tree.binder("host", host),
        tree.binder(ROOT, root),
    ]
}

/// What the step did before a part after an `await` or of a loop runs: its
/// binder of that name.
const RAN: &str = "ran#";

/// The mask of the thread as a state of a loop the step writes.
const MASK: &str = "mask#";

/// The fields the driver takes back from a step: `host` and `root`.
/// The `Host` is at what the step did in front of `done`, which a body
/// finds (`lang.md` 4.2).
fn given_fields(tree: &mut Gen) -> Vec<Binder> {
    let host = tree.path(&["std", "effects", "Host"]);
    let append = tree.name("append");
    let did = tree.expr(Expr::Hole);
    let done = tree.name("done");
    let args = [tree.arg(None, did), tree.arg(None, done)];
    let trace = tree.call(append, &args);
    let arg = tree.arg(None, trace);
    let host = tree.call(host, &[arg]);
    let root = mask_type(tree);
    vec![tree.binder("host", host), tree.binder("root", root)]
}

/// `std.invariant.Mask(thread, .Top)`.
fn mask_type(tree: &mut Gen) -> ExprId {
    let mask = tree.path(&["std", "invariant", "Mask"]);
    let thread = tree.name(THREAD);
    let top = tree.ctor("Top");
    let args = [tree.arg(None, thread), tree.arg(None, top)];
    tree.call(mask, &args)
}

/// The plain function: the body as the program wrote it, given the
/// parameters, a function that answers a request, one that awaits a future,
/// and what the driver gives a step. Its result is what it gives back to the
/// driver and the result of the body.
fn build_plain<'s, 'r>(
    ctx: &mut Ctx<'s, 'r>,
    function: ExprId,
    (src, root): (&'s Ast, ExprId),
    number: u32,
) -> Elab<'r, Built<'s>> {
    let (data, body, result) = function_of(ctx, src, root)?;
    let awaits = lus_syntax::ast::async_awaits(src, body);
    if awaits.len() > MACHINE_LIMIT {
        return Err(not_here(
            ctx,
            ctx.expr_loc(root),
            "an async function stops at 256 `await`s at most",
        ));
    }
    // An async function does not await itself, directly or through
    // another: checked first, wherever the `await` stands.
    if let Some((at, me, through)) = awaits_itself(src, function, body) {
        let interner = &ctx.session().interner;
        let me = interner.get(me);
        let through: Vec<String> = through
            .iter()
            .map(|sym| format!("`{}`", interner.get(*sym)))
            .collect();
        let message = match through.is_empty() {
            true => format!(
                "`{me}` awaits itself: its frame would hold a slot for its own frame, which has no size"
            ),
            false => format!(
                "`{me}` awaits itself, through {}: its frame would hold a slot for its own frame, which has no size",
                through.join(", ")
            ),
        };
        return Err(no_stop(
            ctx.expr_loc(at),
            message,
            "the frame of an async function holds a slot for each callee it awaits, and the checker never boxes a frame to make room",
            "write the recursion as a loop over an explicit stack of the work left: `loop (stack: ArrayList(Work) = ..., ...) { ... }`".to_string(),
        ));
    }
    // Every `await` stands where a state can: checked once, here.
    if let Some(at) = misplaced_await(src, body) {
        return Err(misplaced(ctx, at));
    }
    // The step writes the code after a loop that holds an `await` at each
    // exit of the loop, where the loop's names are bound.
    if let Some((looped, name)) = loop_name_after(src, body) {
        let text = ctx.session().interner.get(name.sym).to_string();
        return Err(ElabError::of(
            Diagnostic::new(
                codes::NOT_KEPT_ACROSS_AN_AWAIT,
                ctx.loc_of_span(name.span),
                format!("the code after the loop at line {} names `{text}`, which the loop binds", crate::hypotheses::line_of(ctx, ctx.loc_of_span(src.expr_span(looped)))),
            )
            .with_data(
                "why",
                Data::str("the step writes the code after a loop that holds an `await` at each exit of the loop, where the names the loop binds stand for the loop's values"),
            )
            .with_data(
                "fix",
                Data::str(format!("give the `{text}` of the loop another name")),
            ),
        ));
    }
    let fallback = item_sym(ctx, function)
        .ok_or_else(|| never(ctx, function, "an async function with no name"))?;
    let futures = future_awaits(ctx, src, data.params, body);
    let interner = &ctx.session().interner;
    let mut tree = Gen::new(src, interner, src.expr_span(root), fallback);
    tree.futures = futures;
    let numbers = awaits
        .iter()
        .enumerate()
        .map(|(at, node)| (*node, at))
        .collect();
    tree.plain = Some((numbers, BTreeMap::new()));
    tree.plain_loops = lus_syntax::ast::async_loops(src, body)
        .into_iter()
        .enumerate()
        .map(|(at, node)| (node, at))
        .collect();
    let made = plain_function(&mut tree, &data, body, result);
    let value = match made {
        Ok(value) => value,
        Err(Misplaced(at)) => return Err(misplaced(ctx, at)),
    };
    let marks = tree
        .plain
        .take()
        .map(|(_, marks)| marks)
        .unwrap_or_default();
    let (tree, cores) = tree.finish(&[]);
    let mut defs = BTreeMap::new();
    defs.insert(Part::Of(MachinePart::Plain), (None, value));
    Ok(Built {
        tree,
        number,
        defs,
        cores,
        marks,
    })
}

/// The value of the plain function.
fn plain_function(
    tree: &mut Gen,
    data: &FunctionData,
    body: ExprId,
    result: ExprId,
) -> Result<ExprId, Misplaced> {
    let mut params = copy_params(tree, data)?;
    let perform = perform_type(tree);
    params.push(tree.binder(PERFORM, perform));
    let child = child_type(tree);
    params.push(tree.binder(CHILD, child));
    params.extend(given_binders(tree));
    let mut fields = given_fields(tree);
    let result_ty = result;
    let value = tree.copy_expr(result)?;
    fields.push(tree.binder("result", value));
    let result = tree.tuple_type(&fields);
    // The body becomes the value of a binding, where a block of a tail
    // alone is that tail, as the parser reads one: a loop there gives its
    // tokens back to the binding.
    // A body that is an `await` alone stays a block, where the `await` stands
    // at its end (`lang.md` 2.5).
    let body = match *tree.src.expr(body) {
        Expr::Block {
            stmts,
            tail: Some(tail),
        } if tree.src.stmt_list(stmts).is_empty() && await_around(tree.src, tail).is_none() => tail,
        _ => body,
    };
    let body = tree.copy_expr(body)?;
    let kept = tree.sym("result#");
    let pat = tree.pat_name(kept);
    let ty = tree.copy_expr(result_ty)?;
    let bound = tree.let_stmt(pat, Some(ty), body, None);
    let named = tree.name_of(kept);
    let arg = tree.arg(Some("result"), named);
    let tail = tree.tuple(&[arg]);
    let body = tree.block(&[bound], Some(tail));
    Ok(tree.function(&params, Some(result), Some(body)))
}

/// The parameters of the program's function, copied.
fn copy_params(tree: &mut Gen, data: &FunctionData) -> Result<Vec<Binder>, Misplaced> {
    let list: Vec<Binder> = tree.src.binders(data.params).to_vec();
    let mut out = Vec::with_capacity(list.len());
    for binder in list {
        out.push(Binder {
            name: binder.name,
            ty: tree.copy_expr(binder.ty)?,
            default: tree.copy_opt(binder.default)?,
        });
    }
    Ok(out)
}

/// The type of the function that answers a request in the plain function:
/// what `submit` of a driver does, seen from the task (`std.driver`).
/// The type of `child#`, which the plain function is given to await a
/// future: the machine, the arguments and the future, and what the driver
/// gives a step; it gives back the driver's, and the result at those
/// arguments (`lang.md` 2.5). The machine is erased: the plain function is
/// checked, and its call only says which machine and which arguments.
///
/// ```text
/// function (F: ghost std.driver.Machine, args: ghost F.Arguments,
///     fut: std.driver.Future(F, args), thread, done, host, root, may)
///     -> (host, root, may, value: F.Output(args))
/// ```
fn child_type(tree: &mut Gen) -> ExprId {
    let mut params = given_binders(tree);
    let machine = tree.path(&["std", "driver", "Machine"]);
    let machine = tree.marked(Mark::Zero, machine);
    let f = tree.name("F");
    let args_ty = tree.field(f, "Arguments");
    let args_ty = tree.marked(Mark::Zero, args_ty);
    let future = tree.path(&["std", "driver", "Future"]);
    let f = tree.name("F");
    let args = tree.name("arguments");
    let list = [tree.arg(None, f), tree.arg(None, args)];
    let future = tree.call(future, &list);
    params.insert(0, tree.binder("fut", future));
    params.insert(0, tree.binder("arguments", args_ty));
    params.insert(0, tree.binder("F", machine));
    let mut fields = given_fields(tree);
    let f = tree.name("F");
    let output = tree.field(f, "Output");
    let args = tree.name("arguments");
    let arg = tree.arg(None, args);
    let value = tree.call(output, &[arg]);
    fields.push(tree.binder("value", value));
    let result = tree.tuple_type(&fields);
    tree.function(&params, Some(result), None)
}

fn perform_type(tree: &mut Gen) -> ExprId {
    let mut params = given_binders(tree);
    let want = tree.request_type();
    params.insert(1, tree.binder("want", want));
    let mut fields = given_fields(tree);
    let reply = tree.path(&["std", "driver", "Reply"]);
    let want = tree.name("want");
    let arg = tree.arg(None, want);
    let reply = tree.call(reply, &[arg]);
    fields.push(tree.binder("reply", reply));
    let result = tree.tuple_type(&fields);
    tree.function(&params, Some(result), None)
}

/// The first `await` of the body of the async function `function` on a
/// call of itself: of `self`, or of a definition of the module whose async
/// body awaits, in turn, a call that comes back to this one.
///
/// # Cost
///
/// One walk of the body for its `await`s, and one walk of the body of each
/// async definition of the module that a call reaches, each at most once:
/// linear in the async bodies of the module.
///
/// # Called by
///
/// [`build_plain`].
fn awaits_itself(
    src: &Ast,
    function: ExprId,
    body: ExprId,
) -> Option<(ExprId, Symbol, Vec<Symbol>)> {
    let me = src
        .stmt_list(src.top)
        .iter()
        .find_map(|stmt| match *src.stmt(*stmt) {
            Stmt::Def {
                name,
                value: Some(value),
                ..
            } if value == function => Some(name.sym),
            _ => None,
        })?;
    let mut seen = BTreeSet::new();
    lus_syntax::ast::async_awaits(src, body)
        .into_iter()
        .find_map(|node| {
            let callee = awaited_callee(src, node)?;
            let mut through = Vec::new();
            reaches(src, callee, me, &mut seen, &mut through).then_some((node, me, through))
        })
}

/// The callee of an `await` on a call: `None` for `self`, which is the
/// function itself, and the name it calls otherwise.
fn awaited_callee(src: &Ast, node: ExprId) -> Option<Option<Symbol>> {
    let Expr::Await(inner) = *src.expr(node) else {
        return None;
    };
    let Expr::Call { head, .. } = *src.expr(inner) else {
        return None;
    };
    match *src.expr(head) {
        Expr::SelfFn => Some(None),
        Expr::Name(name) => Some(Some(name.sym)),
        _ => None,
    }
}

/// Whether a call of `callee`, from the body of `me`, comes back to `me`:
/// it is `self` or `me`, or the async body of `callee` awaits a call that
/// does. `seen` holds the definitions read already; `through` gets the ones
/// between, in the order the calls reach them.
fn reaches(
    src: &Ast,
    callee: Option<Symbol>,
    me: Symbol,
    seen: &mut BTreeSet<Symbol>,
    through: &mut Vec<Symbol>,
) -> bool {
    let Some(callee) = callee else {
        return true;
    };
    if callee == me {
        return true;
    }
    if !seen.insert(callee) {
        return false;
    }
    let body = src
        .stmt_list(src.top)
        .iter()
        .find_map(|stmt| match *src.stmt(*stmt) {
            Stmt::Def {
                name,
                value: Some(value),
                ..
            } if name.sym == callee => match *src.expr(value) {
                Expr::Async(inner) => match *src.expr(inner) {
                    Expr::Function(id) => src.function(id).and_then(|data| data.body),
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        });
    let Some(body) = body else {
        return false;
    };
    through.push(callee);
    let found =
        lus_syntax::ast::async_awaits(src, body)
            .into_iter()
            .any(|node| match awaited_callee(src, node) {
                // `self` there is that function, which was read already.
                Some(None) => false,
                Some(Some(next)) => reaches(src, Some(next), me, seen, through),
                None => false,
            });
    if !found {
        through.pop();
    }
    found
}

/// Why an `await` stands where no state of the machine can (`lang.md` 2.5).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Misplace {
    /// Inside an expression: what is evaluated before it has no name to be
    /// kept by.
    Expression,
    /// In a lambda or a local function, which has no state of its own.
    Lambda,
    /// In the start value of a loop's state, before any turn.
    LoopStart,
}

/// What stands around the `await` at `at`, nearest first, read off the path
/// from the top of the module to it.
fn misplace_of(src: &Ast, at: ExprId) -> Misplace {
    use lus_syntax::ast::NodeId;
    fn path_to(src: &Ast, node: NodeId, at: ExprId, path: &mut Vec<NodeId>) -> bool {
        path.push(node);
        if node == NodeId::Expr(at) {
            return true;
        }
        for child in src.children(node) {
            if path_to(src, child, at, path) {
                return true;
            }
        }
        path.pop();
        false
    }
    let mut path = Vec::new();
    let found = src
        .stmt_list(src.top)
        .iter()
        .any(|stmt| path_to(src, NodeId::Stmt(*stmt), at, &mut path));
    if !found {
        return Misplace::Expression;
    }
    // The function an `async` stands before is the body's own.
    let own = path.iter().rev().find_map(|node| match node {
        NodeId::Expr(id) => match *src.expr(*id) {
            Expr::Async(inner) => Some(inner),
            _ => None,
        },
        _ => None,
    });
    for (place, node) in path.iter().enumerate().rev().skip(1) {
        let NodeId::Expr(id) = *node else {
            continue;
        };
        match *src.expr(id) {
            Expr::Async(_) => break,
            Expr::Lambda { .. } => return Misplace::Lambda,
            Expr::Function(_) if Some(id) != own => return Misplace::Lambda,
            // The states of a loop are its children before its body: an
            // `await` under one stands in its start value.
            Expr::Loop(_) if matches!(path.get(place + 1), Some(NodeId::State(_))) => {
                return Misplace::LoopStart;
            }
            _ => {}
        }
    }
    Misplace::Expression
}

/// LUS2043 for an `await` where no state of the machine can stand, with the
/// cause read off where it stands (`lang.md` 2.5).
fn misplaced<'r>(ctx: &Ctx<'_, 'r>, at: ExprId) -> ElabError<'r> {
    let cause = ctx
        .module_ast()
        .map_or(Misplace::Expression, |src| misplace_of(src, at));
    let (message, why, fix) = match cause {
        Misplace::Expression => (
            "`await` inside an expression: the task stops here, and what is evaluated before it would be kept with no name",
            "an `await` stands where its value is bound at once: a binding, a statement, the end of a block, the scrutinee of a `match`, the base of a field",
            "bind it first: `x = e.await;` in front of the statement, and read `x` where the `await` stood",
        ),
        Misplace::Lambda => (
            "`await` inside a lambda: a lambda is a code address with no state of its own, so it cannot stop",
            "only the body of an async function has a state to stop in",
            "await before the lambda and pass the value in: `x = e.await;`, then `function (...) { ... x ... }`",
        ),
        Misplace::LoopStart => (
            "`await` in the start value of a loop's state: the loop has not begun, so no turn of it can stop",
            "a stop inside a loop resumes a turn, and the start values come before the first",
            "bind it before the loop: `first = e.await; loop (x: T = first) { ... }`",
        ),
    };
    no_stop(ctx.expr_loc(at), message.to_string(), why, fix.to_string())
}

// ---- the other parts -----------------------------------------------------------

/// How the value of an `await` is taken.
#[derive(Clone, Copy)]
enum Binding {
    /// `pat [: ty] = e.await [else { ... }];`
    Let(PatId, Option<ExprId>, Option<Range<Branch>>),
    /// `e.await;`
    Expr,
    /// `e.await` at the end of a block: its value is the block's.
    Tail,
}

/// What the value of an `await` goes through before it is bound
/// (`lang.md` 2.5): the fields of a projection chain it is the base of,
/// `e.await.a.b`, and a `match` it is the scrutinee of. Nothing is evaluated
/// before the `await` in either, so the state keeps nothing with no name.
#[derive(Clone, Default)]
struct Around {
    /// The fields read off the value, innermost first.
    fields: Vec<Ident>,
    /// The branches of the `match` on it.
    matched: Option<Range<Branch>>,
}

/// The `await` a value is, with what stands around it: the `await` itself,
/// the base of a projection chain, or either as the scrutinee of a `match`
/// (`lang.md` 2.5). `None` for any other value, and for an `await` whose
/// operand holds another.
fn await_around(src: &Ast, value: ExprId) -> Option<(ExprId, Around)> {
    use lus_syntax::ast::NodeId;
    let (chain, matched) = match *src.expr(value) {
        Expr::Match {
            scrutinee,
            branches,
        } => (scrutinee, Some(branches)),
        _ => (value, None),
    };
    let mut fields = Vec::new();
    let mut at = chain;
    loop {
        match *src.expr(at) {
            Expr::Path { base, field } => {
                fields.push(field);
                at = base;
            }
            Expr::Await(operand) if first_await(src, NodeId::Expr(operand)).is_none() => {
                fields.reverse();
                return Some((at, Around { fields, matched }));
            }
            _ => return None,
        }
    }
}

/// Where the value of a block goes once it is made: the statements after a
/// `match` that holds an `await`, with the binding of the `match`'s value.
#[derive(Clone)]
struct Frame {
    /// The pattern of the binding the `match` is the value of, or none for a
    /// `match` that is a statement of its own.
    bind: Option<(PatId, Option<ExprId>)>,
    stmts: Vec<StmtId>,
    tail: Option<ExprId>,
    /// For the body of a `loop` that holds an `await`: the loop, and where
    /// the code being written stands from it. A value that reaches it leaves
    /// the loop; a `self(...)` that reaches it is the loop again, from those
    /// values.
    looped: Option<(ExprId, Within)>,
}

/// Where the code being written stands from a loop that holds an `await`.
#[derive(Clone, Copy)]
enum Within {
    /// In its body, written as a loop where this code is, and in no loop
    /// written inside it: a `self(...)` there is the loop's own.
    Inside(Ident),
    /// In a loop written inside its body, whose exit ran into code after
    /// it: the loop is reached by its label (`lang.md` 2.14).
    Around(Ident),
    /// After a stop in a turn of it, where no loop is written: the next
    /// turn is a call of the function of the loop of that number,
    /// `name#loopN`, and an exit is the code after the loop.
    Called(usize),
}

impl Within {
    /// The same loop, seen from a loop written inside its body.
    fn around(self) -> Within {
        match self {
            Within::Inside(label) | Within::Around(label) => Within::Around(label),
            Within::Called(number) => Within::Called(number),
        }
    }
}

/// Whether code under these frames stands in a loop written where it is:
/// there a turn goes on in that loop, and the code after an `await` and a
/// loop inside it are written in place. Elsewhere each is a call of its part
/// (`lang.md` 2.5).
fn in_place(rest: &[Frame]) -> bool {
    rest.iter().any(|frame| {
        matches!(
            frame.looped,
            Some((_, Within::Inside(_) | Within::Around(_)))
        )
    })
}

/// What runs after an `await`: its binding, the rest of its block, and the
/// frames outside.
#[derive(Clone)]
struct Cont {
    binding: Binding,
    around: Around,
    stmts: Vec<StmtId>,
    tail: Option<ExprId>,
    rest: Rc<Vec<Frame>>,
}

/// A value at the end of a block: one of the program, or one the checker
/// wrote.
#[derive(Clone, Copy)]
enum Val {
    Source(ExprId),
    Made(ExprId),
}

/// How a statement holds an `await`.
enum Shape {
    /// It holds none.
    Plain,
    /// It is an `await` bound or dropped, with what stands around it.
    Await(ExprId, Binding, Around),
    /// It is a `match` with an `await` in a branch.
    Match(Option<(PatId, Option<ExprId>)>, ExprId, Range<Branch>),
    /// It is a block with an `await` in it.
    Block(Option<(PatId, Option<ExprId>)>, ExprId),
    /// It is a `loop` with an `await` in its body, bound or dropped.
    Loop(Option<(PatId, Option<ExprId>)>, ExprId),
    /// It holds one where no state can stand.
    Misplaced(ExprId),
}

/// One field of a state of the frame.
#[derive(Clone)]
struct Field {
    level: u32,
    /// The name of the field: `f#i`.
    field: Symbol,
    /// The name the program reads it by, where it reads it by one.
    user: Option<Symbol>,
    how: How,
    /// Its type, under as many binders as its level.
    ty: TermId,
}

/// The definition of a kept local bound to a value, kept erased beside it:
/// `field: ghost Equal(of, value)` (`lang.md` 2.5).
#[derive(Clone, Copy)]
struct Equation {
    /// The level of the local.
    level: u32,
    /// The field that keeps the local.
    of: Symbol,
    /// The field of the equation: `f#i` from `MACHINE_LIMIT / 2`.
    field: Symbol,
    /// Its value, under as many binders as its level.
    value: TermId,
}

/// How a field is held in the frame.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum How {
    /// As the local is held, in the program or a token.
    Kept(Held),
    /// Erased.
    Erased,
    /// A fact of numbers, of a type of class `ghost`, erased by its class.
    Fact,
    /// A local with an address whose cell is the frame's `l#k`: the state
    /// keeps what the cell holds erased, with `Filled` of it, and the access
    /// to the cell is among the tokens of the slots (`lang.md` 2.10, 4.11).
    Frame(usize),
    /// Erased, a local whose definition computes nothing from what the
    /// state holds in the program: the step binds it again to its
    /// definition where it resumes, and the equation the state keeps says
    /// that it is the value the field names (`lang.md` 2.5).
    Linked,
}

/// What a state of the frame keeps, and the request it waits on.
#[derive(Clone)]
struct Stop {
    seen: Rc<Seen>,
    fields: Vec<Field>,
    /// The definition of each kept local bound to a value, as an equation
    /// the state keeps erased.
    eqs: Vec<Equation>,
    /// The request, a term under `want_level` binders; the machine, for an
    /// `await` on a future; none where the step enters a loop.
    want: Option<TermId>,
    want_level: u32,
    /// For an `await` on a future: the machine awaited, a term under as
    /// many binders as it says.
    child: Option<(TermId, u32)>,
    /// For an `await` on a future, where the state can name them: the
    /// child's arguments, a term under as many binders as it says. The state
    /// keeps erased what they name, and `fg#k`, the equation of `fa#k` to
    /// them, so the child's result is at the parent's values where it
    /// resumes (`lang.md` 4.11).
    args: Option<ChildArgs>,
    /// Each local the lowering bound for itself that a kept type names, by
    /// its level, with the level of the name the program bound to it, which
    /// the state keeps in its place: `reply#0` read as `first` where the
    /// program wrote `first = reply#0`.
    aliased: BTreeMap<u32, u32>,
    /// The facts the stop keeps that name the address of a cell in the
    /// frame, which only `SlotAccess` can state: a state is over the
    /// arguments, and names no frame (`lang.md` 4.11). Each is named
    /// `kf#i`.
    kids_facts: Vec<Field>,
    /// The names the program gave the address of each cell of an `alloca`
    /// in the frame, by their level, with the cell's number: the step binds
    /// them to that address again where it resumes.
    frame_addresses: Vec<(u32, Symbol, usize)>,
    /// Whether the stop awaits a request whose operation the code does not
    /// show: the state keeps its kind in the program, `fk#k`, its operation
    /// and its bound erased by that kind, `fo#k` and `fb#k`, and `fq#k`, the
    /// equation of the request to them (`lang.md` 2.5).
    unseen: bool,
    /// The erased locals the stop reaches by their definitions, with no
    /// field (see [`Defined`]).
    defined: Vec<Defined>,
    /// Whether the child's arguments hold a type and `args` names them:
    /// the state keeps no `fa#k` and no `fg#k`, and every part reads them
    /// as that term (`lang.md` 2.5, 4.11).
    args_defined: bool,
}

/// An erased local whose type holds a type, and whose definition reads only
/// the keys, the arguments and what the state keeps, or a parameter whose
/// type holds a type: the state holds no field of it, and the step binds it
/// again to its definition, or to its argument, where it resumes. A field
/// that holds a type would put the state above the lowest level, where a
/// driver keeps it (`lang.md` 1.4, 2.5, 4.11).
#[derive(Clone, Copy)]
struct Defined {
    /// The level of the local.
    level: u32,
    /// The name the code after the stop reads it by, where one reaches it.
    user: Option<Symbol>,
    /// Its definition, under as many binders as its level; none for a
    /// parameter, which is read through the arguments.
    value: Option<TermId>,
}

/// The arguments of the child of an `await` on a future, as the state names
/// them.
#[derive(Clone)]
struct ChildArgs {
    /// The term, under `level` binders of the plain function.
    term: TermId,
    level: u32,
    /// Each local the term names that the state reaches by another, a name
    /// the program bound to it, by their levels.
    through: BTreeMap<u32, u32>,
}

/// The fields of the state of the `await` numbered `at` that its
/// constructor does not take by a bare name: the tokens it keeps, what it
/// keeps erased, the equations of its definitions, and, for an `await` on a
/// future, the child's arguments and state, which come after them in the type
/// (`lang.md` 2.3).
fn erased_fields(tree: &Gen, at: usize, stop: &Stop) -> BTreeSet<Symbol> {
    let mut out: BTreeSet<Symbol> = stop
        .fields
        .iter()
        .filter(|field| !matches!(field.how, How::Kept(Held::Once | Held::Many)))
        .map(|field| field.field)
        .collect();
    out.extend(stop.eqs.iter().map(|eq| eq.field));
    for field in &stop.fields {
        if let How::Frame(_) = field.how {
            out.insert(tree.sym(&format!("f{}", tree.interner.get(field.field))));
        }
    }
    if stop.child.is_some() {
        if !stop.args_defined {
            out.insert(tree.sym(&format!("fa#{at}")));
        }
        out.insert(tree.sym(&format!("fs#{at}")));
        out.insert(tree.sym(&format!("fw#{at}")));
    }
    if stop.args.is_some() && !stop.args_defined {
        out.insert(tree.sym(&format!("fg#{at}")));
    }
    if stop.unseen {
        for part in ["fo", "fb", "fq"] {
            out.insert(tree.sym(&format!("{part}#{at}")));
        }
    }
    out
}

/// The address of the record of slots, as `name#start` and `name#Kids`
/// bind it: no parameter of the program can be named so, and their frame
/// patterns bind the parameters by name (`lang.md` 2.5).
const SLOTS: &str = "at#";

/// The address of the record of slots where a part after an `await` or of
/// a loop writes the type of the tokens of its slots, beside `at#`, the
/// address of the frame.
const SLOTS_IN_PART: &str = "slots#";

/// The state a stop writes, bound once where it holds what is used once.
const WRITTEN: &str = "written#";

/// The names a loop binds: in its patterns, its states and the states of
/// the loops in it, and the parameters of its functions.
fn bound_in(src: &Ast, looped: ExprId) -> BTreeSet<Symbol> {
    use lus_syntax::ast::NodeId;
    let mut out = BTreeSet::new();
    let mut todo = vec![NodeId::Expr(looped)];
    while let Some(node) = todo.pop() {
        match node {
            NodeId::Pat(pat) => match *src.pat(pat) {
                Pat::Name(name) | Pat::As { name, .. } => {
                    out.insert(name.sym);
                }
                _ => {}
            },
            NodeId::Expr(expr) => {
                if let Expr::Loop(id) = *src.expr(expr)
                    && let Some(data) = src.loop_data(id)
                {
                    for state in src.loop_states(data.states) {
                        out.insert(state.name.sym);
                    }
                }
            }
            NodeId::Binder(binder) => {
                if let Some(binder) = src.binder(binder) {
                    out.insert(binder.name.sym);
                }
            }
            _ => {}
        }
        src.children_into(node, &mut todo);
    }
    out
}

/// The building of the parts other than the plain function.
struct Lowering<'g, 'a, 'c, 's, 'r> {
    tree: &'g mut Gen<'a>,
    ctx: &'c mut Ctx<'s, 'r>,
    /// The number of each `await` of the program, by its node.
    numbers: BTreeMap<ExprId, usize>,
    /// What the plain function showed at each `await`, zonked.
    seen: BTreeMap<usize, Rc<Seen>>,
    /// What runs after each `await` reached so far, what its state keeps, and
    /// its node.
    conts: BTreeMap<usize, (Cont, Stop, ExprId)>,
    /// The `await`s reached whose resumption is not written yet.
    waiting: Vec<usize>,
    /// The keys of the function, its leading binders of sort `Type` and of
    /// type `constant T`, as written: parameters of the machine, which each part
    /// takes first, and not fields of its arguments (`lang.md` 2.5). They
    /// are the first binders of the plain function.
    keys: Vec<Binder>,
    /// For each key, whether its type is of class `ghost`.
    keys_erased: Vec<bool>,
    /// The other parameters of the function, and their levels in the plain
    /// function, the binders after the keys.
    params: Vec<Symbol>,
    param_levels: Vec<u32>,
    /// The type of each parameter, as the plain function declares it, under
    /// the binders before it: what is known of one where no `await` saw it.
    param_types: Vec<Option<TermId>>,
    /// For each parameter, whether its type is of class `ghost`, read off
    /// [`Lowering::param_types`] where it names no binder before it.
    params_erased: Vec<bool>,
    /// For each parameter, whether its type is of class `ghost`, so that a
    /// binding of it is erased with no mark.
    params_zero: Vec<bool>,
    /// For each parameter, whether its type holds a type: the state reads
    /// it through the arguments, and holds no field of it (see
    /// [`Lowering::param_defined`]).
    params_defined: Vec<bool>,
    /// The parameters [`Lowering::param_defined`] says that no binding of
    /// the body hides: the code of the step and of its parts reads each as
    /// its argument, `arguments#.p`, where the program names it, as the
    /// types of `.Start` do, and binds no local of it.
    through_defined: BTreeSet<Symbol>,
    /// Whether a field of the frame is used once, which the state is then.
    frame_runs_once: bool,
    /// The numbers of the `await`s on a future: the machine has a slot for
    /// each, and its step reads the state through the equation of its read.
    futures: BTreeSet<usize>,
    /// The names of the parts, once the parts are written.
    names: Option<PartNames>,
    /// The `await` whose child is being stepped, and the name its arguments
    /// are read by there: `a#k` where it starts, `ra#k` where it resumes.
    child_args: Option<(usize, String)>,
    /// The number of each `loop` of the source that holds an `await`, by its
    /// node: the part `name#loopN` runs it.
    loops: BTreeMap<ExprId, usize>,
    /// What the plain function showed where each of those loops starts,
    /// zonked, by its number.
    entries: BTreeMap<usize, Rc<Seen>>,
    /// Each loop whose part is called so far: the frames after it, and what
    /// its part takes, as a stop keeps what the code after it reads.
    turns: BTreeMap<usize, (Rc<Vec<Frame>>, Stop)>,
    /// Where a part after an `await` or of a loop is being written: the
    /// binder each kept local is read by, by its level. A call of a loop's
    /// part where a turn goes on to the next passes what the loop reads by
    /// these, which no name the turn binds hides.
    current: Option<BTreeMap<u32, Symbol>>,
    /// The binders of the parameters of the function that are not keys, as
    /// written.
    param_binders: Vec<Binder>,
    /// The name the address of the record of slots is read by where the
    /// tokens of the slots are written: [`SLOTS`], the binder of
    /// `name#Kids`, or [`SLOTS_IN_PART`] in a part's binders.
    slots_name: &'static str,
    /// The slot of each `await` on a future, by its number: the number of
    /// the first `await` on the same callee, whose slot every `await` on it
    /// shares (`lang.md` 4.11).
    slots: BTreeMap<usize, usize>,
    /// The locals with an address whose cell is in the frame, `l#k` of the
    /// record of slots, by `k` (`lang.md` 2.10, 4.11).
    frame_cells: Vec<FrameCell>,
    /// The statement of the source that binds each, by `k`.
    frame_stmts: BTreeMap<StmtId, usize>,
    /// The kind of the request of each `await` on a request, by its number:
    /// the name of the constructor of `std.driver.Operation` it asks, and of
    /// `std.driver.OperationKind`.
    kinds: BTreeMap<usize, String>,
    /// The kinds of the mails of the record of slots: of each request a
    /// machine with keys awaits, of a stop where a token is live, and every
    /// kind where a stop's operation is not shown. Its stops write their
    /// requests there.
    mails: BTreeSet<String>,
    /// The numbers of the `await`s on a request whose mail lies in their own
    /// constructor of the frame, at the field [`STOP_MAIL`]: each of a
    /// machine with no keys whose operation the code shows and where no
    /// token is live (`lang.md` 2.5).
    /// Where there is one, every state is held cut, and the step reads its
    /// tag through the shell (`lang.md` 2.10).
    in_state: BTreeSet<usize>,
    /// What the step runs where it resumes the stop of the `await` of that
    /// number, before it reads the state: the wake opened, which gives back
    /// the access to the mail of a stop that holds its own.
    step_pre: BTreeMap<usize, Vec<StmtId>>,
    /// Whether a part called where a stop that holds its mail resumes is
    /// given the equations of the parameters the state keeps as the state
    /// holds them, `held#.f#i`, not as `.Reflexivity`: the frame read there is the
    /// mend's, and taking those equations apart casts along a proof the
    /// state holds erased, which no family closes over.
    held_by_proof: bool,
    /// The numbers of the `await`s on a request whose operation the code
    /// does not show where it stands: each stop switches on the operation
    /// when it runs (`lang.md` 2.5).
    unseen: BTreeSet<usize>,
    /// The constructors of `std.driver.Operation`, each a kind, with the names of
    /// its fields, once an `await` of the function needs them.
    ops: Vec<(String, Vec<Symbol>)>,
    /// The branch of such a stop being written: what its state keeps of the
    /// request.
    asked: Option<Asked>,
    /// Whether the types of the frame name the parameters the state keeps
    /// as the arguments they equal: where the type of a cell in the frame
    /// names a parameter, the parts over the arguments state facts of the
    /// cell and of the state in one name (`lang.md` 4.11). Elsewhere a type
    /// of a state names the fields, so that `Filled` of a state whose
    /// fields' types name a parameter is decided by the layout, which no
    /// variable of the arguments may leave open (`lang.md` 5).
    by_args: bool,
}

/// The branch of the stop of an `await` on a request whose operation the code
/// does not show, for the operation of one kind: the kind, the fields of the
/// operation, each by its name and the local the branch binds it to, and the
/// local of the bound.
#[derive(Clone)]
struct Asked {
    at: usize,
    kind: String,
    fields: Vec<(Symbol, Symbol)>,
    bound: Symbol,
}

/// A local with an address whose scope holds an `await`: its cell is a
/// field of the record of slots, at one offset in every state, and the step
/// reads and writes it there (`lang.md` 2.10, 4.11).
#[derive(Clone)]
struct FrameCell {
    /// The name of the local, or none for the cell of an `alloca`.
    sym: Option<Symbol>,
    /// The statement that binds it.
    site: Span,
    /// The type of its cell, under `depth` binders of the plain function.
    ty: TermId,
    depth: u32,
    /// The statements after its binding in its block, and the block's
    /// value: its scope.
    scope: Rc<[lus_syntax::ast::NodeId]>,
}

/// The locals with an address that a binding `name = e;` of the source
/// makes and whose scope holds an `await`, each with its statement: their
/// cells are in the frame (`lang.md` 2.10, 4.11). A cell whose type names a
/// value of the body has no layout the frame can give it, and stays a local
/// of the step.
fn frame_cells_of<'r>(
    cx: &Cx<'r>,
    src: &Ast,
    body: ExprId,
    seen: &BTreeMap<usize, Rc<Seen>>,
    (keys, params): (usize, usize),
) -> Elab<'r, (Vec<FrameCell>, BTreeMap<StmtId, usize>)> {
    use lus_syntax::ast::NodeId;
    let mut lets: BTreeMap<(u32, u32, Option<Symbol>), StmtId> = BTreeMap::new();
    let mut scopes: BTreeMap<StmtId, Vec<NodeId>> = BTreeMap::new();
    let mut todo = vec![NodeId::Expr(body)];
    while let Some(node) = todo.pop() {
        if let NodeId::Expr(expr) = node
            && let Expr::Block { stmts, tail } = *src.expr(expr)
        {
            let list = src.stmt_list(stmts);
            for (at, stmt) in list.iter().enumerate() {
                let mut scope: Vec<NodeId> = list
                    .get(at + 1..)
                    .unwrap_or_default()
                    .iter()
                    .map(|after| NodeId::Stmt(*after))
                    .collect();
                scope.extend(tail.map(NodeId::Expr));
                scopes.insert(*stmt, scope);
            }
        }
        if let NodeId::Stmt(stmt) = node
            && let Stmt::Let {
                pat,
                value,
                exits: None,
                ..
            } = *src.stmt(stmt)
        {
            match *src.pat(pat) {
                Pat::Name(name) => {
                    let span = src.stmt_span(stmt);
                    lets.insert((span.start, span.end, Some(name.sym)), stmt);
                }
                // The cell of an `alloca` is told by the call.
                Pat::Tuple { .. } => {
                    let span = src.expr_span(value);
                    lets.insert((span.start, span.end, None), stmt);
                }
                _ => {}
            }
        }
        // A function or a lambda in the body is a body of its own.
        if let NodeId::Expr(expr) = node
            && matches!(src.expr(expr), Expr::Function(_) | Expr::Lambda { .. })
        {
            continue;
        }
        src.children_into(node, &mut todo);
    }
    // A type of a cell names the keys and the parameters, which every part
    // reaches, and no other local.
    let reached = u32::try_from(keys.saturating_add(params)).unwrap_or(u32::MAX);
    let mut cells: Vec<FrameCell> = Vec::new();
    let mut stmts = BTreeMap::new();
    for one in seen.values() {
        for (level, place) in &one.frames {
            let Some(ty) = place.ty else {
                continue;
            };
            let key = (place.site.start, place.site.end, place.sym);
            let Some(stmt) = lets.get(&key) else {
                continue;
            };
            if stmts.contains_key(stmt) {
                continue;
            }
            if free_levels(cx, ty, *level)?
                .iter()
                .any(|named| *named >= reached)
            {
                continue;
            }
            stmts.insert(*stmt, cells.len());
            cells.push(FrameCell {
                sym: place.sym,
                site: place.site,
                ty,
                depth: *level,
                scope: scopes.get(stmt).cloned().unwrap_or_default().into(),
            });
        }
    }
    Ok((cells, stmts))
}

/// The first field number of the equations of the parameters in what a
/// state holds: `f#224` and after.
const EQS: usize = MACHINE_LIMIT - MACHINE_LIMIT / 8;

/// The parts other than the plain function, from what it showed at each
/// `await`.
fn build_parts<'s, 'r>(
    ctx: &mut Ctx<'s, 'r>,
    key: (ModuleId, ExprId),
    function: ExprId,
    (src, root): (&'s Ast, ExprId),
    number: u32,
) -> Elab<'r, Built<'s>> {
    let (data, body, result) = function_of(ctx, src, root)?;
    let awaits = lus_syntax::ast::async_awaits(src, body);
    let seen: BTreeMap<usize, Seen> = ctx
        .machines()
        .get(&key)
        .map(|machine| machine.seen.clone())
        .unwrap_or_default();
    let entries: BTreeMap<usize, Rc<Seen>> = ctx
        .machines()
        .get(&key)
        .map(|machine| machine.entries.clone())
        .unwrap_or_default()
        .into_iter()
        .map(|(at, one)| (at, Rc::new(one)))
        .collect();
    let loops: BTreeMap<ExprId, usize> = lus_syntax::ast::async_loops(src, body)
        .into_iter()
        .enumerate()
        .map(|(at, node)| (node, at))
        .collect();
    // A plain function that failed had its error: each part is listed as not
    // checked because of it (`lang.md` section 8).
    let plain = plain_item(ctx, function);
    let checked = plain
        .and_then(|item| ctx.global_of_item(item))
        .and_then(|global| ctx.cx().signature().global(global))
        .is_some_and(|decl| decl.has_body());
    if seen.len() < awaits.len() || entries.len() < loops.len() || !checked {
        return Err(match plain {
            Some(item) => ElabError::NotChecked(crate::error::NotCheckedBecause::Item(item)),
            None => never(ctx, function, "an async function with no plain function"),
        });
    }
    // The types of the parameters, read off the plain function's type: they
    // are its first binders.
    let plain_binders: Vec<lus_term::term::Binder> = {
        let cx = ctx.cx();
        plain
            .and_then(|item| ctx.global_of_item(item))
            .and_then(|global| cx.signature().global(global))
            .and_then(|decl| match cx.store().term(decl.ty) {
                Some(Term::Pi(telescope, _, _)) => cx.store().telescope(telescope),
                _ => None,
            })
            .map(<[_]>::to_vec)
            .unwrap_or_default()
    };
    let param_types: Vec<Option<TermId>> = (0..data.params.len as usize)
        .map(|at| plain_binders.get(at).map(|binder| binder.ty))
        .collect();
    let all_params: Vec<Binder> = src.binders(data.params).to_vec();
    let key_count = all_params
        .iter()
        .take_while(|binder| is_key(src, binder.ty))
        .count();
    if let Some(late) = all_params
        .iter()
        .skip(key_count)
        .find(|binder| is_key(src, binder.ty))
    {
        return Err(late_key(ctx, src, late));
    }
    // A `constant` key of a type of class `ghost`, `n: constant Natural`, is erased in
    // every function it is a binder of, so a call gives it by name (`lang.md`
    // 2.3). A type that names an earlier key is read as one that is not.
    let mut keys_erased = Vec::with_capacity(key_count);
    for ty in param_types.iter().take(key_count) {
        let erased = match ty {
            Some(ty) => match ctx.eval(*ty) {
                Ok(value) => crate::roles::class_here(ctx, &value)
                    .is_ok_and(|class| class == lus_core::class::Class4::Zero),
                Err(_) => false,
            },
            None => false,
        };
        keys_erased.push(erased);
    }
    let all_types = param_types.clone();
    let param_types = param_types.get(key_count..).unwrap_or_default().to_vec();
    // Whether each parameter is erased by the class of its type, which is
    // what tells a function that awaits nothing, where no `await` saw how
    // it is held (`lang.md` 2.3): `ghost` written in front of it, or a type
    // of class `ghost`, read with the binders before it in scope, as the
    // signature was checked. The scope is left as it was.
    let mut params_erased = Vec::with_capacity(param_types.len());
    let mut params_zero = Vec::with_capacity(param_types.len());
    let scope = ctx.locals_len();
    for (at, ty) in all_types.iter().enumerate() {
        let (Some(ty), Some(binder)) = (ty, all_params.get(at)) else {
            break;
        };
        let Ok(value) = ctx.eval(*ty) else {
            break;
        };
        if at >= key_count {
            let written = plain_binders
                .get(at)
                .map_or(lus_term::term::Written::None, |binder| binder.written);
            let zero = crate::roles::class_here(ctx, &value)
                .is_ok_and(|class| class == lus_core::class::Class4::Zero);
            let erased = match written {
                lus_term::term::Written::Ghost => true,
                lus_term::term::Written::None => zero,
                lus_term::term::Written::Once | lus_term::term::Written::Tracked => false,
            };
            params_erased.push(erased);
            params_zero.push(zero);
        }
        let name = ctx.name(binder.name.sym);
        ctx.push_bound(Some(binder.name.sym), name, value, None);
    }
    ctx.truncate_locals(scope);
    let mut zonked = BTreeMap::new();
    for (at, one) in seen {
        zonked.insert(at, zonk_seen(ctx, one)?);
    }
    // Each request as the plain function hands it to the function that
    // answers it, where the checker settled every argument the program left
    // out: a leaf the request keeps is the one the race named.
    // The machine of each future, as the plain function hands it to
    // `child#`.
    let calls = performed(ctx, function, data.params.len, 1)?;
    let machines = performed(ctx, function, data.params.len.saturating_add(1), 0)?;
    let arguments = performed(ctx, function, data.params.len.saturating_add(1), 1)?;
    let futures = future_awaits(ctx, src, data.params, body);
    if calls.len().saturating_add(machines.len()) == zonked.len() {
        let mut calls = calls.into_iter();
        let mut machines = machines.into_iter();
        let mut arguments = arguments.into_iter();
        for (at, one) in zonked.iter_mut() {
            let node = awaits.get(*at).copied();
            match node.is_some_and(|node| futures.contains(&node)) {
                true => {
                    one.child = machines.next();
                    one.args = arguments.next();
                }
                false => one.want = calls.next(),
            }
        }
    }
    let zonked: BTreeMap<usize, Rc<Seen>> = zonked
        .into_iter()
        .map(|(at, one)| (at, Rc::new(one)))
        .collect();
    let slots = slots_by_callee(ctx, &zonked);
    let (frame_cells, frame_stmts) = frame_cells_of(
        ctx.cx(),
        src,
        body,
        &zonked,
        (key_count, all_params.len().saturating_sub(key_count)),
    )?;
    let interner = &ctx.session().interner;
    let fallback = item_sym(ctx, function)
        .ok_or_else(|| never(ctx, function, "an async function with no name"))?;
    let mut tree = Gen::new(src, interner, src.expr_span(root), fallback);
    let name_text = item_name(ctx, function);
    let (keys, data_params) = all_params.split_at(key_count);
    let by_args = frame_cells.iter().any(|cell| {
        free_levels(ctx.cx(), cell.ty, cell.depth)
            .is_ok_and(|named| named.iter().any(|level| *level as usize >= key_count))
    });
    let mut lowering = Lowering {
        tree: &mut tree,
        ctx,
        numbers: awaits
            .iter()
            .enumerate()
            .map(|(at, node)| (*node, at))
            .collect(),
        seen: zonked,
        conts: BTreeMap::new(),
        waiting: Vec::new(),
        keys: keys.to_vec(),
        keys_erased,
        params: data_params.iter().map(|binder| binder.name.sym).collect(),
        param_levels: (key_count..all_params.len())
            .map(|at| u32::try_from(at).unwrap_or(u32::MAX))
            .collect(),
        param_types,
        params_erased,
        params_zero,
        params_defined: Vec::new(),
        through_defined: BTreeSet::new(),
        frame_runs_once: false,
        futures: awaits
            .iter()
            .enumerate()
            .filter(|(_, node)| futures.contains(node))
            .map(|(at, _)| at)
            .collect(),
        names: None,
        child_args: None,
        loops,
        entries,
        turns: BTreeMap::new(),
        current: None,
        param_binders: Vec::new(),
        slots_name: SLOTS,
        slots,
        by_args,
        frame_cells,
        frame_stmts,
        kinds: BTreeMap::new(),
        mails: BTreeSet::new(),
        in_state: BTreeSet::new(),
        step_pre: BTreeMap::new(),
        held_by_proof: false,
        unseen: BTreeSet::new(),
        ops: Vec::new(),
        asked: None,
    };
    // A parameter whose type holds a type is read through the arguments,
    // which index the state, so the state is typed by them (`lang.md` 2.5,
    // 4.11).
    lowering.params_defined = lowering
        .param_types
        .iter()
        .map(|ty| ty.is_some_and(|ty| lowering.holds_a_type(ty)))
        .collect();
    if lowering.params_defined.contains(&true) {
        lowering.by_args = true;
        let hidden = bound_in(src, body);
        lowering.through_defined = (0..lowering.params.len())
            .filter(|index| lowering.param_defined(*index))
            .filter_map(|index| lowering.params.get(index).copied())
            .filter(|param| !hidden.contains(param))
            .collect();
    }
    lowering.find_kinds(&awaits)?;
    let defs = lowering.parts(&name_text, &data, body, result)?;
    let (tree, cores) = tree.finish(&[]);
    Ok(Built {
        tree,
        number,
        defs,
        cores,
        marks: BTreeMap::new(),
    })
}

/// The slot of each `await` on a future: the first `await` on the same
/// callee. Awaits run one after another, so a child ends before the next
/// `await` starts, and one slot for each callee holds them in turn (`lang.md`
/// 4.11). A callee is told by the global it names; any other machine has a
/// slot of its own.
///
/// # Cost
///
/// One look at the machine of each `await`, and a lookup among those seen.
///
/// # Called by
///
/// [`build_parts`].
fn slots_by_callee<'r>(
    ctx: &Ctx<'_, 'r>,
    seen: &BTreeMap<usize, Rc<Seen>>,
) -> BTreeMap<usize, usize> {
    let store = ctx.cx().store();
    let mut first: BTreeMap<GlobalId, usize> = BTreeMap::new();
    let mut slots = BTreeMap::new();
    for (at, one) in seen {
        let Some((machine, _)) = one.child else {
            continue;
        };
        let slot = match store.term(machine) {
            Some(Term::Global(id, ..)) => *first.entry(id).or_insert(*at),
            _ => *at,
        };
        slots.insert(*at, slot);
    }
    slots
}

/// The argument numbered `argument` of each call of the binder at `level`
/// in the body of the plain function, in the order of the source, with how
/// many binders it stands under: the request each call of `perform#` hands
/// up, or the machine each call of `child#` awaits. The plain function is
/// the definition the parser wrote just before the parts; its binders are
/// the parameters, then `perform#` and `child#`.
fn performed<'r>(
    ctx: &Ctx<'_, 'r>,
    function: ExprId,
    level: u32,
    argument: usize,
) -> Elab<'r, Vec<(TermId, u32)>> {
    let body = plain_item(ctx, function)
        .and_then(|item| ctx.global_of_item(item))
        .and_then(|global| {
            lus_term::read_set::body(global);
            ctx.cx().signature().global(global)?.body()
        });
    let Some(body) = body else {
        return Ok(Vec::new());
    };
    let perform = level;
    let mut found = Vec::new();
    let mut todo = vec![(body, 0u32)];
    let cx = ctx.cx();
    while let Some((term, depth)) = todo.pop() {
        let node = cx
            .store()
            .term(term)
            .ok_or(ElabError::Core(CoreError::BadId))?;
        if let Term::App(head, args) = node
            && let Some(Term::Var(Ix(ix))) = cx.store().term(head)
            && depth.checked_sub(ix.saturating_add(1)) == Some(perform)
            && let Some(want) = cx.store().terms(args).get(argument)
        {
            found.push((*want, depth));
        }
        let mut kids: Vec<Child> = children(cx.store(), cx.signature(), node)?
            .into_iter()
            .collect();
        kids.reverse();
        for child in kids {
            todo.push((child.term, depth.saturating_add(child.binders)));
        }
    }
    Ok(found)
}

/// The name of the definition an `async` node is the value of.
fn item_sym<'r>(ctx: &Ctx<'_, 'r>, function: ExprId) -> Option<Symbol> {
    let src = ctx.module_ast()?;
    src.stmt_list(src.top)
        .iter()
        .find_map(|stmt| match *src.stmt(*stmt) {
            Stmt::Def {
                name,
                value: Some(value),
                ..
            } if value == function => Some(name.sym),
            _ => None,
        })
}

/// The same, as text.
fn item_name<'r>(ctx: &Ctx<'_, 'r>, function: ExprId) -> String {
    item_sym(ctx, function).map_or(String::new(), |sym| {
        ctx.session().interner.get(sym).to_string()
    })
}

/// The item of the plain function of an async function.
fn plain_item<'r>(ctx: &Ctx<'_, 'r>, function: ExprId) -> Option<crate::items::ItemRef> {
    let plain = format!(
        "{}{}",
        item_name(ctx, function),
        MachinePart::Plain.suffix()
    );
    let module = ctx.module();
    let index = ctx
        .session()
        .items(module)
        .iter()
        .position(|item| ctx.session().interner.get(item.name.sym) == plain)?;
    Some(crate::items::ItemRef {
        module,
        index: u32::try_from(index).ok()?,
    })
}

/// An error of a part said as what the source wrote: a result of a class
/// above `linear` is LUS2019 at the result type of the async function, with why
/// (`lang.md` 2.5, 4.11).
///
/// # Called by
///
/// `crate::top::failed`.
pub fn explained<'r>(
    ctx: &Ctx<'_, 'r>,
    item: crate::items::ItemRef,
    diagnostic: Diagnostic,
) -> Diagnostic {
    let session = ctx.session();
    let is_output = session
        .items(item.module)
        .get(item.index as usize)
        .is_some_and(|found| {
            session
                .interner
                .get(found.name.sym)
                .ends_with(&MachinePart::Output.suffix())
        });
    if !is_output || diagnostic.code != codes::CLASS_ARGUMENT_DOES_NOT_FIT {
        return diagnostic;
    }
    let class = diagnostic
        .data
        .iter()
        .find(|(key, _)| *key == "class")
        .map(|(_, class)| class.clone());
    let mut said = Diagnostic::new(
        diagnostic.code,
        diagnostic.loc,
        "the result of an async function is a value its frame holds, and this type holds no value of the program".to_string(),
    );
    if let Some(class) = class {
        said = said.with_data("class", class);
    }
    said.with_data(
        "why",
        Data::str("a task's result waits in the result cell of its frame until it is read, and a cell holds a value of class `linear` or `free`; a token alone has no bytes to hold"),
    )
    .with_data(
        "fix",
        Data::str("give the token back beside a value, `-> (value: T, token: P)`, or keep it outside the task and give the task what it needs"),
    )
}

/// The first part before `part`, the plain function left out, that failed:
/// it left no type, or a type with no body. The parts stand in the order of
/// [`MachinePart::of_async`], and are checked in it. A part that runs after
/// an `await` or a loop reads only the families, so it waits on those; the
/// step and the record read every part.
fn failed_before<'r>(
    ctx: &Ctx<'_, 'r>,
    function: ExprId,
    part: Part,
) -> Option<crate::items::ItemRef> {
    let name = item_name(ctx, function);
    let parts = ctx
        .module_ast()
        .map(|src| MachinePart::of_async(src, function))
        .unwrap_or_default();
    let before: Vec<String> = match part {
        Part::Of(MachinePart::After(_) | MachinePart::Loop(_)) => parts
            .iter()
            .take_while(|other| !matches!(other, MachinePart::After(_) | MachinePart::Loop(_)))
            .map(|other| format!("{name}{}", other.suffix()))
            .collect(),
        Part::Of(part) => parts
            .iter()
            .take_while(|other| **other != part)
            .map(|other| format!("{name}{}", other.suffix()))
            .collect(),
        Part::Record => parts
            .iter()
            .map(|other| format!("{name}{}", other.suffix()))
            .collect(),
    };
    let module = ctx.module();
    let items = ctx.session().items(module);
    before.iter().skip(1).find_map(|wanted| {
        let index = items
            .iter()
            .position(|item| ctx.session().interner.get(item.name.sym) == wanted)?;
        let item = crate::items::ItemRef {
            module,
            index: u32::try_from(index).ok()?,
        };
        let no_body = ctx
            .global_of_item(item)
            .and_then(|global| {
                let decl = ctx.cx().signature().global(global)?;
                Some(decl.lacks_body())
            })
            .is_some_and(|lacks| lacks);
        (ctx.is_absent(item) || no_body).then_some(item)
    })
}

/// Whether `item` is the plain function of an async function, by the
/// suffix the parser gives it.
///
/// # Called by
///
/// `crate::passes`.
pub fn is_plain<'r>(ctx: &Ctx<'_, 'r>, item: crate::items::ItemRef) -> bool {
    let session = ctx.session();
    session
        .items(item.module)
        .get(item.index as usize)
        .is_some_and(|found| {
            session
                .interner
                .get(found.name.sym)
                .ends_with(&MachinePart::Plain.suffix())
        })
}

/// Whether two items are parts of one async function, or the record of it:
/// `name#part` and `name` of one module (`lang.md` 2.5). A part that is not
/// checked because another is was stopped by the error of that one, which
/// was reported, and is not listed (`lang.md` section 8).
///
/// # Cost
///
/// Two lookups among the items of the module, and a comparison of names.
///
/// # Called by
///
/// `crate::top::failed`.
pub fn same_machine<'r>(
    ctx: &Ctx<'_, 'r>,
    a: crate::items::ItemRef,
    b: crate::items::ItemRef,
) -> bool {
    if a.module != b.module {
        return false;
    }
    let session = ctx.session();
    let items = session.items(a.module);
    let name = |item: crate::items::ItemRef| {
        items
            .get(item.index as usize)
            .map(|found| session.interner.get(found.name.sym))
    };
    let (Some(first), Some(second)) = (name(a), name(b)) else {
        return false;
    };
    // The record has no suffix; each part has one of the parser's, which
    // starts at a `#` that no name of the source holds.
    let base = |text: &str| -> (String, bool) {
        match text.split_once('#') {
            Some((stem, _)) => (stem.to_string(), true),
            None => (text.to_string(), false),
        }
    };
    let ((one, one_part), (other, other_part)) = (base(first), base(second));
    one == other && (one_part || other_part)
}

/// Whether every entry of a call of `global`, the record of an async
/// function, names a key of it: the call is then the machine at those keys,
/// and no future (`lang.md` 2.5). A record with no key is no function, and
/// every call of it builds a future.
///
/// # Cost
///
/// One lookup of the declaration, and one comparison of names for each
/// entry and key.
///
/// # Called by
///
/// `crate::call::call`.
pub fn names_only_keys<'r>(ctx: &Ctx<'_, 'r>, global: GlobalId, args: &[Arg]) -> bool {
    let cx = ctx.cx();
    let Some(decl) = cx.signature().global(global) else {
        return false;
    };
    let Some(Term::Pi(telescope, _, _)) = cx.store().term(decl.ty) else {
        return false;
    };
    let Some(keys) = cx.store().telescope(telescope) else {
        return false;
    };
    args.iter().all(|arg| {
        arg.name.is_some_and(|name| {
            let wanted = ctx.text(name.sym);
            keys.iter().any(|key| ctx.text_of(key.name) == wanted)
        })
    })
}

/// The global of `name#future` where `global` is `name`, the record of an
/// async function: a call of the function is a call of it (`lang.md` 2.5).
/// The parser writes that definition right after the record.
///
/// # Cost
///
/// Two lookups among the items of the module of `global`, and one comparison
/// of names.
///
/// # Called by
///
/// `crate::call::call`.
pub fn future_of<'r>(ctx: &Ctx<'_, 'r>, global: GlobalId) -> Option<GlobalId> {
    let item = ctx.item_of_global(global)?;
    let items = ctx.session().items(item.module);
    let at = usize::try_from(item.index).ok()?;
    let (record, next) = (items.get(at)?, items.get(at.checked_add(1)?)?);
    let interner = &ctx.session().interner;
    let wanted = format!(
        "{}{}",
        interner.get(record.name.sym),
        MachinePart::Future.suffix()
    );
    if interner.get(next.name.sym) != wanted {
        return None;
    }
    ctx.global_of_item(crate::items::ItemRef {
        module: item.module,
        index: item.index.checked_add(1)?,
    })
}

/// What was seen, with every unknown replaced.
fn zonk_seen<'r>(ctx: &mut Ctx<'_, 'r>, seen: Seen) -> Elab<'r, Seen> {
    let mut locals = BTreeMap::new();
    for (level, local) in seen.locals {
        let ty = zonk(ctx.cx_mut(), Lvl(level), local.ty)?;
        let value = match local.value {
            Some(value) => Some(zonk(ctx.cx_mut(), Lvl(level), value)?),
            None => None,
        };
        locals.insert(level, SeenLocal { ty, value, ..local });
    }
    let mut frames = BTreeMap::new();
    for (level, place) in seen.frames {
        let ty = match place.ty {
            Some(ty) => Some(zonk(ctx.cx_mut(), Lvl(level), ty)?),
            None => None,
        };
        frames.insert(level, SeenPlace { ty, ..place });
    }
    Ok(Seen {
        locals,
        frames,
        ..seen
    })
}

/// The levels of the plain function a term names, under `depth` binders.
/// The levels below `depth` a term names, as [`free_levels`], but for the
/// proof in a `Sized`: the list it sizes is read, and its length proof is
/// not.
fn levels_held<'r>(cx: &Cx<'r>, term: TermId, depth: u32) -> Result<BTreeSet<u32>, CoreError> {
    let mut found = BTreeSet::new();
    let mut todo = vec![(term, 0u32)];
    while let Some((term, inside)) = todo.pop() {
        let node = cx.store().term(term).ok_or(CoreError::BadId)?;
        if let Term::Var(Ix(ix)) = node {
            if ix >= inside
                && let Some(level) = depth.checked_sub((ix - inside).saturating_add(1))
            {
                found.insert(level);
            }
            continue;
        }
        if let Term::Form(form) = node
            && let Some(lus_term::term::Form::Sized(list, _)) = cx.store().form(form)
        {
            todo.push((list, inside));
            continue;
        }
        for child in children(cx.store(), cx.signature(), node)? {
            todo.push((child.term, inside.saturating_add(child.binders)));
        }
    }
    Ok(found)
}

fn free_levels<'r>(cx: &Cx<'r>, term: TermId, depth: u32) -> Result<BTreeSet<u32>, CoreError> {
    let mut found = BTreeSet::new();
    let mut todo = vec![(term, 0u32)];
    while let Some((term, inside)) = todo.pop() {
        let node = cx.store().term(term).ok_or(CoreError::BadId)?;
        if let Term::Var(Ix(ix)) = node {
            if ix >= inside
                && let Some(level) = depth.checked_sub((ix - inside).saturating_add(1))
            {
                found.insert(level);
            }
            continue;
        }
        for child in children(cx.store(), cx.signature(), node)? {
            todo.push((child.term, inside.saturating_add(child.binders)));
        }
    }
    Ok(found)
}

impl<'r> Lowering<'_, '_, '_, '_, 'r> {
    fn text(&self, sym: Symbol) -> &str {
        self.tree.interner.get(sym)
    }

    /// Every part other than the plain function, and the record.
    fn parts(
        &mut self,
        name: &str,
        data: &FunctionData,
        body: ExprId,
        result: ExprId,
    ) -> Elab<'r, BTreeMap<Part, (Option<ExprId>, ExprId)>> {
        let src = self.tree.src;
        let params: Vec<Binder> = src
            .binders(data.params)
            .get(self.keys.len()..)
            .unwrap_or_default()
            .to_vec();
        let param_syms: Vec<Symbol> = params.iter().map(|binder| binder.name.sym).collect();
        self.param_binders = params.clone();
        let names = PartNames::new(self.tree, name);
        self.names = Some(names);

        // The step: the start, then each state reached, as they are reached,
        // and the parts of the code after each `await` reached and of each
        // loop called, whose code reaches more.
        // The body reads a parameter that holds a type, and every erased
        // one beside it, as its argument where nothing hides it.
        self.tree.through_args = self.through_defined.clone();
        let start = self.start_branch(body, &param_syms)?;
        let mut branches = vec![start];
        let mut done = BTreeSet::new();
        let mut later: BTreeMap<Part, (Option<ExprId>, ExprId)> = BTreeMap::new();
        loop {
            if let Some(at) = self.waiting.pop() {
                if done.insert(at) {
                    branches.push(self.resume(at)?);
                    let after = self.after_def(at)?;
                    later.insert(Part::Of(MachinePart::After(part_number(at))), (None, after));
                }
                continue;
            }
            let next = self.turns.keys().copied().find(|number| {
                !later.contains_key(&Part::Of(MachinePart::Loop(part_number(*number))))
            });
            let Some(number) = next else {
                break;
            };
            let made = self.loop_def(number)?;
            later.insert(
                Part::Of(MachinePart::Loop(part_number(number))),
                (None, made),
            );
        }
        self.tree.through_args.clear();
        // In the order of the frame's constructors.
        let start_branch = branches.remove(0);
        let mut ordered: Vec<(usize, (PatId, ExprId))> = Vec::new();
        for branch in branches {
            ordered.push(branch_number(self, branch));
        }
        ordered.sort_by_key(|(at, _)| *at);
        let mut step_branches = vec![start_branch];
        step_branches.extend(ordered.into_iter().map(|(_, branch)| branch));

        let stops: Vec<(usize, Stop)> = self
            .conts
            .iter()
            .map(|(at, (_, stop, _))| (*at, stop.clone()))
            .collect();
        let mut defs = BTreeMap::new();
        let args = self.args_def(&params)?;
        defs.insert(Part::Of(MachinePart::Args), (None, args));
        let frame = self.frame_def(&params, &stops)?;
        defs.insert(Part::Of(MachinePart::Frame), (None, frame));
        let held = self.held_def(&names, &params, &stops)?;
        defs.insert(Part::Of(MachinePart::Held), (None, held));
        let state = self.state_def(&names, &stops)?;
        defs.insert(Part::Of(MachinePart::State), (None, state));
        let output = self.output_def(&names, result)?;
        defs.insert(Part::Of(MachinePart::Output), (None, output));
        let children = self.children_def(&names, &stops)?;
        defs.insert(Part::Of(MachinePart::Children), (None, children));
        let kids = self.kids_def(&names, &param_syms, &stops)?;
        defs.insert(Part::Of(MachinePart::Kids), (None, kids));
        let asks = self.asks_def(&names, &param_syms, &stops)?;
        defs.insert(Part::Of(MachinePart::Asks), (None, asks));
        let start = self.start_def(&names)?;
        defs.insert(Part::Of(MachinePart::Start), (None, start));
        let step = self.step_def(&names, step_branches)?;
        defs.insert(Part::Of(MachinePart::Step), (None, step));
        // A part of an `await` no path reaches, or of a loop no turn goes
        // on to, is called by nothing: it is `Unit`.
        for at in 0..self.numbers.len() {
            let part = Part::Of(MachinePart::After(part_number(at)));
            let value = match later.remove(&part) {
                Some((_, value)) => value,
                None => self.tree.name("Unit"),
            };
            defs.insert(part, (None, value));
        }
        for number in 0..self.loops.len() {
            let part = Part::Of(MachinePart::Loop(part_number(number)));
            let value = match later.remove(&part) {
                Some((_, value)) => value,
                None => self.tree.name("Unit"),
            };
            defs.insert(part, (None, value));
        }
        let (ty, record) = self.record(&names)?;
        defs.insert(Part::Record, (Some(ty), record));
        let future = self.future_def(name, &params)?;
        defs.insert(Part::Of(MachinePart::Future), (None, future));
        Ok(defs)
    }

    /// `name#future`, what a call of the function is: its parameters as the
    /// program wrote them, and the future of the arguments, which runs
    /// nothing (`lang.md` 2.5).
    ///
    /// ```text
    /// function (params) -> std.driver.Future(name, (params)) {
    ///     .Future(args = (params), same = .Reflexivity)
    /// }
    /// ```
    fn future_def(&mut self, name: &str, params: &[Binder]) -> Elab<'r, ExprId> {
        let mut binders = self.key_binders(false)?;
        // A call of the future leaves out what a call of the function leaves
        // out: the default, `= _` included, comes along (`lang.md` 2.3).
        let keys = self.keys.clone();
        for (binder, key) in binders.iter_mut().zip(&keys) {
            binder.default = match key.default {
                Some(default) => Some(self.copy_expr(default)?),
                None => None,
            };
        }
        for binder in params {
            let default = match binder.default {
                Some(default) => Some(self.copy_expr(default)?),
                None => None,
            };
            binders.push(Binder {
                name: binder.name,
                ty: self.copy_expr(binder.ty)?,
                default,
            });
        }
        // The machine at the keys. The record is a function the checker
        // runs, so a `constant` key is a binder of its own, given by its name,
        // and a type is erased, given after it (`lang.md` 2.3, 2.15).
        let record = self.tree.sym(name);
        let record = self.record_at(record);
        let held = self.args_value(params);
        let former = self.tree.path(&["std", "driver", "Future"]);
        let list = [self.tree.arg(None, record), self.tree.arg(None, held)];
        let ty = self.tree.call(former, &list);
        let args = self.args_value(params);
        let refl = self.tree.ctor("Reflexivity");
        let fields = [
            self.tree.arg(Some("arguments"), args),
            self.tree.arg(Some("same"), refl),
        ];
        let made = self.tree.ctor("Future");
        let value = self.tree.call(made, &fields);
        // The body is the value, with no block: a block states the facts of
        // the accesses in scope in front of what it makes (`lang.md` 4.6),
        // which gives an access back under a new name, and the arguments
        // would then not be the ones the type names. An array held in the
        // program is a local with an address, whose cell a block gives
        // (`lang.md` 2.10), so with one the body is a block.
        Ok(self.tree.function(&binders, Some(ty), Some(value)))
    }

    /// The arguments as a value of `name#Arguments`: the tuple of the parameters,
    /// each a bare name, which is the field of its name, or `.Arguments` where
    /// there are none.
    fn args_value(&mut self, params: &[Binder]) -> ExprId {
        if params.is_empty() {
            return self.tree.ctor("Arguments");
        }
        // A token or an erased parameter is given `name = name`, after the
        // ones held in the program (`lang.md` 2.3).
        let fields: Vec<(usize, Arg)> = params
            .iter()
            .enumerate()
            .map(|(index, binder)| {
                let arg = Arg {
                    name: (!self.param_runs(index)).then_some(binder.name),
                    value: self.tree.name_of(binder.name.sym),
                };
                (index, arg)
            })
            .collect();
        let fields = self.runs_first(fields);
        self.tree.tuple(&fields)
    }

    // ---- the cut ---------------------------------------------------------------

    /// The branch of the start: the parameters bound, the wake checked, and
    /// the body to its first `await` on each path.
    fn start_branch(&mut self, body: ExprId, params: &[Symbol]) -> Elab<'r, (PatId, ExprId)> {
        let pat = self.start_pattern(params);
        let mut out = Vec::new();
        // `.Start = got# else { .Replied(same = same#) { match same# { } } };`:
        // the task asked nothing yet.
        let start = self.tree.pat_ctor("Start", &[]);
        let same = self.tree.pat_named("same#");
        let same_sym = self.tree.sym("same");
        let replied = self.tree.pat_ctor("Replied", &[(same_sym, same)]);
        let refuted = self.refuted("same#");
        let exits = self.tree.out.add_branches(&[Branch {
            pat: replied,
            body: refuted,
        }]);
        let got = self.tree.name("got#");
        out.push(self.tree.let_stmt(start, None, got, Some(exits)));
        // The parameters are the arguments the task started with.
        let all: Vec<Option<Symbol>> = self.params.iter().map(|param| Some(*param)).collect();
        self.held_refls(&all, &mut out);
        self.bind_defined_params(&mut out);
        let (stmts, tail) = block_parts(self.tree.src, body);
        let tail = self.lower(
            &stmts,
            tail.map(Val::Source),
            &Rc::new(Vec::new()),
            &mut out,
        )?;
        let body = self.tree.block(&out, Some(tail));
        Ok((pat, body))
    }

    /// `p = arguments#.p;` for each parameter that no state holds a field
    /// of (see [`Lowering::param_defined`]) and that a binding of the body
    /// hides, so that the body cannot read it through the arguments.
    fn bind_defined_params(&mut self, out: &mut Vec<StmtId>) {
        for index in 0..self.params.len() {
            if !self.param_defined(index)
                || self
                    .params
                    .get(index)
                    .is_some_and(|param| self.through_defined.contains(param))
            {
                continue;
            }
            let (Some(param), Some(level)) = (
                self.params.get(index).copied(),
                self.param_levels.get(index).copied(),
            ) else {
                continue;
            };
            let zero = self.params_zero.get(index).copied().unwrap_or(false);
            let ty = match self.param_types.get(index).copied().flatten() {
                Some(ty) if !zero => {
                    let reach = self.params_reach();
                    let ty = self.core_of(ty, level, reach);
                    Some(self.tree.marked(Mark::Zero, ty))
                }
                _ => None,
            };
            let value = self.arg_of(param);
            let pat = self.tree.pat_name(param);
            out.push(self.tree.let_stmt(pat, ty, value, None));
        }
    }

    /// `.Reflexivity = held#.field;`: an equation of what is held, matched.
    fn held_refl(&mut self, field: &str) -> StmtId {
        let refl = self.tree.pat_ctor("Reflexivity", &[]);
        let held = self.tree.name("held#");
        let value = self.tree.field(held, field);
        self.tree.let_stmt(refl, None, value, None)
    }

    /// `.Reflexivity = held#.f#i;` for each parameter kept equal to its argument,
    /// in the order of the parameters.
    fn held_refls(&mut self, values: &[Option<Symbol>], out: &mut Vec<StmtId>) {
        for name in self.held_names(values) {
            out.push(self.held_refl(&name));
        }
    }

    /// `.Reflexivity = name;`.
    fn refl(&mut self, name: &str) -> StmtId {
        let refl = self.tree.pat_ctor("Reflexivity", &[]);
        let value = self.tree.name(name);
        self.tree.let_stmt(refl, None, value, None)
    }

    /// `{ match name { } }`: a branch that the equation it binds refutes.
    fn refuted(&mut self, name: &str) -> ExprId {
        let scrutinee = self.tree.name(name);
        let none = self.tree.matching(scrutinee, &[]);
        self.tree.block(&[], Some(none))
    }

    /// The statements of a block and its tail, written to `out`, cut at each
    /// `await`; the value is the tail of what was written. `rest` is where the
    /// value of the block goes.
    fn lower(
        &mut self,
        stmts: &[StmtId],
        tail: Option<Val>,
        rest: &Rc<Vec<Frame>>,
        out: &mut Vec<StmtId>,
    ) -> Elab<'r, ExprId> {
        for (at, stmt) in stmts.iter().enumerate() {
            let after: Vec<StmtId> = stmts.get(at + 1..).unwrap_or_default().to_vec();
            let source_tail = match tail {
                Some(Val::Source(id)) => Some(id),
                _ => None,
            };
            match shape(self.tree.src, *stmt) {
                Shape::Plain => match self.frame_stmts.get(stmt).copied() {
                    Some(k) => {
                        let span = self.tree.span;
                        self.tree.span = self.tree.src.stmt_span(*stmt);
                        self.frame_binding(*stmt, k, out)?;
                        self.tree.span = span;
                    }
                    None => {
                        let copied = self.plain_stmt(*stmt, rest)?;
                        out.push(copied);
                    }
                },
                Shape::Await(node, binding, around) => {
                    let cont = Cont {
                        binding,
                        around,
                        stmts: after,
                        tail: source_tail,
                        rest: rest.clone(),
                    };
                    return self.suspend(node, cont, out);
                }
                Shape::Match(bind, scrutinee, branches) => {
                    let mut frames = vec![Frame {
                        bind,
                        stmts: after,
                        tail: source_tail,
                        looped: None,
                    }];
                    frames.extend(rest.iter().cloned());
                    return self.cut_match(scrutinee, branches, &Rc::new(frames));
                }
                Shape::Block(bind, block) => {
                    let mut frames = vec![Frame {
                        bind,
                        stmts: after,
                        tail: source_tail,
                        looped: None,
                    }];
                    frames.extend(rest.iter().cloned());
                    let (inner, inner_tail) = block_parts(self.tree.src, block);
                    return self.lower(&inner, inner_tail.map(Val::Source), &Rc::new(frames), out);
                }
                Shape::Loop(bind, looped) => {
                    let mut frames = vec![Frame {
                        bind,
                        stmts: after,
                        tail: source_tail,
                        looped: None,
                    }];
                    frames.extend(rest.iter().cloned());
                    return self.enter_loop(looped, &Rc::new(frames), out);
                }
                Shape::Misplaced(node) => return Err(misplaced(self.ctx, node)),
            }
        }
        // `self(...)` where the body of a loop that holds an `await` ends,
        // or a call of the label of one around it.
        if let Some(Val::Source(id)) = tail
            && let Some((at, args)) = self.loop_called(id, rest)
            && let Some(frame) = rest.get(at)
            && let Some((looped, within)) = frame.looped
        {
            let list: Vec<Arg> = self.tree.src.args(args).to_vec();
            let mut copied = Vec::with_capacity(list.len() + 1);
            for arg in list {
                let value = self.copy_expr(arg.value)?;
                copied.push(Arg {
                    name: arg.name,
                    value,
                });
            }
            let head = match within {
                Within::Inside(_) => self.tree.expr(Expr::SelfFn),
                Within::Around(label) => self.tree.expr(Expr::Name(label)),
                // The next turn is the loop's part, from the values `self`
                // gives (`lang.md` 2.5).
                Within::Called(number) => {
                    let after: Rc<Vec<Frame>> =
                        Rc::new(rest.get(at + 1..).unwrap_or_default().to_vec());
                    return self.call_loop(number, looped, &after, copied, true, out);
                }
            };
            // What each cell in the frame holds at the next turn.
            for k in self.frame_cells_live_at(looped) {
                let Some(cell) = self.frame_cells.get(k).and_then(|cell| cell.sym) else {
                    continue;
                };
                let value = self.tree.name_of(cell);
                copied.push(self.tree.arg(Some(&format!("fc#{k}")), value));
            }
            let args = self.tree.out.add_args(&copied);
            return Ok(self.tree.expr(Expr::Call { head, args }));
        }
        match tail {
            Some(Val::Source(id))
                if matches!(self.tree.src.expr(id), Expr::Loop(data) if loop_starts_clear(self.tree.src, *data))
                    && first_await(self.tree.src, lus_syntax::ast::NodeId::Expr(id)).is_some() =>
            {
                self.enter_loop(id, rest, out)
            }
            Some(Val::Source(id)) if await_around(self.tree.src, id).is_some() => {
                let Some((node, around)) = await_around(self.tree.src, id) else {
                    return Err(never(self.ctx, id, "an `await` that is no `await`"));
                };
                let cont = Cont {
                    binding: Binding::Tail,
                    around,
                    stmts: Vec::new(),
                    tail: None,
                    rest: rest.clone(),
                };
                self.suspend(node, cont, out)
            }
            Some(Val::Source(id))
                if first_await(self.tree.src, lus_syntax::ast::NodeId::Expr(id)).is_some() =>
            {
                match *self.tree.src.expr(id) {
                    Expr::Match {
                        scrutinee,
                        branches,
                    } if first_await(self.tree.src, lus_syntax::ast::NodeId::Expr(scrutinee))
                        .is_none() =>
                    {
                        self.cut_match(scrutinee, branches, rest)
                    }
                    Expr::Block { .. } => {
                        let (inner, inner_tail) = block_parts(self.tree.src, id);
                        self.lower(&inner, inner_tail.map(Val::Source), rest, out)
                    }
                    _ => Err(misplaced(
                        self.ctx,
                        first_await(self.tree.src, lus_syntax::ast::NodeId::Expr(id)).unwrap_or(id),
                    )),
                }
            }
            // A `match` with no `await` whose branches start a loop written
            // again: each `self` there hands on `from#`, so each branch is
            // lowered as a tail, as one with an `await` is.
            Some(Val::Source(id))
                if rest.iter().any(|frame| frame.looped.is_some())
                    && let Expr::Match {
                        scrutinee,
                        branches,
                    } = *self.tree.src.expr(id)
                    && calls_a_loop(self.tree.src, id) =>
            {
                self.cut_match(scrutinee, branches, rest)
            }
            _ => self.flow(tail, rest, out),
        }
    }

    /// The value of a block given to the frames outside: bound as the first
    /// one binds it, and its statements after; or, with no frame left, the
    /// result.
    fn flow(
        &mut self,
        tail: Option<Val>,
        rest: &Rc<Vec<Frame>>,
        out: &mut Vec<StmtId>,
    ) -> Elab<'r, ExprId> {
        let Some((frame, outer)) = rest.split_first() else {
            return self.done(tail, out);
        };
        // A value at the end of the body of a loop leaves it: what follows
        // the loop runs with it, inside the loop the step writes.
        if frame.looped.is_some() {
            return self.flow(tail, &Rc::new(outer.to_vec()), out);
        }
        let value = match tail {
            Some(Val::Source(id)) => Some(self.copy_expr(id)?),
            Some(Val::Made(id)) => Some(id),
            None => None,
        };
        match (frame.bind, value) {
            (Some((pat, ty)), Some(value)) => {
                let pat = self.copy_pat(pat)?;
                let ty = match ty {
                    Some(ty) => Some(self.copy_expr(ty)?),
                    None => None,
                };
                out.push(self.tree.let_stmt(pat, ty, value, None));
            }
            (Some((pat, _)), None) => {
                // A block with no value bound to a pattern: what the checker
                // says of it, it says of the program's text.
                let pat = self.copy_pat(pat)?;
                let unit = self.tree.block(&[], None);
                out.push(self.tree.let_stmt(pat, None, unit, None));
            }
            (None, Some(value)) => out.push(self.tree.expr_stmt(value)),
            (None, None) => {}
        }
        let outer = Rc::new(outer.to_vec());
        let tail = frame.tail.map(Val::Source);
        let stmts = frame.stmts.clone();
        self.lower(&stmts, tail, &outer, out)
    }

    /// The end of the body: the result bound, written to its slot, and
    /// `.Done`. The result is bound first, as the plain function binds it: a
    /// write names the value it writes in the type of the access it gives
    /// back, and a value that runs an action, as a loop that carries a token
    /// does, is no term there (rule 6 of `lang.md` 1.3).
    fn done(&mut self, tail: Option<Val>, out: &mut Vec<StmtId>) -> Elab<'r, ExprId> {
        let value = match tail {
            Some(Val::Source(id)) => self.copy_expr(id)?,
            Some(Val::Made(id)) => id,
            None => self.tree.block(&[], None),
        };
        // `result#: name#Output(arguments#) = ...;`: a tuple takes its type from
        // where it stands.
        let ty = self.names.map(|names| self.output_at(&names));
        let pat = self.tree.pat_named("result#");
        out.push(self.tree.let_stmt(pat, ty, value, None));
        // Each cell of the frame ends here, as the cell of a local ends at
        // the `}` of its scope: `.Uninitialized`, by the moves any request that asks
        // `.Uninitialized` makes, `gather` among them (`lang.md` 2.10, 4.6). Each
        // is asked in a statement of its own, where a move can be written.
        for k in 0..self.frame_cells.len() {
            let place = self.frame_place(k);
            let address = self.tree.expr(Expr::AddressOf(place));
            let emptied = self.tree.path(&["std", "driver", "emptied"]);
            let arg = self.tree.arg(Some("at"), address);
            let call = self.tree.call(emptied, &[arg]);
            out.push(self.tree.expr_stmt(call));
        }
        let value = self.tree.name("result#");
        let at = self.tree.name("out#");
        let slot = self.tree.expr(Expr::Deref(at));
        out.push(self.tree.write(slot, value));
        // `.Done`: the cell and the slots, every mail empty, are found.
        let done = self.tree.ctor("Done");
        let whole = self.tree.name("whole#");
        Ok(self.ok_step(done, whole))
    }

    /// `.Ok(value = (next = next, after = after))`: the tokens and the cell
    /// are found (`lang.md` 2.5).
    fn ok_step(&mut self, next: ExprId, after: ExprId) -> ExprId {
        let fields = [
            self.tree.arg(Some("next"), next),
            self.tree.arg(Some("after"), after),
        ];
        let tuple = self.tree.tuple(&fields);
        let ok = self.tree.ctor("Ok");
        let arg = self.tree.arg(Some("value"), tuple);
        self.tree.call(ok, &[arg])
    }

    /// A `match` with an `await` in a branch: each branch cut, with the
    /// frames outside written after it.
    fn cut_match(
        &mut self,
        scrutinee: ExprId,
        branches: Range<Branch>,
        rest: &Rc<Vec<Frame>>,
    ) -> Elab<'r, ExprId> {
        let scrutinee = self.copy_expr(scrutinee)?;
        self.cut_match_on(scrutinee, branches, rest)
    }

    /// The same, on a scrutinee written already.
    fn cut_match_on(
        &mut self,
        scrutinee: ExprId,
        branches: Range<Branch>,
        rest: &Rc<Vec<Frame>>,
    ) -> Elab<'r, ExprId> {
        let list: Vec<Branch> = self.tree.src.branches(branches).to_vec();
        let mut cut = Vec::with_capacity(list.len());
        for branch in list {
            let pat = self.copy_pat(branch.pat)?;
            let (stmts, tail) = block_parts(self.tree.src, branch.body);
            let mut out = Vec::new();
            let tail = self.lower(&stmts, tail.map(Val::Source), rest, &mut out)?;
            let body = self.tree.block(&out, Some(tail));
            cut.push((pat, body));
        }
        Ok(self.tree.matching(scrutinee, &cut))
    }

    /// The frame of the loop a call in tail position starts again, and its
    /// arguments: `self(...)` is the innermost loop's, and the label of a
    /// loop is that loop's (`lang.md` 2.14).
    fn loop_called(&self, call: ExprId, rest: &[Frame]) -> Option<(usize, Range<Arg>)> {
        let Expr::Call { head, args } = *self.tree.src.expr(call) else {
            return None;
        };
        let label = match *self.tree.src.expr(head) {
            Expr::SelfFn => None,
            Expr::Name(name) => Some(name.sym),
            _ => return None,
        };
        let at = rest.iter().position(|frame| {
            frame.looped.is_some_and(|(looped, _)| match label {
                None => true,
                Some(label) => match *self.tree.src.expr(looped) {
                    Expr::Loop(id) => self
                        .tree
                        .src
                        .loop_data(id)
                        .and_then(|data| data.label)
                        .is_some_and(|written| written.sym == label),
                    _ => false,
                },
            })
        })?;
        Some((at, args))
    }

    /// A statement with no `await`. The branches after `else` of a binding
    /// with exits end the block (`lang.md` 2.7), so their values go to the
    /// frames outside, as the block's own would.
    fn plain_stmt(&mut self, stmt: StmtId, rest: &Rc<Vec<Frame>>) -> Elab<'r, StmtId> {
        let Stmt::Let {
            pat,
            ty,
            value,
            exits: Some(exits),
        } = *self.tree.src.stmt(stmt)
        else {
            return self.copy_stmt(stmt);
        };
        let pat = self.copy_pat(pat)?;
        let ty = match ty {
            Some(ty) => Some(self.copy_expr(ty)?),
            None => None,
        };
        let value = self.copy_expr(value)?;
        let exits = self.exit_branches(exits, rest)?;
        Ok(self.tree.let_stmt(pat, ty, value, Some(exits)))
    }

    /// The branches after `else` of a binding, each with its value given to
    /// the frames outside.
    fn exit_branches(
        &mut self,
        exits: Range<Branch>,
        rest: &Rc<Vec<Frame>>,
    ) -> Elab<'r, Range<Branch>> {
        let list: Vec<Branch> = self.tree.src.branches(exits).to_vec();
        let mut cut = Vec::with_capacity(list.len());
        for branch in list {
            let pat = self.copy_pat(branch.pat)?;
            let (stmts, tail) = block_parts(self.tree.src, branch.body);
            let mut out = Vec::new();
            let tail = self.lower(&stmts, tail.map(Val::Source), rest, &mut out)?;
            let body = self.tree.block(&out, Some(tail));
            cut.push(Branch { pat, body });
        }
        Ok(self.tree.out.add_branches(&cut))
    }

    fn copy_stmt(&mut self, stmt: StmtId) -> Elab<'r, StmtId> {
        self.tree
            .copy_stmt(stmt)
            .map_err(|Misplaced(at)| misplaced(self.ctx, at))
    }

    fn copy_expr(&mut self, expr: ExprId) -> Elab<'r, ExprId> {
        self.tree
            .copy_expr(expr)
            .map_err(|Misplaced(at)| misplaced(self.ctx, at))
    }

    fn copy_pat(&mut self, pat: PatId) -> Elab<'r, PatId> {
        self.tree
            .copy_pat(pat)
            .map_err(|Misplaced(at)| misplaced(self.ctx, at))
    }
}

/// The first name in front of `done` in a type `Host(append(ran, ...))`
/// written in the source: the trace a loop carries.
fn trace_front(src: &Ast, ty: ExprId) -> Option<Symbol> {
    let Expr::Call { args, .. } = *src.expr(ty) else {
        return None;
    };
    let trace = src.args(args).first()?.value;
    let Expr::Call { head, args } = *src.expr(trace) else {
        return None;
    };
    if !matches!(src.expr(head), Expr::Name(_)) {
        return None;
    }
    match *src.expr(src.args(args).first()?.value) {
        Expr::Name(name) => Some(name.sym),
        _ => None,
    }
}

/// The number of a part that runs after an `await` or a loop: at most
/// `MACHINE_LIMIT`, which a `u16` holds.
fn part_number(at: usize) -> u16 {
    u16::try_from(at).unwrap_or(u16::MAX)
}

/// The number of the state a branch of the step resumes, read off its
/// pattern: `.Await3` is the third.
fn branch_number<'r>(
    lowering: &Lowering<'_, '_, '_, '_, 'r>,
    branch: (PatId, ExprId),
) -> (usize, (PatId, ExprId)) {
    let at = match *lowering.tree.out.pat(branch.0) {
        Pat::Ctor { name, .. } => lowering
            .text(name.sym)
            .strip_prefix("Await")
            .and_then(|digits| digits.parse::<usize>().ok())
            .unwrap_or(0),
        _ => 0,
    };
    (at, branch)
}

/// The statements and the tail of a block.
fn block_parts(src: &Ast, block: ExprId) -> (Vec<StmtId>, Option<ExprId>) {
    match *src.expr(block) {
        Expr::Block { stmts, tail } => (src.stmt_list(stmts).to_vec(), tail),
        _ => (Vec::new(), Some(block)),
    }
}

/// The first `await` of a block that stands where no state can, as the cut
/// of the step reads the block: as the value of a statement or the tail, or
/// in a branch of a `match` that is one.
fn misplaced_await(src: &Ast, block: ExprId) -> Option<ExprId> {
    use lus_syntax::ast::NodeId;
    let (stmts, tail) = block_parts(src, block);
    for stmt in stmts {
        match shape(src, stmt) {
            Shape::Plain => {}
            Shape::Await(_, _, around) => {
                let branches = around.matched.map(|branches| src.branches(branches));
                for branch in branches.unwrap_or_default() {
                    if let Some(at) = misplaced_await(src, branch.body) {
                        return Some(at);
                    }
                }
            }
            Shape::Match(_, _, branches) => {
                for branch in src.branches(branches) {
                    if let Some(at) = misplaced_await(src, branch.body) {
                        return Some(at);
                    }
                }
            }
            Shape::Block(_, block) => {
                if let Some(at) = misplaced_await(src, block) {
                    return Some(at);
                }
            }
            Shape::Loop(_, looped) => {
                if let Some(at) = misplaced_in_loop(src, looped) {
                    return Some(at);
                }
            }
            Shape::Misplaced(at) => return Some(at),
        }
    }
    let tail = tail?;
    if let Some((_, around)) = await_around(src, tail) {
        let branches = around.matched.map(|branches| src.branches(branches));
        return branches
            .unwrap_or_default()
            .iter()
            .find_map(|branch| misplaced_await(src, branch.body));
    }
    match *src.expr(tail) {
        Expr::Match {
            scrutinee,
            branches,
        } if first_await(src, NodeId::Expr(scrutinee)).is_none() => src
            .branches(branches)
            .iter()
            .find_map(|branch| misplaced_await(src, branch.body)),
        Expr::Block { .. } => misplaced_await(src, tail),
        Expr::Loop(data) if loop_starts_clear(src, data) => misplaced_in_loop(src, tail),
        _ => first_await(src, NodeId::Expr(tail)),
    }
}

/// A name that the code after a loop holding an `await` binds or reads,
/// and that the loop binds too: a state, a name a pattern of its body binds,
/// or a binder of a function in it (`lang.md` 2.5). The code after a loop is
/// the rest of each block around it, up to the body, and the pattern of the
/// binding the loop is the value of.
fn loop_name_after(src: &Ast, body: ExprId) -> Option<(ExprId, Ident)> {
    use lus_syntax::ast::NodeId;
    let mut parents: BTreeMap<NodeId, NodeId> = BTreeMap::new();
    let mut loops = Vec::new();
    let mut todo = vec![NodeId::Expr(body)];
    let mut kids = Vec::new();
    while let Some(node) = todo.pop() {
        if let NodeId::Expr(id) = node
            && matches!(src.expr(id), Expr::Loop(_))
            && first_await(src, node).is_some()
        {
            loops.push(id);
        }
        src.children_into(node, &mut kids);
        for child in kids.drain(..) {
            parents.insert(child, node);
            todo.push(child);
        }
    }
    for looped in loops {
        let bound = bound_in(src, looped);
        let mut after = Vec::new();
        let mut node = NodeId::Expr(looped);
        while let Some(parent) = parents.get(&node).copied() {
            match parent {
                NodeId::Expr(id) if matches!(src.expr(id), Expr::Block { .. }) => {
                    src.children_into(parent, &mut kids);
                    if let Some(place) = kids.iter().position(|kid| *kid == node) {
                        after.extend(kids.iter().skip(place + 1).copied());
                    }
                    kids.clear();
                }
                NodeId::Stmt(id) => {
                    if let Stmt::Let { pat, .. } = *src.stmt(id) {
                        after.push(NodeId::Pat(pat));
                    }
                }
                _ => {}
            }
            if parent == NodeId::Expr(body) {
                break;
            }
            node = parent;
        }
        let mut first: Option<Ident> = None;
        let mut todo = after;
        while let Some(node) = todo.pop() {
            let named = match node {
                NodeId::Expr(id) => match *src.expr(id) {
                    Expr::Name(name) => Some(name),
                    _ => None,
                },
                NodeId::Pat(id) => match *src.pat(id) {
                    Pat::Name(name) | Pat::As { name, .. } => Some(name),
                    _ => None,
                },
                _ => None,
            };
            if let Some(name) = named.filter(|name| bound.contains(&name.sym))
                && first.is_none_or(|seen| name.span.start < seen.span.start)
            {
                first = Some(name);
            }
            src.children_into(node, &mut todo);
        }
        if let Some(name) = first {
            return Some((looped, name));
        }
    }
    None
}

/// The first `await` of a loop's body that stands where no state can.
fn misplaced_in_loop(src: &Ast, looped: ExprId) -> Option<ExprId> {
    let Expr::Loop(data) = *src.expr(looped) else {
        return None;
    };
    let body = src.loop_data(data)?.body;
    misplaced_await(src, body)
}

/// The first `await` under a node, in the order of the source.
fn first_await(src: &Ast, node: lus_syntax::ast::NodeId) -> Option<ExprId> {
    let mut todo = vec![node];
    let mut kids = Vec::new();
    while let Some(node) = todo.pop() {
        if let lus_syntax::ast::NodeId::Expr(id) = node
            && matches!(src.expr(id), Expr::Await(_))
        {
            return Some(id);
        }
        src.children_into(node, &mut kids);
        todo.extend(kids.drain(..).rev());
    }
    None
}

/// Whether a node calls `self` of the loop around it: a function or a loop
/// written inside has `self`s of its own.
fn calls_a_loop(src: &Ast, node: ExprId) -> bool {
    let mut todo = vec![lus_syntax::ast::NodeId::Expr(node)];
    while let Some(node) = todo.pop() {
        if let lus_syntax::ast::NodeId::Expr(id) = node
            && let Expr::Call { head, .. } = *src.expr(id)
            && matches!(src.expr(head), Expr::SelfFn)
        {
            return true;
        }
        if let lus_syntax::ast::NodeId::Expr(id) = node
            && matches!(src.expr(id), Expr::Function(_) | Expr::Loop(_))
        {
            continue;
        }
        src.children_into(node, &mut todo);
    }
    false
}

/// How a statement holds an `await`.
fn shape(src: &Ast, stmt: StmtId) -> Shape {
    use lus_syntax::ast::NodeId;
    let Some(first) = first_await(src, NodeId::Stmt(stmt)) else {
        return Shape::Plain;
    };
    let exits_clear = |exits: Option<Range<Branch>>| {
        exits.is_none_or(|exits| {
            src.branches(exits)
                .iter()
                .all(|branch| first_await(src, NodeId::Expr(branch.body)).is_none())
        })
    };
    match *src.stmt(stmt) {
        Stmt::Let {
            pat,
            ty,
            value,
            exits,
        } => match (await_around(src, value), *src.expr(value)) {
            (Some((node, around)), _)
                if exits_clear(exits) && (around.matched.is_none() || exits.is_none()) =>
            {
                Shape::Await(node, Binding::Let(pat, ty, exits), around)
            }
            (
                _,
                Expr::Match {
                    scrutinee,
                    branches,
                },
            ) if exits.is_none() && first_await(src, NodeId::Expr(scrutinee)).is_none() => {
                Shape::Match(Some((pat, ty)), scrutinee, branches)
            }
            (_, Expr::Block { .. }) if exits.is_none() => Shape::Block(Some((pat, ty)), value),
            (_, Expr::Loop(data)) if exits.is_none() && loop_starts_clear(src, data) => {
                Shape::Loop(Some((pat, ty)), value)
            }
            _ => Shape::Misplaced(first),
        },
        Stmt::Expr(value) => match (await_around(src, value), *src.expr(value)) {
            (Some((node, around)), _) => Shape::Await(node, Binding::Expr, around),
            (
                _,
                Expr::Match {
                    scrutinee,
                    branches,
                },
            ) if first_await(src, NodeId::Expr(scrutinee)).is_none() => {
                Shape::Match(None, scrutinee, branches)
            }
            (_, Expr::Block { .. }) => Shape::Block(None, value),
            (_, Expr::Loop(data)) if loop_starts_clear(src, data) => Shape::Loop(None, value),
            _ => Shape::Misplaced(first),
        },
        _ => Shape::Misplaced(first),
    }
}

/// Whether the first values of a loop's states hold no `await`: only its
/// body may stop.
fn loop_starts_clear(src: &Ast, data: lus_syntax::ast::LoopId) -> bool {
    let Some(data) = src.loop_data(data) else {
        return false;
    };
    src.loop_states(data.states).iter().all(|state| {
        state
            .start
            .is_none_or(|start| first_await(src, lus_syntax::ast::NodeId::Expr(start)).is_none())
    })
}

impl<'r> Lowering<'_, '_, '_, '_, 'r> {
    /// The number of an `await` of the program.
    fn number(&self, node: ExprId) -> Elab<'r, usize> {
        self.numbers
            .get(&node)
            .copied()
            .ok_or_else(|| never(self.ctx, node, "an `await` with no number"))
    }

    /// An `await` reached: its state planned when it is reached first, and
    /// the stop written: the request bound, the state written to the frame,
    /// and the request handed up.
    fn suspend(&mut self, node: ExprId, cont: Cont, out: &mut Vec<StmtId>) -> Elab<'r, ExprId> {
        let at = self.number(node)?;
        let Expr::Await(request) = *self.tree.src.expr(node) else {
            return Err(never(self.ctx, node, "an `await` that is no `await`"));
        };
        let stop = match self.conts.get(&at) {
            Some((_, stop, _)) => stop.clone(),
            None => {
                let stop = self.stop_of(at, node, &cont)?;
                self.conts.insert(at, (cont.clone(), stop.clone(), node));
                self.waiting.push(at);
                stop
            }
        };
        let span = self.tree.span;
        self.tree.span = self.tree.src.expr_span(node);
        if let Some(machine) = stop.child {
            // `.Future(arguments = a#k, same = e#k) = fut; .Reflexivity = e#k;`: the
            // future taken apart, its arguments the ones its type names
            // (`lang.md` 2.5).
            let future = self
                .tree
                .copy_expr(request)
                .map_err(|Misplaced(at)| misplaced(self.ctx, at))?;
            let parts = ["arguments", "same"]
                .iter()
                .zip([format!("a#{at}"), format!("e#{at}")])
                .map(|(field, name)| (self.tree.sym(field), self.tree.pat_named(&name)))
                .collect::<Vec<_>>();
            let pat = self.tree.pat_ctor("Future", &parts);
            out.push(self.tree.let_stmt(pat, None, future, None));
            out.push(self.refl(&format!("e#{at}")));
            // The code after it is the one this path reaches: in a later turn
            // of a loop written where a stop resumes, its frames are those of
            // that loop, not of the path that first reached the `await`.
            let tail = self.step_child(at, machine, true, &cont, out)?;
            self.tree.span = span;
            return Ok(tail);
        }
        let value = self
            .tree
            .request_value(at, request, out)
            .map_err(|Misplaced(at)| misplaced(self.ctx, at))?;
        if stop.unseen {
            let tail = self.ask_unseen(at, &stop, value, out)?;
            self.tree.span = span;
            return Ok(tail);
        }
        if self.in_state.contains(&at) {
            let tail = self.ask_in_state(at, &stop, value, out)?;
            self.tree.span = span;
            return Ok(tail);
        }
        let after = self.write_state(at, &stop, out)?;
        let next = self.ask(at, value, out)?;
        let tail = self.ok_step(next, after);
        self.tree.span = span;
        Ok(tail)
    }

    /// The stop of the `await` numbered `at`, whose mail lies in its own
    /// constructor of the frame: the mail of the request at its kind, which
    /// the code shows, the state written whole with it, and the wait handed
    /// up with the mail's address. The access to the mail is cut from the
    /// access to the state, which `std.driver.stated` asks at the frame so
    /// that the frame states the constructor (`lang.md` 2.5, 2.10, 4.11):
    ///
    /// ```text
    /// (mail = mail#k, same = ms#k) = std.driver.asked(want = <request>, K = .K);
    /// .Reflexivity = ms#k;
    /// written#: name#State(args#) = .State(frame = .AwaitN(fm# = mail#k, ...), ...);
    /// mut at#.state = written#;
    /// std.driver.stated(at = at#.state.frame.pointer);
    /// .Wait(kind = .K, box = at#.state.frame.fm#.pointer)
    /// ```
    ///
    /// The equation makes the mail the request at its kind, so the wait is
    /// at the request `name#Asks` names.
    fn ask_in_state(
        &mut self,
        at: usize,
        stop: &Stop,
        request: ExprId,
        out: &mut Vec<StmtId>,
    ) -> Elab<'r, ExprId> {
        let kind = self.kind_at(at)?;
        let asked = self.tree.path(&["std", "driver", "asked"]);
        // A bare name of the entry's own name fills it by that name
        // (`lang.md` 2.13): a local `want` is given as `want`.
        let named = match *self.tree.out.tree().expr(request) {
            Expr::Name(name) => self.tree.interner.get(name.sym) != "want",
            _ => true,
        };
        let kind_value = self.tree.ctor(&kind);
        let list = [
            self.tree.arg(named.then_some("want"), request),
            self.tree.arg(Some("K"), kind_value),
        ];
        let call = self.tree.call(asked, &list);
        let mail_sym = self.tree.sym("mail");
        let same_sym = self.tree.sym("same");
        let mail = self.tree.pat_named(&format!("mail#{at}"));
        let same = self.tree.pat_named(&format!("ms#{at}"));
        let pat = self
            .tree
            .pat_tuple(&[(Some(mail_sym), mail), (Some(same_sym), same)]);
        out.push(self.tree.let_stmt(pat, None, call, None));
        out.push(self.refl(&format!("ms#{at}")));
        let after = self.write_state(at, stop, out)?;
        if let Some(cut) = self.slots_stated(stop) {
            out.push(cut);
        }
        let kind_value = self.tree.ctor(&kind);
        let mail = self.stop_mail_address();
        let list = [
            self.tree.arg(Some("kind"), kind_value),
            self.tree.arg(Some("box"), mail),
        ];
        let wait = self.tree.ctor("Wait");
        let next = self.tree.call(wait, &list);
        Ok(self.ok_step(next, after))
    }

    /// `at#.state.frame.fm#.pointer`: the address of the mail of the stop the
    /// state is at, a field of its constructor (`lang.md` 2.10).
    fn stop_mail_address(&mut self) -> ExprId {
        let base = self.tree.name("at#");
        let state = self.tree.field(base, "state");
        let frame = self.tree.field(state, "frame");
        let mail = self.tree.field(frame, STOP_MAIL);
        self.tree.expr(Expr::AddressOf(mail))
    }

    /// `std.driver.stated(at = at#.state.frame.pointer);`: the access to the
    /// frame of the state written whole, asked as it is, so that it states
    /// the constructor and a field of it has an address, and is cut by
    /// field where the state is held cut (`lang.md` 2.10).
    fn state_stated(&mut self) -> StmtId {
        self.stated_at("at#")
    }

    /// The same, of the frame at the address of that name.
    fn stated_at(&mut self, frame: &str) -> StmtId {
        let stated = self.tree.path(&["std", "driver", "stated"]);
        let base = self.tree.name(frame);
        let state = self.tree.field(base, "state");
        let frame = self.tree.field(state, "frame");
        let address = self.tree.expr(Expr::AddressOf(frame));
        let arg = self.tree.arg(Some("at"), address);
        let call = self.tree.call(stated, &[arg]);
        self.tree.expr_stmt(call)
    }

    /// The stop of an `await` on a request whose operation the code does
    /// not show: the request taken apart with the equation of its kind to
    /// its parts, then a `match` on its operation, with a branch for each
    /// kind. The match makes the operation its constructor in the whole
    /// branch, so the equation is the one the state keeps there. Each
    /// branch writes the state with the kind, writes the request into the
    /// mail of that kind, and hands up its wait (`lang.md` 2.5, 2.6).
    ///
    /// ```text
    /// (op = fo#k, bound = ob#k, same = fq#k) = std.driver.split_request(want = <request>);
    /// match fo#k {
    ///     .K(f = o#0, ...) {
    ///         mut at#.state = .State(frame = .AwaitN(..., fk#k = .K, fo#k = .K(f = o#0, ...), fb#k = ob#k, fq#k = fq#k), ...);
    ///         (access = asking#) = std.driver.ask(want = .Request(op = .K(f = o#0, ...), bound = ob#k), box = at#.slots.m#K.pointer);
    ///         .Ok(value = (next = .Wait(kind = .K, box = at#.slots.m#K.pointer, access = asking#), after = ...))
    ///     }
    ///     ...
    /// }
    /// ```
    fn ask_unseen(
        &mut self,
        at: usize,
        stop: &Stop,
        request: ExprId,
        out: &mut Vec<StmtId>,
    ) -> Elab<'r, ExprId> {
        let op_name = format!("fo#{at}");
        let bound_name = format!("ob#{at}");
        let same_name = format!("fq#{at}");
        let bound = self.tree.sym(&bound_name);
        let split = self.tree.path(&["std", "driver", "split_request"]);
        let arg = self.tree.arg(Some("want"), request);
        let call = self.tree.call(split, &[arg]);
        let labels = [
            ("operation", &op_name),
            ("bound", &bound_name),
            ("same", &same_name),
        ];
        let parts: Vec<(Option<Symbol>, PatId)> = labels
            .iter()
            .map(|(label, name)| (Some(self.tree.sym(label)), self.tree.pat_named(name)))
            .collect();
        let pat = self.tree.pat_tuple(&parts);
        out.push(self.tree.let_stmt(pat, None, call, None));
        let mut arms = Vec::new();
        for (kind, labels) in self.ops.clone() {
            let fields: Vec<(Symbol, Symbol)> = labels
                .iter()
                .enumerate()
                .map(|(number, label)| (*label, self.tree.sym(&format!("o#{number}"))))
                .collect();
            let parts: Vec<(Symbol, PatId)> = fields
                .iter()
                .map(|(label, local)| (*label, self.tree.pat_name(*local)))
                .collect();
            let pat = self.tree.pat_ctor(&kind, &parts);
            let asked = Asked {
                at,
                kind: kind.clone(),
                fields,
                bound,
            };
            self.asked = Some(asked.clone());
            let mut out = Vec::new();
            let after = self.write_state(at, stop, &mut out);
            self.asked = None;
            let after = after?;
            let op = self.op_value(&asked);
            let bound = self.tree.name_of(bound);
            let list = [
                self.tree.arg(Some("operation"), op),
                self.tree.arg(Some("bound"), bound),
            ];
            let ctor = self.tree.ctor("Request");
            let value = self.tree.call(ctor, &list);
            let next = self.ask_kind(&kind, value, &mut out)?;
            let tail = self.ok_step(next, after);
            arms.push((pat, self.tree.block(&out, Some(tail))));
        }
        let op = self.tree.name(&op_name);
        Ok(self.tree.matching(op, &arms))
    }

    /// The request of the `await` numbered `at` written into the empty mail
    /// of its kind, its tag and the fields of its operation, and the wait
    /// handed up with the kind, the mail and the access to it, which names
    /// the request (`lang.md` 4.11):
    ///
    /// ```text
    /// (access = asking#) = std.driver.ask(want = <request>, box = at#.slots.m#K.pointer);
    /// .Wait(kind = .K, box = at#.slots.m#K.pointer, access = asking#)
    /// ```
    ///
    /// The empty access is cut from the record of slots, where it is found.
    fn ask(&mut self, at: usize, request: ExprId, out: &mut Vec<StmtId>) -> Elab<'r, ExprId> {
        let kind = self.kind_at(at)?;
        self.ask_kind(&kind, request, out)
    }

    /// The same, for a request of the kind `kind`.
    fn ask_kind(&mut self, kind: &str, request: ExprId, out: &mut Vec<StmtId>) -> Elab<'r, ExprId> {
        let kind = kind.to_string();
        let ask = self.tree.path(&["std", "driver", "ask"]);
        let mail = self.mail_address(&kind);
        // A bare name of the entry's own name fills it by that name
        // (`lang.md` 2.13): a local `want` is given as `want`.
        let named = match *self.tree.out.tree().expr(request) {
            Expr::Name(name) => self.tree.interner.get(name.sym) != "want",
            _ => true,
        };
        let list = [
            self.tree.arg(named.then_some("want"), request),
            self.tree.arg(Some("box"), mail),
        ];
        let call = self.tree.call(ask, &list);
        let access_sym = self.tree.sym("access");
        let asking = self.tree.pat_named(ASKING);
        let pat = self.tree.pat_tuple(&[(Some(access_sym), asking)]);
        out.push(self.tree.let_stmt(pat, None, call, None));
        let kind_value = self.tree.ctor(&kind);
        let mail = self.mail_address(&kind);
        let asking = self.tree.name(ASKING);
        let list = [
            self.tree.arg(Some("kind"), kind_value),
            self.tree.arg(Some("box"), mail),
            self.tree.arg(Some("access"), asking),
        ];
        let wait = self.tree.ctor("Wait");
        Ok(self.tree.call(wait, &list))
    }

    /// The state a stop leaves, written to the cell, and the same state
    /// again as the state after. A fact the state keeps with no name is a
    /// hole decided where it stands (`lang.md` 3.1, "When"), bound once, so
    /// the cell and the state after hold the same proof.
    ///
    /// ```text
    /// h#i: <the fact> = _;
    /// mut at#.state = .State(...);
    /// ```
    fn write_state(&mut self, at: usize, stop: &Stop, out: &mut Vec<StmtId>) -> Elab<'r, ExprId> {
        self.decide_kept(stop, None, out)?;
        let state = self.state_value(at, stop)?;
        let at_cell = self.tree.name("at#");
        let target = self.tree.field(at_cell, "state");
        // A state that keeps a token or a value used once is bound once: the
        // write takes what it holds, and the state after names the same
        // value, not one made again of what is gone. So is one that keeps a
        // local with an address: a read of it uses the access of its cell.
        // So is one that holds its mail, which the access to the mail names.
        let linear = self.in_state.contains(&at)
            || stop.fields.iter().any(|field| {
                matches!(field.how, How::Kept(Held::Once | Held::Token))
                    || stop.seen.places.contains(&field.level)
                        && !matches!(field.how, How::Frame(_))
            });
        if linear {
            let ty = self.names.map(|names| self.state_at(&names));
            let pat = self.tree.pat_named(WRITTEN);
            out.push(self.tree.let_stmt(pat, ty, state, None));
            let value = self.tree.name(WRITTEN);
            out.push(self.tree.write(target, value));
            if !self.in_state.is_empty() {
                out.push(self.state_stated());
            }
            return Ok(self.tree.name(WRITTEN));
        }
        out.push(self.tree.write(target, state));
        if !self.in_state.is_empty() {
            out.push(self.state_stated());
        }
        self.state_value(at, stop)
    }

    /// The facts a stop keeps that the code where it stands holds by no
    /// name, each a hole decided there (`lang.md` 3.1, "When"), and that each
    /// cell of the frame it keeps is filled: `h#i: <the fact> = _;` and
    /// `hf#i: Filled(x) = _;`. With `by`, where a turn goes on to the next,
    /// a fact is read by the name `by` gives its level, or left to be found.
    fn decide_kept(
        &mut self,
        stop: &Stop,
        by: Option<&BTreeMap<u32, Symbol>>,
        out: &mut Vec<StmtId>,
    ) -> Elab<'r, ()> {
        let mut reach = (*self.user_reach(stop)).clone();
        if let Some(by) = by {
            for (level, name) in by {
                reach.insert(*level, Reach::Name(*name));
            }
        }
        let reach = Rc::new(reach);
        for (index, field) in stop.fields.iter().enumerate() {
            if field.how != How::Fact || field.user.is_some() || by.is_some() {
                continue;
            }
            let ty = self.core_of(field.ty, field.level, reach.clone());
            let hole = self.tree.expr(Expr::Hole);
            let pat = self.tree.pat_named(&format!("h#{index}"));
            out.push(self.tree.let_stmt(pat, Some(ty), hole, None));
        }
        // `hf#i: Filled(x) = _;` for each local whose cell is in the frame:
        // decided where the stop stands, from what the cell holds there.
        for (index, field) in stop.fields.iter().enumerate() {
            let How::Frame(k) = field.how else {
                continue;
            };
            let local = self.frame_name(field, k);
            let head = self.tree.name("Filled");
            let of = self.tree.name_of(local);
            let arg = self.tree.arg(None, of);
            let ty = self.tree.call(head, &[arg]);
            let hole = self.tree.expr(Expr::Hole);
            let pat = self.tree.pat_named(&format!("hf#{index}"));
            out.push(self.tree.let_stmt(pat, Some(ty), hole, None));
        }
        Ok(())
    }

    /// `.State(frame = .Await_k(fields), held = what is held)`, as the stop
    /// writes it: each field the program names by its name, a value behind a
    /// function as that function, a fact with no name by the hole
    /// [`Lowering::decide_kept`] binds, and the rest found or inferred.
    fn state_value(&mut self, at: usize, stop: &Stop) -> Elab<'r, ExprId> {
        let (mut first, erased) = self.stop_entries(Some(at), stop, None, false);
        // The mail of the stop, and the byte of a constructor of a frame held
        // cut, run, so they come before the erased fields (`lang.md` 2.3).
        if self.needs_no_byte(stop) {
            let none = self.tree.number("0");
            first.insert(0, self.tree.arg(Some(NO_BYTE), none));
        }
        if self.in_state.contains(&at) {
            let mail = self.tree.name(&format!("mail#{at}"));
            first.insert(0, self.tree.arg(Some(STOP_MAIL), mail));
        }
        first.extend(erased);
        let ctor = self.tree.ctor(&format!("Await{}", at + 1));
        let frame = if first.is_empty() {
            ctor
        } else {
            self.tree.call(ctor, &first)
        };
        // Each parameter kept equal to the argument it is.
        let mut entries: Vec<Arg> = Vec::new();
        for name in self.held_names(&self.param_fields(stop)) {
            let value = self.tree.ctor("Reflexivity");
            entries.push(self.tree.arg(Some(&name), value));
        }

        let held_value = if entries.is_empty() {
            self.tree.ctor("Unit")
        } else {
            self.tree.held_tuple(&entries)
        };
        let args = [
            self.tree.arg(Some("frame"), frame),
            self.tree.arg(Some("held"), held_value),
        ];
        let state = self.tree.ctor("State");
        Ok(self.tree.call(state, &args))
    }

    /// How the locals of the plain function are reached where the step
    /// stops: by the names the program wrote, as the code before the stop
    /// binds them in the step too.
    fn user_reach(&self, stop: &Stop) -> Rc<BTreeMap<u32, Reach>> {
        let mut reach = BTreeMap::new();
        for (level, local) in &stop.seen.locals {
            if let Some(value) = local.value {
                reach.insert(*level, Reach::Value(value));
            } else if let Some(sym) = local.sym
                && visible(&stop.seen, *level, sym)
            {
                reach.insert(*level, Reach::Name(sym));
            }
        }
        Rc::new(reach)
    }

    /// The entries of a stop's fields where the code that stands there
    /// writes the state or calls a part: those held in the program, then the
    /// rest, each by the name the program reads it by, or by the name `by`
    /// gives its level; a fact with no name by the hole
    /// [`Lowering::decide_kept`] binds; what is kept of a cell of the frame
    /// by the local of the cell. For the `await` numbered `at` on a future,
    /// the child's arguments and state after them.
    fn stop_entries(
        &mut self,
        at: Option<usize>,
        stop: &Stop,
        by: Option<&BTreeMap<u32, Symbol>>,
        parts: bool,
    ) -> (Vec<Arg>, Vec<Arg>) {
        let mut first = Vec::new();
        let mut erased = Vec::new();
        for (index, field) in stop.fields.iter().enumerate() {
            let field_name = Some(Ident::new(self.binder_name(field, parts), self.tree.span));
            // What the cell in the frame holds, read in a type, and that it
            // is filled: no byte of it is written (`lang.md` 4.11).
            if let How::Frame(k) = field.how {
                let local = self.frame_name(field, k);
                let value = self.tree.name_of(local);
                erased.push(Arg {
                    name: field_name,
                    value,
                });
                let value = self.tree.name(&format!("hf#{index}"));
                erased.push(Arg {
                    name: Some(Ident::new(self.filled_sym(field.field), self.tree.span)),
                    value,
                });
                continue;
            }
            // Where a turn goes on to the next, what the part being written
            // holds no binder of is left to be found.
            if by.is_some_and(|by| !by.contains_key(&field.level))
                && !matches!(field.how, How::Kept(Held::Once | Held::Many))
            {
                continue;
            }
            let named = by
                .and_then(|by| by.get(&field.level).copied())
                .or(field.user);
            let Some(user) = named else {
                if field.how == How::Fact {
                    let value = self.tree.name(&format!("h#{index}"));
                    erased.push(Arg {
                        name: field_name,
                        value,
                    });
                }
                continue;
            };
            let value = self.tree.name_of(user);
            match field.how {
                // A token is found, as an erased field is implicit: both come
                // after the named ones, in the order of the type (`lang.md`
                // 2.3).
                How::Kept(Held::Once | Held::Many) => first.push(Arg {
                    name: field_name,
                    value,
                }),
                _ => erased.push(Arg {
                    name: field_name,
                    value,
                }),
            }
        }
        for eq in &stop.eqs {
            let value = self.tree.ctor("Reflexivity");
            erased.push(Arg {
                name: Some(Ident::new(eq.field, self.tree.span)),
                value,
            });
        }
        if let Some(at) = at.filter(|_| stop.child.is_some()) {
            if !stop.args_defined {
                let args = self.args_name(at);
                let value = self.tree.name(&args);
                erased.push(self.tree.arg(Some(&format!("fa#{at}")), value));
            }
            let value = self.tree.name(&format!("after#{at}"));
            erased.push(self.tree.arg(Some(&format!("fs#{at}")), value));
            if stop.args.is_some() && !stop.args_defined {
                let value = self.tree.ctor("Reflexivity");
                erased.push(self.tree.arg(Some(&format!("fg#{at}")), value));
            }
            // `fw#k = .Asking(wk#k, wo#k, wd#k, wb#k)`: what the child
            // handed up, as the branch of its wait binds it.
            if !parts {
                let list: Vec<Arg> = ["wk", "wo", "wd", "wb"]
                    .iter()
                    .map(|part| {
                        let value = self.tree.name(&format!("{part}#{at}"));
                        self.tree.arg(None, value)
                    })
                    .collect();
                let asking = self.tree.ctor("Asking");
                let value = self.tree.call(asking, &list);
                erased.push(self.tree.arg(Some(&format!("fw#{at}")), value));
            }
        }
        // The request by the kind the branch of the stop matched, and the
        // equation to it, which the match makes hold by computation.
        if let Some(at) = at.filter(|_| stop.unseen && !parts) {
            let asked = self.asked.clone();
            if let Some(asked) = asked.filter(|asked| asked.at == at) {
                let kind = self.tree.ctor(&asked.kind);
                first.push(self.tree.arg(Some(&format!("fk#{at}")), kind));
                let op = self.op_value(&asked);
                erased.push(self.tree.arg(Some(&format!("fo#{at}")), op));
                let bound = self.tree.name_of(asked.bound);
                erased.push(self.tree.arg(Some(&format!("fb#{at}")), bound));
                let same = self.tree.name(&format!("fq#{at}"));
                erased.push(self.tree.arg(Some(&format!("fq#{at}")), same));
            }
        }
        (first, erased)
    }

    /// `fk#k`, ... of the state of the `await` numbered `at`, each bound by
    /// its own name.
    fn kinded_pats(&mut self, at: usize, parts: &[&str]) -> Vec<(Symbol, PatId)> {
        parts
            .iter()
            .map(|part| {
                let name = self.tree.sym(&format!("{part}#{at}"));
                (name, self.tree.pat_name(name))
            })
            .collect()
    }

    /// `.K(f = o#0, ...)`: the operation the branch of the stop took apart,
    /// written again from its fields.
    fn op_value(&mut self, asked: &Asked) -> ExprId {
        let ctor = self.tree.ctor(&asked.kind);
        if asked.fields.is_empty() {
            return ctor;
        }
        let list: Vec<Arg> = asked
            .fields
            .iter()
            .map(|(label, local)| {
                let value = self.tree.name_of(*local);
                Arg {
                    name: Some(Ident::new(*label, self.tree.span)),
                    value,
                }
            })
            .collect();
        self.tree.call(ctor, &list)
    }

    // ---- the parts after an `await` and of a loop ---------------------------------

    /// `name#afterN`: what runs after the `await` numbered `at`, written
    /// once (`lang.md` 2.5). The step calls it in tail position where the
    /// `await` gives its value: in the branch that resumes the stop, and,
    /// for a child that ends at its first step, where the code first runs
    /// into it. It takes what the state of the stop keeps, by the fields of
    /// the state, and the value of the `await`, the reply or the child's
    /// result, beside what the step holds of its frame.
    ///
    /// ```text
    /// function (args#: ghost name#Arguments, at#: Pointer(...), out#: Pointer(...),
    ///     whole#: ghost name#State(args#), f#0: T0, ..., r#k: std.driver.Reply(want),
    ///     thread, done, host, root, cell#: Access(at#.state.pointer, .Uninitialized),
    ///     slot#: Access(out#, .Uninitialized), kids#: ...)
    ///     -> <the result of the step> { x = f#0; ...; <the code after the await> }
    /// ```
    fn after_def(&mut self, at: usize) -> Elab<'r, ExprId> {
        let Some((cont, stop, node)) = self.conts.get(&at).cloned() else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        let names = self.names.ok_or(ElabError::Core(CoreError::BadId))?;
        let span = self.tree.span;
        self.tree.span = self.tree.src.expr_span(node);
        let mut binders = self.piece_binders(&names, &stop, Some(at))?;
        let reach = self.part_reach(&stop)?;
        let value_ty = match stop.child {
            Some(machine) => {
                let args = match self
                    .child_args_term(&stop, &reach)
                    .filter(|_| stop.args_defined)
                {
                    Some(term) => term,
                    None => self.tree.name(&format!("fa#{at}")),
                };
                self.child_part_at(machine, &reach, "Output", args)
            }
            None => {
                let want = stop.want.ok_or(ElabError::Core(CoreError::BadId))?;
                let want = self.core_of(want, stop.want_level, reach);
                let reply = self.tree.path(&["std", "driver", "Reply"]);
                let arg = self.tree.arg(None, want);
                self.tree.call(reply, &[arg])
            }
        };
        binders.push(self.tree.binder(&format!("r#{at}"), value_ty));
        binders.extend(piece_given(self.tree));
        binders.extend(self.token_binders(&stop)?);
        binders.extend(self.held_binders(&stop)?);
        let result = self.step_result(&names);
        let mut out = Vec::new();
        self.open_cells(&stop, &mut out);
        let by = self.bind_kept(&stop, &mut out)?;
        // The child's arguments are the values the parent passed.
        if stop.args.is_some() && !stop.args_defined {
            out.push(self.refl(&format!("fg#{at}")));
        }
        for name in self.held_names(&self.param_fields(&stop)) {
            out.push(self.refl(&name));
        }
        let cont = Cont {
            rest: Rc::new(self.called(&cont.rest)),
            ..cont
        };
        let was = self.current.replace(by);
        let value = self.tree.name(&format!("r#{at}"));
        let made = self.go_on(&cont, value, &mut out);
        self.current = was;
        let tail = made?;
        let body = self.tree.block(&out, Some(tail));
        self.tree.span = span;
        Ok(self.tree.function(&binders, Some(result), Some(body)))
    }

    /// `name#loopN`: the loop numbered `number`, run from given states, and
    /// the code after it at each exit (`lang.md` 2.5, 2.14). The step calls
    /// it in tail position where the code runs into the loop, and where a
    /// turn that a stop cut goes on to the next. It takes what the code of
    /// the loop and after it reads from where the loop starts, as a stop
    /// keeps it, a binder `t#j` for each state but those the driver gives a
    /// step and those their types name, which start as written, and what the
    /// step holds of its frame. The loop inside is a loop as written: its
    /// measure is found again, and owed by each `self` (`lang.md` 2.14).
    fn loop_def(&mut self, number: usize) -> Elab<'r, ExprId> {
        let Some((after, stop)) = self.turns.get(&number).cloned() else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        let Some(looped) = self
            .loops
            .iter()
            .find(|(_, at)| **at == number)
            .map(|(looped, _)| *looped)
        else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        let names = self.names.ok_or(ElabError::Core(CoreError::BadId))?;
        let span = self.tree.span;
        self.tree.span = self.tree.src.expr_span(looped);
        let mut binders = self.piece_binders(&names, &stop, None)?;
        let (states, starts) = self.state_binders(looped, &stop)?;
        binders.extend(states);
        binders.extend(piece_given(self.tree));
        binders.extend(self.token_binders(&stop)?);
        binders.extend(self.held_binders(&stop)?);
        let result = self.step_result(&names);
        // The trace of the `Host` a state of the loop carries starts where
        // the part's `Host` is: the first name in front of `done` in the
        // type of that state, the `ran` of `host: Host(append(ran, done))`,
        // starts from what the step did before the part, and any other name
        // there from `.Nil`, as the loop wrote its first values over the
        // step's own `done` (`lang.md` 2.14, 4.2).
        let src = self.tree.src;
        let states: Vec<LoopState> = match *src.expr(looped) {
            Expr::Loop(id) => src
                .loop_data(id)
                .map(|data| src.loop_states(data.states).to_vec())
                .unwrap_or_default(),
            _ => Vec::new(),
        };
        let front = states
            .iter()
            .find(|state| self.text(state.name.sym) == "host")
            .and_then(|state| state.ty)
            .and_then(|ty| trace_front(src, ty));
        let mut traces: BTreeMap<Symbol, bool> = BTreeMap::new();
        for name in self.restarts(&states) {
            let local = states.iter().any(|state| state.name.sym == name)
                || stop.fields.iter().any(|field| field.user == Some(name));
            if local && !GIVEN.contains(&self.text(name)) {
                traces.insert(name, Some(name) == front);
            }
        }
        let captured: BTreeSet<Symbol> = traces
            .keys()
            .copied()
            .filter(|name| !states.iter().any(|state| state.name.sym == *name))
            .collect();
        let mut out = Vec::new();
        self.open_cells(&stop, &mut out);
        let by = self.bind_kept_but(&stop, &captured, &mut out)?;
        for name in self.held_names(&self.param_fields(&stop)) {
            out.push(self.refl(&name));
        }
        let mut starts: BTreeMap<Symbol, ExprId> = starts
            .into_iter()
            .map(|(state, binder)| (state, self.tree.name_of(binder)))
            .collect();
        for (name, first) in traces {
            let value = match first {
                true => self.tree.name(RAN),
                false => self.tree.ctor("Nil"),
            };
            match captured.contains(&name) {
                false => {
                    starts.insert(name, value);
                }
                true => {
                    let ty = stop
                        .fields
                        .iter()
                        .find(|field| field.user == Some(name))
                        .map(|field| (field.ty, field.level));
                    let ty = match ty {
                        Some((ty, level)) => {
                            let reach = self.part_reach(&stop)?;
                            Some(self.core_of(ty, level, reach))
                        }
                        None => None,
                    };
                    let pat = self.tree.pat_name(name);
                    out.push(self.tree.let_stmt(pat, ty, value, None));
                }
            }
        }
        let was = self.current.replace(by);
        let made = self.write_loop(looped, &after, Some(&starts));
        self.current = was;
        let tail = made?;
        let body = self.tree.block(&out, Some(tail));
        self.tree.span = span;
        Ok(self.tree.function(&binders, Some(result), Some(body)))
    }

    /// The binders a part after an `await` or of a loop starts with: the
    /// keys, the arguments, the address of the frame and of the result, the
    /// state read where the step started, which the end of the body gives
    /// as the state after, then the fields of the stop.
    fn piece_binders(
        &mut self,
        names: &PartNames,
        stop: &Stop,
        at: Option<usize>,
    ) -> Elab<'r, Vec<Binder>> {
        let mut binders = self.key_binders(false)?;
        binders.push(self.args_binder(names, true));
        let at_ty = self.frame_ref(names);
        binders.push(self.tree.binder("at#", at_ty));
        let output = self.output_at(names);
        let reference = self.tree.path(&["std", "memory", "Pointer"]);
        let arg = self.tree.arg(None, output);
        let out_ty = self.tree.call(reference, &[arg]);
        binders.push(self.tree.binder("out#", out_ty));
        let state = self.state_at(names);
        let state = self.tree.marked(Mark::Zero, state);
        binders.push(self.tree.binder("whole#", state));
        binders.extend(self.field_binders(at, stop, true)?);
        Ok(binders)
    }

    /// The equation of each parameter a stop keeps to its argument, as the
    /// state names it: the last binders of a part after an `await` or of a
    /// loop, which every call gives `.Reflexivity` last.
    fn held_binders(&mut self, stop: &Stop) -> Elab<'r, Vec<Binder>> {
        let params = self.param_binders.clone();
        let values: Vec<Option<Symbol>> = self
            .param_fields(stop)
            .into_iter()
            .map(|value| {
                value.map(|sym| {
                    stop.fields
                        .iter()
                        .find(|field| field.field == sym)
                        .map_or(sym, |field| self.binder_name(field, true))
                })
            })
            .collect();
        self.held_eqs(&params, &values)
    }

    /// The fields of a stop as binders, of the types the state gives them:
    /// what it keeps, that what it keeps of a cell of the frame is filled,
    /// the equation of each definition it keeps and, for the `await`
    /// numbered `at` on a future, the child's arguments and state and their
    /// equation to what the state keeps.
    fn field_binders(
        &mut self,
        at: Option<usize>,
        stop: &Stop,
        parts: bool,
    ) -> Elab<'r, Vec<Binder>> {
        let reach = match parts {
            true => self.part_reach(stop)?,
            false => self.field_reach(stop)?,
        };
        let mut fields = Vec::with_capacity(stop.fields.len());
        for field in &stop.fields {
            let ty = self.core_of(field.ty, field.level, reach.clone());
            let ty = match field.how {
                How::Kept(_) => ty,
                How::Erased | How::Frame(_) | How::Linked if !self.zero_field(stop, field) => {
                    self.tree.marked(Mark::Zero, ty)
                }
                How::Erased | How::Fact | How::Frame(_) | How::Linked => ty,
            };
            fields.push(self.tree.binder_of(self.binder_name(field, parts), ty));
            // What a cell in the frame holds is filled, as a state
            // written whole is (`lang.md` 3.1, 4.11).
            if let How::Frame(_) = field.how {
                let head = self.tree.name("Filled");
                let of = self.tree.name_of(field.field);
                let arg = self.tree.arg(None, of);
                let ty = self.tree.call(head, &[arg]);
                let filled = self.filled_sym(field.field);
                fields.push(self.tree.binder_of(filled, ty));
            }
        }
        for eq in &stop.eqs {
            let head = self.tree.name("Equal");
            let of = self.tree.name_of(eq.of);
            let value = self.core_of(eq.value, eq.level, reach.clone());
            let list = [self.tree.arg(None, of), self.tree.arg(None, value)];
            let ty = self.tree.call(head, &list);
            // `Equal` is of class `ghost`, its one constructor holding nothing:
            // a field holds it erased with no mark (`lang.md` 1.2).
            fields.push(self.tree.binder_of(eq.field, ty));
        }
        // The arguments and the state of the child a future awaits,
        // erased: its frame is in a slot (`lang.md` 2.5).
        if let (Some(at), Some(machine)) = (at, stop.child) {
            let defined = match stop.args_defined {
                true => self.child_args_term(stop, &reach),
                false => None,
            };
            let args = match defined {
                Some(term) => term,
                None => {
                    let args = self.child_args_type(machine, &reach);
                    let args = self.tree.marked(Mark::Zero, args);
                    let name = self.tree.sym(&format!("fa#{at}"));
                    fields.push(self.tree.binder_of(name, args));
                    self.tree.name(&format!("fa#{at}"))
                }
            };
            let state = self.child_part_at(machine, &reach, "State", args);
            let state = self.tree.marked(Mark::Zero, state);
            let name = self.tree.sym(&format!("fs#{at}"));
            fields.push(self.tree.binder_of(name, state));
            if let Some(args) = stop.args.as_ref().filter(|_| !stop.args_defined) {
                let mut by = (*reach).clone();
                for (named, alias) in &args.through {
                    if let Some(how) = reach.get(alias) {
                        by.insert(*named, how.clone());
                    }
                }
                let head = self.tree.name("Equal");
                let of = self.tree.name(&format!("fa#{at}"));
                let value = self.core_of(args.term, args.level, Rc::new(by));
                let list = [self.tree.arg(None, of), self.tree.arg(None, value)];
                let ty = self.tree.call(head, &list);
                let name = self.tree.sym(&format!("fg#{at}"));
                fields.push(self.tree.binder_of(name, ty));
            }
            // What the child waits on, and where: the state names no
            // frame, so `name#Kids` holds its equation to what the child's
            // family says of the child's slot (`lang.md` 4.11).
            if !parts {
                let asking = self.tree.path(&["std", "driver", "Asking"]);
                let name = self.tree.sym(&format!("fw#{at}"));
                fields.push(self.tree.binder_of(name, asking));
            }
        }
        // The request of an `await` whose operation the code does not show,
        // by its kind: the kind in the program, which the step reads where it
        // resumes, and the rest erased, with the equation to the request. A
        // part after the `await` takes the reply at the request, and none of
        // these (`lang.md` 2.5).
        if let Some(at) = at.filter(|_| stop.unseen && !parts) {
            fields.extend(self.kinded_binders(at, stop, &reach)?);
        }
        Ok(fields)
    }

    /// `fk#k: OperationKind, fo#k: ghost OperationOf(fk#k), fb#k: ghost Bound,
    /// fq#k: Eq(.Kinded(fk#k, fo#k, fb#k), kinded(<request>))`: the fields of
    /// the state of the `await` numbered `at` on a request whose operation
    /// the code does not show.
    fn kinded_binders(
        &mut self,
        at: usize,
        stop: &Stop,
        reach: &Rc<BTreeMap<u32, Reach>>,
    ) -> Elab<'r, Vec<Binder>> {
        let kind = format!("fk#{at}");
        let op = format!("fo#{at}");
        let bound = format!("fb#{at}");
        let mut fields = Vec::new();
        let ty = self.tree.path(&["std", "driver", "OperationKind"]);
        fields.push(self.tree.binder(&kind, ty));
        let op_of = self.tree.path(&["std", "driver", "OperationOf"]);
        let arg = self.tree.name(&kind);
        let arg = self.tree.arg(None, arg);
        let ty = self.tree.call(op_of, &[arg]);
        let ty = self.tree.marked(Mark::Zero, ty);
        fields.push(self.tree.binder(&op, ty));
        let ty = self.tree.path(&["std", "driver", "Bound"]);
        let ty = self.tree.marked(Mark::Zero, ty);
        fields.push(self.tree.binder(&bound, ty));
        let want = stop.want.ok_or(ElabError::Core(CoreError::BadId))?;
        let want = self.core_of(want, stop.want_level, reach.clone());
        let kinded = self.tree.path(&["std", "driver", "kinded"]);
        let arg = self.tree.arg(None, want);
        let left = self.tree.call(kinded, &[arg]);
        // A constructor takes its arguments by position.
        let list: Vec<Arg> = [&kind, &op, &bound]
            .into_iter()
            .map(|name| {
                let value = self.tree.name(name);
                self.tree.arg(None, value)
            })
            .collect();
        let ctor = self.tree.ctor("Kinded");
        let right = self.tree.call(ctor, &list);
        let head = self.tree.name("Equal");
        let list = [self.tree.arg(None, right), self.tree.arg(None, left)];
        let ty = self.tree.call(head, &list);
        fields.push(self.tree.binder(&format!("fq#{at}"), ty));
        Ok(fields)
    }

    /// The binders of what the step holds of its frame where a part after
    /// an `await` or of a loop runs: the cell of the state and the result,
    /// empty, and the slots, each of a child empty and each mail empty, with
    /// each cell of the frame at what the stop keeps of it (`lang.md` 4.11).
    /// The mails are empty in every part: the step takes the reply out
    /// before it calls the part, so a part's binders name no request.
    ///
    /// ```text
    /// cell#: std.memory.Access(at#.state.pointer, .Uninitialized),
    /// slot#: std.memory.Access(out#, .Uninitialized),
    /// kids#: std.memory.Access(at#.slots.pointer, .Uninitialized),
    /// ```
    fn token_binders(&mut self, stop: &Stop) -> Elab<'r, Vec<Binder>> {
        let mut binders = Vec::new();
        let access = |tree: &mut Gen, address: ExprId| -> ExprId {
            let uninit = tree.ctor("Uninitialized");
            let head = tree.path(&["std", "memory", "Access"]);
            let list = [tree.arg(None, address), tree.arg(None, uninit)];
            tree.call(head, &list)
        };
        let at = self.tree.name("at#");
        let place = self.tree.field(at, "state");
        let address = self.tree.expr(Expr::AddressOf(place));
        let ty = access(self.tree, address);
        binders.push(self.tree.binder("cell#", ty));
        let out = self.tree.name("out#");
        let ty = access(self.tree, out);
        binders.push(self.tree.binder("slot#", ty));
        if !self.frame_cells.is_empty() {
            // The tokens of the record of slots as the state of the stop
            // holds them, each child's slot empty, read through `at#` bound
            // to the record, as `name#Kids` reads them.
            let mut slots: Vec<usize> = self.slots.values().copied().collect();
            slots.sort_unstable();
            slots.dedup();
            let at = self.tree.name("at#");
            let place = self.tree.field(at, "slots");
            let address = self.tree.expr(Expr::AddressOf(place));
            let pat = self.tree.pat_named(SLOTS_IN_PART);
            let mut stmts = vec![self.tree.let_stmt(pat, None, address, None)];
            let was = std::mem::replace(&mut self.slots_name, SLOTS_IN_PART);
            stmts.extend(self.frame_addresses_in_kids());
            let held = self.frame_tokens(stop, &slots, None);
            self.slots_name = was;
            let ty = self.tree.block(&stmts, Some(held?));
            binders.push(self.tree.binder("cells#", ty));
        } else {
            let at = self.tree.name("at#");
            let place = self.tree.field(at, "slots");
            let address = self.tree.expr(Expr::AddressOf(place));
            let ty = access(self.tree, address);
            binders.push(self.tree.binder("kids#", ty));
        }
        Ok(binders)
    }

    /// The tokens of the slots a part takes as one, `cells#`, taken apart
    /// by their fields where the part starts: each is a token of its own,
    /// so that a state of a loop and what a stop writes are found among
    /// them, and a fact of the address of a cell is in scope (`lang.md` 4.6).
    fn open_cells(&mut self, stop: &Stop, out: &mut Vec<StmtId>) {
        if self.frame_cells.is_empty() {
            return;
        }
        let mut names: Vec<Symbol> = vec![self.tree.sym("record")];
        let mut slots: Vec<usize> = self.slots.values().copied().collect();
        slots.sort_unstable();
        slots.dedup();
        for slot in slots {
            names.push(self.tree.sym(&format!("c#{slot}")));
        }
        for k in 0..self.frame_cells.len() {
            let kept = stop.fields.iter().any(|field| field.how == How::Frame(k));
            let elsewhere = stop.seen.frames.iter().any(|(level, place)| {
                place.held == CellHeld::Other && self.frame_of(&stop.seen, *level) == Some(k)
            });
            if !kept && elsewhere {
                continue;
            }
            names.push(self.tree.sym(&format!("l#{k}")));
        }
        names.extend(stop.kids_facts.iter().map(|fact| fact.field));
        for kind in self.mails.clone() {
            names.push(self.tree.sym(&mail_field(&kind)));
        }
        let fields: Vec<FieldPat> = names
            .iter()
            .map(|name| FieldPat {
                is_pub: false,
                name: Some(Ident::new(*name, self.tree.span)),
                pat: self.tree.pat_name(*name),
            })
            .collect();
        let fields = self.tree.out.add_field_pats(&fields);
        let pat = self
            .tree
            .out
            .add_made_pat(Pat::Tuple(fields), self.tree.span);
        let cells = self.tree.name("cells#");
        out.push(self.tree.let_stmt(pat, None, cells, None));
    }

    /// The binders of the states of the loop `looped` in its part, `t#j` for
    /// the state numbered `j`, but for those the driver gives a step and
    /// those their types name, which start as written (`lang.md` 2.14), with
    /// the name each starts from. A type is the one the plain function gave
    /// the state, where an `await` in the loop saw it, read through the
    /// fields of `entry`, the stop where the loop starts, and the binders of
    /// the states before it.
    fn state_binders(
        &mut self,
        looped: ExprId,
        entry: &Stop,
    ) -> Elab<'r, (Vec<Binder>, BTreeMap<Symbol, Symbol>)> {
        let src = self.tree.src;
        let Expr::Loop(id) = *src.expr(looped) else {
            return Err(never(self.ctx, looped, "a loop that is no loop"));
        };
        let Some(data) = src.loop_data(id).copied() else {
            return Err(never(self.ctx, looped, "a loop with no data"));
        };
        let states: Vec<LoopState> = src.loop_states(data.states).to_vec();
        let restarts = self.restarts(&states);
        let inner = lus_syntax::ast::async_awaits(src, looped)
            .first()
            .and_then(|node| self.numbers.get(node))
            .and_then(|at| self.seen.get(at))
            .cloned()
            .ok_or_else(|| never(self.ctx, looped, "a loop that holds no `await`"))?;
        let mut reach = (*self.part_reach(entry)?).clone();
        let mut binders = Vec::new();
        let mut starts = BTreeMap::new();
        for (index, state) in states.iter().enumerate() {
            if restarts.contains(&state.name.sym) {
                continue;
            }
            // The first values are bound in front of the loop under the
            // names of the states; the state is the binder after them.
            let Some((level, local)) = inner
                .locals
                .range(entry.seen.depth..)
                .find(|(_, local)| local.sym == Some(state.name.sym) && local.value.is_none())
            else {
                return Err(never(
                    self.ctx,
                    looped,
                    "a state of a loop that no `await` in it sees",
                ));
            };
            let ty = self.core_of(local.ty, *level, Rc::new(reach.clone()));
            let ty = match local.held == Held::Erased && !local.zero && !local.token {
                true => self.tree.marked(Mark::Zero, ty),
                false => ty,
            };
            let name = self.tree.sym(&format!("t#{index}"));
            binders.push(self.tree.binder_of(name, ty));
            reach.insert(*level, Reach::Name(name));
            starts.insert(state.name.sym, name);
        }
        Ok((binders, starts))
    }

    /// The states of a loop that start as written where its part runs it: a
    /// state named as what the driver gives a step, which starts from what
    /// the driver gave, and a state the type of one names, the `ran` of
    /// `host: Host(append(ran, done))`, which starts from its first value:
    /// what the turns before did is in the trace the part is given
    /// (`lang.md` 2.14, 4.2).
    fn restarts(&self, states: &[LoopState]) -> BTreeSet<Symbol> {
        let mut out = BTreeSet::new();
        for state in states {
            if !GIVEN.contains(&self.text(state.name.sym)) {
                continue;
            }
            out.insert(state.name.sym);
            if let Some(ty) = state.ty {
                let mut walk = Free {
                    src: self.tree.src,
                    bound: Vec::new(),
                    out: BTreeSet::new(),
                };
                walk.expr(ty);
                out.extend(walk.out);
            }
        }
        out
    }

    /// The start of a part after an `await` or of a loop: each field of the
    /// stop bound again by the name the program reads it by, from the binder
    /// of the field, which stays; a local whose cell is in the frame bound
    /// to that cell; each kept definition taken apart, and each linked local
    /// bound to its definition. Gives the binder each kept local is read by,
    /// by its level.
    fn bind_kept(&mut self, stop: &Stop, out: &mut Vec<StmtId>) -> Elab<'r, BTreeMap<u32, Symbol>> {
        self.bind_kept_but(stop, &BTreeSet::new(), out)
    }

    /// [`Lowering::bind_kept`], with no name of `but` bound: the part binds
    /// it to another value.
    fn bind_kept_but(
        &mut self,
        stop: &Stop,
        but: &BTreeSet<Symbol>,
        out: &mut Vec<StmtId>,
    ) -> Elab<'r, BTreeMap<u32, Symbol>> {
        let mut by = BTreeMap::new();
        let reach = self.field_reach(stop)?;
        for field in &stop.fields {
            match field.how {
                How::Frame(k) => {
                    let user = self.frame_name(field, k);
                    out.push(self.bind_in_frame(user, k));
                    by.insert(field.level, user);
                }
                How::Linked => {}
                // A token or a fact is bound by its name already, and found
                // where a turn goes on to the next.
                How::Kept(Held::Token) | How::Fact if field.user.is_some() => {}
                how => {
                    by.insert(field.level, field.field);
                    let Some(user) = field.user.filter(|user| !but.contains(user)) else {
                        continue;
                    };
                    // What the state keeps erased is bound erased: the
                    // program may hold it, and the stop kept it erased.
                    let ty = match how {
                        How::Erased if !self.zero_field(stop, field) => {
                            let ty = self.core_of(field.ty, field.level, reach.clone());
                            Some(self.tree.marked(Mark::Zero, ty))
                        }
                        _ => None,
                    };
                    let pat = self.tree.pat_name(user);
                    let value = self.tree.name_of(field.field);
                    out.push(self.tree.let_stmt(pat, ty, value, None));
                }
            }
        }
        // The names of the address of the cell of an `alloca` in the frame.
        for (level, name, k) in stop.frame_addresses.clone() {
            let place = self.frame_place(k);
            let address = self.tree.expr(Expr::AddressOf(place));
            let pat = self.tree.pat_name(name);
            out.push(self.tree.let_stmt(pat, None, address, None));
            by.insert(level, name);
        }
        // Each kept local bound to a value is that value again.
        for eq in &stop.eqs {
            let name = self.text(eq.field).to_string();
            out.push(self.refl(&name));
        }
        self.linked(stop, &by, out)?;
        Ok(by)
    }

    /// `name#afterN(...)`, of the `await` numbered `at`, with `value` as the
    /// value of the `await`: what the state of its stop keeps, by the names
    /// the code where it stands reads it by. The tokens, the thread, the
    /// trace and the `Host` are found.
    fn call_after(
        &mut self,
        at: usize,
        stop: &Stop,
        value: ExprId,
        out: &mut Vec<StmtId>,
    ) -> Elab<'r, ExprId> {
        self.decide_kept(stop, None, out)?;
        let (mut runs, erased) = self.stop_entries(Some(at), stop, None, true);
        runs.push(self.tree.arg(Some(&format!("r#{at}")), value));
        let part = self.part_sym(MachinePart::After(part_number(at)));
        Ok(self.call_part(part, runs, erased, stop))
    }

    /// `name#loopN(...)`, of the loop numbered `number`, with `given`, the
    /// values of its states by their names: what the loop and the code
    /// after it read, by the names the code where it stands reads them by,
    /// or, where a turn goes on to the next (`back`), by the binders of the
    /// part being written, which no name the turn binds hides. The part is
    /// written once, the first time it is called; `after` is the frames
    /// after the loop.
    fn call_loop(
        &mut self,
        number: usize,
        looped: ExprId,
        after: &Rc<Vec<Frame>>,
        given: Vec<Arg>,
        back: bool,
        out: &mut Vec<StmtId>,
    ) -> Elab<'r, ExprId> {
        if !self.turns.contains_key(&number) {
            let called = self.called(after);
            let stop = self.entry_stop(number, looped, &called)?;
            self.turns.insert(number, (Rc::new(called), stop));
        }
        let Some((_, stop)) = self.turns.get(&number).cloned() else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        let by = match back {
            true => self.current.clone(),
            false => None,
        };
        self.decide_kept(&stop, by.as_ref(), out)?;
        let (mut runs, mut erased) = self.stop_entries(None, &stop, by.as_ref(), true);
        let Expr::Loop(id) = *self.tree.src.expr(looped) else {
            return Err(never(self.ctx, looped, "a loop that is no loop"));
        };
        let states: Vec<LoopState> = self
            .tree
            .src
            .loop_data(id)
            .map(|data| self.tree.src.loop_states(data.states).to_vec())
            .unwrap_or_default();
        let restarts = self.restarts(&states);
        for arg in given {
            // A bare name fills the state of its name (`lang.md` 2.13).
            let name = match (arg.name, self.tree.out.tree().expr(arg.value)) {
                (Some(name), _) => name,
                (None, Expr::Name(name)) => *name,
                (None, _) => continue,
            };
            let Some(index) = states
                .iter()
                .position(|state| state.name.sym == name.sym && !restarts.contains(&name.sym))
            else {
                continue;
            };
            let entry = self.tree.arg(Some(&format!("t#{index}")), arg.value);
            match self.state_runs(looped, &stop, name.sym) {
                true => runs.push(entry),
                false => erased.push(entry),
            }
        }
        let part = self.part_sym(MachinePart::Loop(part_number(number)));
        Ok(self.call_part(part, runs, erased, &stop))
    }

    /// Whether the state of that name of the loop `looped` is held in the
    /// program, as an `await` in the loop saw it.
    fn state_runs(&self, looped: ExprId, entry: &Stop, name: Symbol) -> bool {
        lus_syntax::ast::async_awaits(self.tree.src, looped)
            .first()
            .and_then(|node| self.numbers.get(node))
            .and_then(|at| self.seen.get(at))
            .and_then(|seen| {
                seen.locals
                    .range(entry.seen.depth..)
                    .find(|(_, local)| local.sym == Some(name) && local.value.is_none())
                    .map(|(_, local)| matches!(local.held, Held::Once | Held::Many))
            })
            .unwrap_or(true)
    }

    /// A call of a part after an `await` or of a loop: the entries that run
    /// with the addresses of the frame and of the result, the keys, then the
    /// rest with the arguments, the state read and the equation of each
    /// parameter the stop keeps (`lang.md` 2.3).
    fn call_part(&mut self, part: Symbol, runs: Vec<Arg>, erased: Vec<Arg>, stop: &Stop) -> ExprId {
        let mut list = Vec::new();
        for name in ["at#", "out#"] {
            let value = self.tree.name(name);
            list.push(self.tree.arg(None, value));
        }
        // An entry that runs and is a name of its binder's own name is that
        // bare name (`lang.md` 2.13).
        for arg in runs {
            let pun = match (arg.name, self.tree.out.tree().expr(arg.value)) {
                (Some(name), Expr::Name(value)) => name.sym == value.sym,
                _ => false,
            };
            list.push(Arg {
                name: if pun { None } else { arg.name },
                value: arg.value,
            });
        }
        list.extend(self.key_entries());
        for name in ["args#", "whole#"] {
            let value = self.tree.name(name);
            list.push(self.tree.arg(Some(name), value));
        }
        list.extend(erased);
        for name in self.held_names(&self.param_fields(stop)) {
            let value = match self.held_by_proof {
                true => {
                    let held = self.tree.name("held#");
                    self.tree.field(held, &name)
                }
                false => self.tree.ctor("Reflexivity"),
            };
            list.push(self.tree.arg(Some(&name), value));
        }
        let head = self.tree.name_of(part);
        self.tree.call(head, &list)
    }

    /// The name of a part of this function.
    fn part_sym(&self, part: MachinePart) -> Symbol {
        let base = self.names.map(|names| names.step).map(|step| {
            let text = self.text(step);
            text.strip_suffix(&MachinePart::Step.suffix())
                .unwrap_or(text)
                .to_string()
        });
        self.tree
            .sym(&format!("{}{}", base.unwrap_or_default(), part.suffix()))
    }

    /// The branch of the step that resumes after an `await`: the fields of
    /// its state bound by the names the program reads them by, the
    /// equations of the definitions it keeps taken apart, then the reply
    /// checked against the request, or the child stepped in its slot, and
    /// the part that runs after the `await` called with the value (see
    /// [`Lowering::after_def`]).
    fn resume(&mut self, at: usize) -> Elab<'r, (PatId, ExprId)> {
        let Some((cont, stop, node)) = self.conts.get(&at).cloned() else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        let span = self.tree.span;
        self.tree.span = self.tree.src.expr_span(node);
        let mut binders = BTreeMap::new();
        let mut fields = Vec::new();
        let mut in_frame = Vec::new();
        let in_state = self.in_state.contains(&at);
        let mut cut_accesses = 0;
        let mut cut_tokens = 0;
        for field in &stop.fields {
            // A local whose cell is in the frame is bound to that cell
            // again; what the state keeps of it is read in types only.
            if let How::Frame(k) = field.how {
                let user = self.frame_name(field, k);
                binders.insert(field.level, user);
                let content = self.text(field.field).replacen("f#", "fv#", 1);
                let content = self.tree.sym(&content);
                fields.push((field.field, self.tree.pat_name(content)));
                let filled = self.filled_sym(field.field);
                fields.push((filled, self.tree.pat_name(filled)));
                in_frame.push((user, k));
                continue;
            }
            // A linked local is bound erased by its field, and by its name
            // to its definition below.
            if field.how == How::Linked {
                fields.push((field.field, self.tree.pat_name(field.field)));
                continue;
            }
            let name = field.user.unwrap_or(field.field);
            binders.insert(field.level, name);
            // Of a stop that holds its mail, the cut gave out an access for
            // each field in the program and each token it keeps.
            if in_state {
                match field.how {
                    How::Kept(Held::Once | Held::Many) => cut_accesses += 1,
                    How::Kept(Held::Token) => cut_tokens += 1,
                    _ => {}
                }
            }
            fields.push((field.field, self.tree.pat_name(name)));
        }
        for eq in &stop.eqs {
            fields.push((eq.field, self.tree.pat_name(eq.field)));
        }
        // The child's arguments are bound as `ra#k`: the part after the
        // `await` binds `a#k` where it starts a later child of the callee.
        if stop.child.is_some() {
            if !stop.args_defined {
                let field = self.tree.sym(&format!("fa#{at}"));
                let args = self.tree.sym(&format!("ra#{at}"));
                fields.push((field, self.tree.pat_name(args)));
            }
            let field = self.tree.sym(&format!("fs#{at}"));
            let state = self.tree.sym(&format!("s#{at}"));
            fields.push((field, self.tree.pat_name(state)));
            if stop.args.is_some() && !stop.args_defined {
                let field = self.tree.sym(&format!("fg#{at}"));
                fields.push((field, self.tree.pat_name(field)));
            }
        }
        if stop.unseen {
            fields.extend(self.kinded_pats(at, &["fk", "fo", "fb", "fq"]));
        }
        if in_state {
            let mail = self.tree.sym(STOP_MAIL);
            let name = self.tree.sym(&format!("mail#{at}"));
            // The mail is the constructor's first field.
            fields.insert(0, (mail, self.tree.pat_name(name)));
        }
        // Where the stop holds its mail, the step has read the tag through
        // the shell of the frame. The wake gives back the access to the mail
        // at the reply, and the cut gives back the access to each field and
        // each token kept, each by a name of its own: with the shell they
        // are the access to the state, which the step reads whole, as any
        // other stop (`lang.md` 2.10, 4.11).
        if in_state {
            let mut pre = Vec::new();
            self.wake_replied(&mut pre);
            let count = usize::from(self.needs_no_byte(&stop)) + cut_accesses + cut_tokens;
            let labels: Vec<(Option<Symbol>, PatId)> = (0..count)
                .map(|index| {
                    let label = self.cut_label(index);
                    let name = self.tree.sym(&format!("o#{index}"));
                    (Some(label), self.tree.pat_name(name))
                })
                .collect();
            if !labels.is_empty() {
                let pat = self.tree.pat_tuple(&labels);
                let fields_name = self.tree.name("fields0#");
                pre.push(self.tree.let_stmt(pat, None, fields_name, None));
            }
            self.step_pre.insert(at, pre);
        }
        let pat = self.tree.pat_ctor_with(
            &format!("Await{}", at + 1),
            &fields,
            &erased_fields(self.tree, at, &stop),
        );
        let mut out = Vec::new();
        for (user, k) in in_frame {
            out.push(self.bind_in_frame(user, k));
        }
        // The names of the address of the cell of an `alloca` in the frame.
        for (level, name, k) in stop.frame_addresses.clone() {
            let place = self.frame_place(k);
            let address = self.tree.expr(Expr::AddressOf(place));
            let pat = self.tree.pat_name(name);
            out.push(self.tree.let_stmt(pat, None, address, None));
            binders.insert(level, name);
        }
        // Each kept local bound to a value is that value again.
        for eq in &stop.eqs {
            let name = self.text(eq.field).to_string();
            out.push(self.refl(&name));
        }
        // The child's arguments are the values the parent passed: the
        // equation the state keeps, or the term itself where it keeps none.
        if stop.args.is_some() && !stop.args_defined {
            out.push(self.refl(&format!("fg#{at}")));
        }
        self.linked(&stop, &binders, &mut out)?;
        if stop.args_defined
            && let Some(machine) = stop.child
        {
            let reach = self.reach_by(&stop, &binders);
            if let Some(term) = self.child_args_term(&stop, &reach) {
                let ty = self.child_args_type(machine, &reach);
                let ty = self.tree.marked(Mark::Zero, ty);
                let pat = self.tree.pat_named(&format!("ra#{at}"));
                out.push(self.tree.let_stmt(pat, Some(ty), term, None));
            }
        }
        let kept = self.param_fields(&stop);
        if !in_state {
            self.held_refls(&kept, &mut out);
        }
        // No loop is written here: a turn the stop cut goes on in the part
        // after the `await`, and the next turn is the loop's part.
        let cont = Cont {
            rest: Rc::new(self.called(&cont.rest)),
            ..cont
        };
        let tail = match stop.child {
            Some(machine) => self.step_child(at, machine, false, &cont, &mut out)?,
            None if stop.unseen => {
                // The kind the state keeps says which mail holds the reply.
                let mut arms = Vec::new();
                for (kind, _) in self.ops.clone() {
                    let mut arm = Vec::new();
                    let reply = self.take_reply(at, &kind, true, &mut arm);
                    let tail = self.call_after(at, &stop, reply, &mut arm)?;
                    let pat = self.tree.pat_ctor(&kind, &[]);
                    arms.push((pat, self.tree.block(&arm, Some(tail))));
                }
                let kind = self.tree.name(&format!("fk#{at}"));
                self.tree.matching(kind, &arms)
            }
            None if in_state => {
                let mut arm = Vec::new();
                let reply = self.tree.name(&format!("reply#{at}"));
                let was = std::mem::replace(&mut self.held_by_proof, true);
                let tail = self.call_after(at, &stop, reply, &mut arm);
                self.held_by_proof = was;
                let tail = tail?;
                let body = self.tree.block(&arm, Some(tail));
                self.reply_of_mail(at, body)
            }
            None => {
                let kind = self.kind_at(at)?;
                let reply = self.take_reply(at, &kind, false, &mut out);
                self.call_after(at, &stop, reply, &mut out)?
            }
        };
        let body = self.tree.block(&out, Some(tail));
        self.tree.span = span;
        Ok((pat, body))
    }

    /// The reply to the request of the `await` numbered `at`, of the kind
    /// `kind`, taken out of the mail of that kind where it lies:
    ///
    /// ```text
    /// .Replied(want = wanted#, same = asked#, access = post#) = got# else {
    ///     .Start(none = none#) { match none# { } } };
    /// .Reflexivity = asked#;
    /// (got = reply#k) = std.memory.move_out(at = at#.slots.m#K.reply.pointer);
    /// ```
    ///
    /// The reply is read at the request the access states, and the mail is
    /// left empty for the part after, which takes it so at every stop
    /// (`lang.md` 2.10, 4.11).
    ///
    /// Where the code does not show the kind (`unseen`), the reply is read at
    /// the request the stop awaited, through the same address moved along
    /// `fq#k`, the equation the state keeps; the address is one word at every
    /// kind, so each instance of the step reads the reply at the type of its
    /// own request:
    ///
    /// ```text
    /// ra#k: std.memory.Pointer(std.driver.ReplyOf(.K, fo#k, fb#k)) = at#.slots.m#K.reply.pointer;
    /// std.driver.reply_access(at = ra#k, same = fq#k);
    /// (got = reply#k) = std.memory.move_out(at = std.driver.reply_ref(at = ra#k, same = fq#k));
    /// std.driver.reply_emptied(at = ra#k, same = fq#k);
    /// ```
    fn take_reply(&mut self, at: usize, kind: &str, unseen: bool, out: &mut Vec<StmtId>) -> ExprId {
        let reply_name = format!("reply#{at}");
        self.wake_replied(out);
        let move_out = self.tree.path(&["std", "memory", "move_out"]);
        let mut address = self.reply_address(kind);
        let place = format!("ra#{at}");
        if unseen {
            // The address is viewed at the request the access to the mail
            // states (`lang.md` 2.10).
            let ty = {
                let kind = self.tree.ctor(kind);
                let op = self.tree.name(&format!("fo#{at}"));
                let bound = self.tree.name(&format!("fb#{at}"));
                let list = [
                    self.tree.arg(None, kind),
                    self.tree.arg(None, op),
                    self.tree.arg(None, bound),
                ];
                let head = self.tree.path(&["std", "driver", "ReplyOf"]);
                let reply = self.tree.call(head, &list);
                let arg = self.tree.arg(None, reply);
                let head = self.tree.path(&["std", "memory", "Pointer"]);
                self.tree.call(head, &[arg])
            };
            let pat = self.tree.pat_named(&place);
            out.push(self.tree.let_stmt(pat, Some(ty), address, None));
            out.push(self.kinded_move(at, "reply_access", &place));
            let reply_ref = self.tree.path(&["std", "driver", "reply_ref"]);
            let same = self.tree.name(&format!("fq#{at}"));
            let at_value = self.tree.name(&place);
            let list = [
                self.tree.arg(Some("at"), at_value),
                self.tree.arg(Some("same"), same),
            ];
            address = self.tree.call(reply_ref, &list);
        }
        let list = [self.tree.arg(Some("at"), address)];
        let call = self.tree.call(move_out, &list);
        let got_sym = self.tree.sym("got");
        let reply = self.tree.pat_named(&reply_name);
        let pat = self.tree.pat_tuple(&[(Some(got_sym), reply)]);
        out.push(self.tree.let_stmt(pat, None, call, None));
        if unseen {
            out.push(self.kinded_move(at, "reply_emptied", &place));
        }
        self.tree.name(&reply_name)
    }

    /// The reply in the mail of a stop that holds it, read whole with the
    /// state: the access the wake gave back states `.Replied`, so the read
    /// refutes `.Asked` (`lang.md` 2.6).
    ///
    /// ```text
    /// match mail#k {
    ///     .Replied(reply = reply#k) { body }
    ///     .Asked { e#k: Empty = absurd(); match e#k { } }
    /// }
    /// ```
    fn reply_of_mail(&mut self, at: usize, body: ExprId) -> ExprId {
        let reply_sym = self.tree.sym("reply");
        let reply = self.tree.pat_named(&format!("reply#{at}"));
        let replied = self.tree.pat_ctor("Replied", &[(reply_sym, reply)]);
        let asked = self.tree.pat_ctor("Asked", &[]);
        // `e#k: Empty = absurd(); match e#k { }`: the branch ends where no
        // path goes on, so it leaves no token.
        let absurd = self.tree.name("absurd");
        let absurd = self.tree.call(absurd, &[]);
        let empty = self.tree.name("Empty");
        let never_name = format!("e#{at}");
        let pat = self.tree.pat_named(&never_name);
        let never = self.tree.let_stmt(pat, Some(empty), absurd, None);
        let refuted = self.refuted(&never_name);
        let refuted = self.tree.block(&[never], Some(refuted));
        let mail = self.tree.name(&format!("mail#{at}"));
        self.tree
            .matching(mail, &[(replied, body), (asked, refuted)])
    }

    /// What woke the step, at the reply to what its state waits on, and the
    /// equation that makes it the request the state names:
    ///
    /// ```text
    /// .Replied(want = wanted#, same = asked#, access = post#) = got# else {
    ///     .Start(none = none#) { match none# { } } };
    /// .Reflexivity = asked#;
    /// ```
    fn wake_replied(&mut self, out: &mut Vec<StmtId>) {
        let wanted = self.tree.pat_named("wanted#");
        let asked = self.tree.pat_named("asked#");
        let post = self.tree.pat_named(POST);
        let want_sym = self.tree.sym("want");
        let same_sym = self.tree.sym("same");
        let access_sym = self.tree.sym("access");
        let replied = self.tree.pat_ctor(
            "Replied",
            &[(want_sym, wanted), (same_sym, asked), (access_sym, post)],
        );
        let none = self.tree.pat_named("none#");
        let none_sym = self.tree.sym("none");
        let start = self.tree.pat_ctor("Start", &[(none_sym, none)]);
        let refuted = self.refuted("none#");
        let exits = self.tree.out.add_branches(&[Branch {
            pat: start,
            body: refuted,
        }]);
        let got = self.tree.name("got#");
        out.push(self.tree.let_stmt(replied, None, got, Some(exits)));
        out.push(self.refl("asked#"));
    }

    /// `at#.slots.m#K.reply.pointer`: the address of the reply in the mail of
    /// the kind `kind`.
    fn reply_address(&mut self, kind: &str) -> ExprId {
        let at = self.tree.name("at#");
        let slots = self.tree.field(at, "slots");
        let mail = self.tree.field(slots, &mail_field(kind));
        let field = self.tree.field(mail, "reply");
        self.tree.expr(Expr::AddressOf(field))
    }

    /// `std.driver.<name>(at = ra#k, same = fq#k);`: the access to the
    /// reply moved along the equation the state of the `await` numbered
    /// `at` keeps.
    fn kinded_move(&mut self, at: usize, name: &str, place: &str) -> StmtId {
        let head = self.tree.path(&["std", "driver", name]);
        let place = self.tree.name(place);
        let same = self.tree.name(&format!("fq#{at}"));
        let list = [
            self.tree.arg(Some("at"), place),
            self.tree.arg(Some("same"), same),
        ];
        let call = self.tree.call(head, &list);
        self.tree.expr_stmt(call)
    }

    /// Each linked local of a stop bound again to its definition, read off
    /// what the state holds in the program through `binders`, the name each
    /// kept local is read by; the equation taken apart before makes it the
    /// value its field names (`lang.md` 2.5).
    fn linked(
        &mut self,
        stop: &Stop,
        binders: &BTreeMap<u32, Symbol>,
        out: &mut Vec<StmtId>,
    ) -> Elab<'r, ()> {
        let reach = self.reach_by(stop, binders);
        for field in stop.fields.iter().filter(|field| field.how == How::Linked) {
            let (Some(user), Some(eq)) = (
                field.user,
                stop.eqs.iter().find(|eq| eq.level == field.level),
            ) else {
                return Err(ElabError::Core(CoreError::BadId));
            };
            let value = self.core_of(eq.value, eq.level, reach.clone());
            let pat = self.tree.pat_name(user);
            out.push(self.tree.let_stmt(pat, None, value, None));
        }
        // A local reached by its definition is bound to it, and a
        // parameter to its argument, erased, as the state would have kept
        // them. A parameter is read through the arguments there too.
        let mut through_args = (*reach).clone();
        through_args.extend((*self.params_reach()).clone());
        let reach = Rc::new(through_args);
        for defined in &stop.defined {
            let Some(user) = defined.user else {
                continue;
            };
            let ty = match stop.seen.locals.get(&defined.level) {
                Some(local) if !local.zero && !self.declared_zero(local.ty) => {
                    let ty = self.core_of(local.ty, defined.level, reach.clone());
                    Some(self.tree.marked(Mark::Zero, ty))
                }
                _ => None,
            };
            let value = match defined.value {
                Some(value) => self.core_of(value, defined.level, reach.clone()),
                None => self.arg_of(user),
            };
            let pat = self.tree.pat_name(user);
            out.push(self.tree.let_stmt(pat, ty, value, None));
        }
        Ok(())
    }

    /// The frames of code that runs where no loop is written: each loop
    /// that holds an `await` is reached through its part.
    fn called(&self, frames: &[Frame]) -> Vec<Frame> {
        frames
            .iter()
            .map(|frame| Frame {
                looped: frame
                    .looped
                    .map(|(looped, within)| match self.loops.get(&looped) {
                        Some(number) => (looped, Within::Called(*number)),
                        None => (looped, within),
                    }),
                ..frame.clone()
            })
            .collect()
    }

    /// `name#Asks(at#, state, arguments# = arguments#)`: what the task waits on in the
    /// state `state`, and where. The arguments are left out where the state
    /// names them, so they are given by name, after it (`lang.md` 2.3).
    fn asks_of(&mut self, names: &PartNames, state: ExprId) -> ExprId {
        let at = self.tree.name("at#");
        self.asks_at_value(names, at, state)
    }

    /// `name#Asks(at, state, arguments# = arguments#)`, with the address of the frame
    /// given.
    fn asks_at(&mut self, names: &PartNames, at: ExprId, state: &str) -> ExprId {
        let state = self.tree.name(state);
        self.asks_at_value(names, at, state)
    }

    /// The same, with the state given.
    fn asks_at_value(&mut self, names: &PartNames, at: ExprId, state: ExprId) -> ExprId {
        let args = self.tree.name("args#");
        let list = vec![
            self.tree.arg(None, at),
            self.tree.arg(None, state),
            self.tree.arg(Some("args#"), args),
        ];
        self.keyed(names.asks, list, true)
    }

    /// How the locals of the plain function are reached where a resumed turn
    /// stands: each kept one by the binder that holds it there, each bound
    /// to a value by its value.
    fn reach_by(&self, stop: &Stop, binders: &BTreeMap<u32, Symbol>) -> Rc<BTreeMap<u32, Reach>> {
        let mut reach = BTreeMap::new();
        for (level, local) in &stop.seen.locals {
            if let Some(value) = local.value {
                reach.insert(*level, Reach::Value(value));
            }
        }
        for (level, name) in binders {
            reach.insert(*level, Reach::Name(*name));
        }
        Rc::new(reach)
    }

    /// The child of the `await` numbered `at` stepped in its slot, and what
    /// follows (`lang.md` 2.5): where the code first runs into the `await`
    /// (`starts`), the empty slot is taken at the child's arguments and the
    /// child's first state is written; at the resumption, the slot is held
    /// at that type already. The step is `std.driver.step_machine`, with
    /// what woke the task. Where the child waits, the task waits on the same
    /// request, its state keeping the child's; where the child ends, its
    /// result is the value of the `await`, and the code after runs.
    fn step_child(
        &mut self,
        at: usize,
        machine: (TermId, u32),
        starts: bool,
        cont: &Cont,
        out: &mut Vec<StmtId>,
    ) -> Elab<'r, ExprId> {
        // Where it resumes, the arguments are the ones the state read holds.
        let args = match starts {
            true => format!("a#{at}"),
            false => format!("ra#{at}"),
        };
        let was = self.child_args.replace((at, args.clone()));
        let made = self.child_stepped(at, machine, starts, cont, out, &args);
        self.child_args = was;
        made
    }

    /// [`Lowering::step_child`], with the arguments of the child by the name
    /// `arguments`.
    fn child_stepped(
        &mut self,
        at: usize,
        machine: (TermId, u32),
        starts: bool,
        cont: &Cont,
        out: &mut Vec<StmtId>,
        args: &str,
    ) -> Elab<'r, ExprId> {
        let reach = Rc::new(BTreeMap::new());
        let child = format!("child#{at}");
        let args = args.to_string();
        // `child#k: Pointer(std.driver.Slot(F, a#k)) = at#.slots.c#j.pointer;`, at
        // the slot of the callee.
        let slot_ty = {
            let f = self.core_of(machine.0, machine.1, reach.clone());
            let former = self.tree.path(&["std", "driver", "Slot"]);
            let args = self.tree.name(&args);
            let list = [self.tree.arg(None, f), self.tree.arg(None, args)];
            let slot = self.tree.call(former, &list);
            let reference = self.tree.path(&["std", "memory", "Pointer"]);
            let arg = self.tree.arg(None, slot);
            self.tree.call(reference, &[arg])
        };
        let address = {
            let at_name = self.tree.name("at#");
            let slots = self.tree.field(at_name, "slots");
            let slot = self.tree.field(slots, &format!("c#{}", self.slot_of(at)));
            self.tree.expr(Expr::AddressOf(slot))
        };
        let pat = self.tree.pat_named(&child);
        out.push(self.tree.let_stmt(pat, Some(slot_ty), address, None));
        let part = |this: &mut Self, path: &[&str]| -> ExprId {
            let mut place = this.tree.name(&child);
            for field in path {
                place = this.tree.field(place, field);
            }
            this.tree.expr(Expr::AddressOf(place))
        };
        if starts {
            // `(state = first#k, fresh = fe#k) = std.driver.start_machine(F = F,
            // args = a#k, at = child#k.frame.pointer);`: the child's start writes
            // its first state into its frame.
            let start = self.tree.path(&["std", "driver", "start_machine"]);
            let f = self.core_of(machine.0, machine.1, reach.clone());
            let args_value = self.tree.name(&args);
            let frame = part(self, &["frame"]);
            let list = [
                self.tree.arg(Some("arguments"), args_value),
                self.tree.arg(Some("at"), frame),
                self.tree.arg(Some("F"), f),
            ];
            let first = self.tree.call(start, &list);
            let state_sym = self.tree.sym("state");
            let fresh_sym = self.tree.sym("fresh");
            let fields = [
                (Some(state_sym), self.tree.pat_named(&format!("first#{at}"))),
                (Some(fresh_sym), self.tree.pat_named(&format!("fe#{at}"))),
            ];
            let pat = self.tree.pat_tuple(&fields);
            out.push(self.tree.let_stmt(pat, None, first, None));
        }
        // `.Ok(value = (next = n#k, after = after#k, own = back#k)) =
        // std.driver.step_machine(...) else { .Error(reason) { .Error(reason) } };`
        let step = {
            let step = self.tree.path(&["std", "driver", "step_machine"]);
            let frame = part(self, &["frame"]);
            let result = part(self, &["result"]);
            // The child is woken by what woke the parent: the start, or the
            // reply in the child's own mail where it resumes, at what the
            // child waits on in its slot, which the state keeps (`lang.md`
            // 2.5):
            // `(got = gw#k) = std.driver.woken_as(got = got#, same = kids#.ka#k);`
            let got = match starts {
                true => {
                    let fresh = self.tree.name(&format!("fe#{at}"));
                    let arg = self.tree.arg(Some("none"), fresh);
                    let start = self.tree.ctor("Start");
                    self.tree.call(start, &[arg])
                }
                false => {
                    let woken = self.tree.path(&["std", "driver", "woken_as"]);
                    let got = self.tree.name("got#");
                    let kids = self.tree.name("kids#");
                    let same = self.tree.field(kids, &format!("ka#{at}"));
                    let list = [
                        self.tree.arg(Some("got"), got),
                        self.tree.arg(Some("same"), same),
                    ];
                    let call = self.tree.call(woken, &list);
                    let got_sym = self.tree.sym("got");
                    let name = format!("gw#{at}");
                    let pat = self.tree.pat_named(&name);
                    let pat = self.tree.pat_tuple(&[(Some(got_sym), pat)]);
                    out.push(self.tree.let_stmt(pat, None, call, None));
                    self.tree.name(&name)
                }
            };
            let f = self.core_of(machine.0, machine.1, reach.clone());
            let args_value = self.tree.name(&args);
            let state = match starts {
                true => self.tree.name(&format!("first#{at}")),
                false => self.tree.name(&format!("s#{at}")),
            };
            let list = [
                self.tree.arg(Some("at"), frame),
                self.tree.arg(Some("out"), result),
                self.tree.arg(Some("got"), got),
                self.tree.arg(Some("F"), f),
                self.tree.arg(Some("arguments"), args_value),
                self.tree.arg(Some("state"), state),
            ];
            self.tree.call(step, &list)
        };
        let next_sym = self.tree.sym("next");
        let after_sym = self.tree.sym("after");
        let own_sym = self.tree.sym("own");
        let fields = [
            (Some(next_sym), self.tree.pat_named(&format!("n#{at}"))),
            (Some(after_sym), self.tree.pat_named(&format!("after#{at}"))),
            (Some(own_sym), self.tree.pat_named(&format!("back#{at}"))),
        ];
        let tuple = self.tree.pat_tuple(&fields);
        let value_sym = self.tree.sym("value");
        let ok = self.tree.pat_ctor("Ok", &[(value_sym, tuple)]);
        let reason = self.tree.pat_named("reason");
        let reason_sym = self.tree.sym("reason");
        let error = self.tree.pat_ctor("Error", &[(reason_sym, reason)]);
        let gone = {
            let reason = self.tree.name("reason");
            let arg = self.tree.arg(None, reason);
            let error = self.tree.ctor("Error");
            let error = self.tree.call(error, &[arg]);
            self.tree.block(&[], Some(error))
        };
        let exits = self.tree.out.add_branches(&[Branch {
            pat: error,
            body: gone,
        }]);
        out.push(self.tree.let_stmt(ok, None, step, Some(exits)));
        // The child waits: the task waits on the same request, which lies
        // in the child's mail, in the task's frame, with the same access.
        let wait = {
            let mut inner = Vec::new();
            let slot_sym = self.tree.sym("result");
            let cslot = self.tree.pat_named(&format!("cslot#{at}"));
            let pat = self.tree.pat_tuple(&[(Some(slot_sym), cslot)]);
            let back = self.tree.name(&format!("back#{at}"));
            inner.push(self.tree.let_stmt(pat, None, back, None));
            let Some((_, stop, _)) = self.conts.get(&at).cloned() else {
                return Err(ElabError::Core(CoreError::BadId));
            };
            let after = self.write_state(at, &stop, &mut inner)?;
            // `.Wait(kind = wk#k, box = wb#k, operation = wo#k, bound = wd#k, access = asking#)`,
            // handed up as it is.
            let parts = [
                ("kind", format!("wk#{at}")),
                ("box", format!("wb#{at}")),
                ("operation", format!("wo#{at}")),
                ("bound", format!("wd#{at}")),
                ("access", ASKING.to_string()),
            ];
            let list: Vec<Arg> = parts
                .iter()
                .map(|(field, name)| {
                    let value = self.tree.name(name);
                    self.tree.arg(Some(*field), value)
                })
                .collect();
            let wait = self.tree.ctor("Wait");
            let next = self.tree.call(wait, &list);
            let tail = self.ok_step(next, after);
            let fields: Vec<(Symbol, PatId)> = parts
                .iter()
                .map(|(field, name)| (self.tree.sym(field), self.tree.pat_named(name)))
                .collect();
            let pat = self.tree.pat_ctor("Wait", &fields);
            (pat, self.tree.block(&inner, Some(tail)))
        };
        // The child ends: its result is the value of the `await`.
        let done = {
            let mut inner = Vec::new();
            let move_out = self.tree.path(&["std", "memory", "move_out"]);
            let address = part(self, &["result"]);
            let arg = self.tree.arg(Some("at"), address);
            let call = self.tree.call(move_out, &[arg]);
            let got_sym = self.tree.sym("got");
            let value = self.tree.pat_named(&format!("r#{at}"));
            let pat = self.tree.pat_tuple(&[(Some(got_sym), value)]);
            inner.push(self.tree.let_stmt(pat, None, call, None));
            // `std.driver.emptied(at = at#.slots.pointer);`: the slots whole and
            // empty again, the child's at any arguments, so the next `await`
            // on the callee takes it at its own (`lang.md` 2.10). No other
            // child runs: awaits run one after another.
            let emptied = self.tree.path(&["std", "driver", "emptied"]);
            // Where the frame holds cells of locals, only the child's slot
            // is asked empty: the cells hold what they hold (`lang.md` 4.11).
            let address = {
                let at_name = self.tree.name("at#");
                let slots = self.tree.field(at_name, "slots");
                let place = match self.frame_cells.is_empty() {
                    true => slots,
                    false => self.tree.field(slots, &format!("c#{}", self.slot_of(at))),
                };
                self.tree.expr(Expr::AddressOf(place))
            };
            let list = [self.tree.arg(Some("at"), address)];
            let call = self.tree.call(emptied, &list);
            inner.push(self.tree.expr_stmt(call));
            let value = self.tree.name(&format!("r#{at}"));
            // In a loop written here the turn goes on in place; elsewhere
            // the code after the `await` is its part, written once.
            let tail = match in_place(&cont.rest) {
                true => self.go_on(cont, value, &mut inner)?,
                false => {
                    let Some((_, stop, _)) = self.conts.get(&at).cloned() else {
                        return Err(ElabError::Core(CoreError::BadId));
                    };
                    self.call_after(at, &stop, value, &mut inner)?
                }
            };
            let pat = self.tree.pat_ctor("Done", &[]);
            (pat, self.tree.block(&inner, Some(tail)))
        };
        let next = self.tree.name(&format!("n#{at}"));
        Ok(self.tree.matching(next, &[wait, done]))
    }

    /// A `loop` that holds an `await` where the code runs into it: written
    /// in place in a loop written already, so that its turns go on there,
    /// and elsewhere the call of its part (`lang.md` 2.5).
    fn enter_loop(
        &mut self,
        looped: ExprId,
        after: &Rc<Vec<Frame>>,
        out: &mut Vec<StmtId>,
    ) -> Elab<'r, ExprId> {
        let Some(number) = self.loops.get(&looped).copied() else {
            return Err(never(self.ctx, looped, "a loop with no number"));
        };
        if in_place(after) {
            return self.write_loop(looped, after, None);
        }
        // Each state from its first value, or from the variable of its name
        // where one is in scope there; a state with neither is found.
        let Expr::Loop(id) = *self.tree.src.expr(looped) else {
            return Err(never(self.ctx, looped, "a loop that is no loop"));
        };
        let Some(data) = self.tree.src.loop_data(id).copied() else {
            return Err(never(self.ctx, looped, "a loop with no data"));
        };
        let entry = self.entries.get(&number).cloned();
        let mut given = Vec::new();
        for state in self.tree.src.loop_states(data.states).to_vec() {
            let value = match state.start {
                Some(start) => self.copy_expr(start)?,
                None => {
                    let in_scope = entry.as_ref().is_some_and(|seen| {
                        seen.locals.iter().any(|(level, local)| {
                            local.sym == Some(state.name.sym)
                                && visible(seen, *level, state.name.sym)
                        })
                    });
                    if !in_scope {
                        continue;
                    }
                    self.tree.name_of(state.name.sym)
                }
            };
            given.push(Arg {
                name: Some(state.name),
                value,
            });
        }
        self.call_loop(number, looped, after, given, false, out)
    }

    /// A `loop` that holds an `await`, written in the step (`lang.md` 2.5,
    /// 2.8): the same states, from their first values or, in the loop's
    /// part, from the binders `starts` names for them, and the body cut. A
    /// stop inside is an exit of the loop whose value is the step's result,
    /// and what follows the loop, `after`, is written into each other exit.
    /// Its label is the program's, or `loop#d` at the depth `d` of the loops
    /// written around it: a loop around it whose `self(...)` that code
    /// reaches is called by its label, since the loop is the last statement
    /// of that loop's body (`lang.md` 2.14).
    fn write_loop(
        &mut self,
        looped: ExprId,
        after: &Rc<Vec<Frame>>,
        starts: Option<&BTreeMap<Symbol, ExprId>>,
    ) -> Elab<'r, ExprId> {
        let Expr::Loop(id) = *self.tree.src.expr(looped) else {
            return Err(never(self.ctx, looped, "a loop that is no loop"));
        };
        let Some(data) = self.tree.src.loop_data(id).copied() else {
            return Err(never(self.ctx, looped, "a loop with no data"));
        };
        let states: Vec<LoopState> = self.tree.src.loop_states(data.states).to_vec();
        let mut copied = Vec::with_capacity(states.len());
        for state in &states {
            let start = match starts.and_then(|starts| starts.get(&state.name.sym)) {
                Some(value) => Some(*value),
                None => match state.start {
                    Some(start) => Some(self.copy_expr(start)?),
                    None => None,
                },
            };
            copied.push(LoopState {
                name: state.name,
                ty: match state.ty {
                    Some(ty) => Some(self.copy_expr(ty)?),
                    None => None,
                },
                start,
            });
        }
        copied.extend(self.written_states());
        copied.extend(self.frame_states(looped));
        let depth = after
            .iter()
            .filter(|frame| {
                matches!(
                    frame.looped,
                    Some((_, Within::Inside(_) | Within::Around(_)))
                )
            })
            .count();
        let label = match data.label {
            Some(label) => label,
            None => self.tree.ident(&format!("loop#{depth}")),
        };
        let mut frames = vec![Frame {
            bind: None,
            stmts: Vec::new(),
            tail: None,
            looped: Some((looped, Within::Inside(label))),
        }];
        // A loop written around this one is reached from its body by its
        // label.
        frames.extend(after.iter().map(|frame| {
            Frame {
                looped: frame
                    .looped
                    .map(|(looped, within)| (looped, within.around())),
                ..frame.clone()
            }
        }));
        let (stmts, tail) = block_parts(self.tree.src, data.body);
        let mut body = Vec::new();
        let value = self.lower(&stmts, tail.map(Val::Source), &Rc::new(frames), &mut body)?;
        let body = self.tree.block(&body, Some(value));
        let states = self.tree.out.add_loop_states(&copied);
        let made = self.tree.out.add_loop(LoopData {
            label: Some(label),
            states,
            body,
            ..data
        });
        Ok(self.tree.expr(Expr::Loop(made)))
    }

    /// The tokens a stop or the end of the body takes in a loop the step
    /// writes, as states of it: the cell of the state, the slot of the result,
    /// what the step holds of its slots, the slots of its children and its
    /// mails, and the mask of the thread. A write through an address in the body of a loop makes the
    /// access a state (`lang.md` 2.14). Each holds at every turn what it held
    /// at the entry: only an exit takes it, and every exit of such a loop ends
    /// in the step's result. The outermost loop finds each by search, since
    /// no variable of those names is in scope there; a loop inside it starts
    /// from the states of the loop around, which no turn used.
    ///
    /// No child runs where a turn starts: a child started in a turn ends
    /// before the code after its `await` runs, or the step stops there and
    /// leaves the loop. So the slots are empty at each turn, every mail too.
    ///
    /// ```text
    /// cell#: std.memory.Access(at#.state.pointer, .Uninitialized),
    /// slot#: std.memory.Access(out#, .Uninitialized),
    /// kids#: std.memory.Access(at#.slots.pointer, .Uninitialized),
    /// mask#: std.invariant.Mask(thread#, .Top),
    /// ```
    fn written_states(&mut self) -> Vec<LoopState> {
        let token = |this: &mut Self, field: &str, content: ExprId| -> ExprId {
            let at = this.tree.name("at#");
            let place = this.tree.field(at, field);
            let address = this.tree.expr(Expr::AddressOf(place));
            let access = this.tree.path(&["std", "memory", "Access"]);
            let list = [this.tree.arg(None, address), this.tree.arg(None, content)];
            this.tree.call(access, &list)
        };
        let mut states = Vec::new();
        // The step took the state out of its cell at entry (`lang.md` 4.11).
        let empty = self.tree.ctor("Uninitialized");
        let ty = token(self, "state", empty);
        states.push(LoopState {
            name: self.tree.ident("cell#"),
            ty: Some(ty),
            start: None,
        });
        let ty = {
            let out = self.tree.name("out#");
            let uninit = self.tree.ctor("Uninitialized");
            let access = self.tree.path(&["std", "memory", "Access"]);
            let list = [self.tree.arg(None, out), self.tree.arg(None, uninit)];
            self.tree.call(access, &list)
        };
        states.push(LoopState {
            name: self.tree.ident("slot#"),
            ty: Some(ty),
            start: None,
        });
        // With cells in the frame, the tokens of the slots are a state of
        // their own, `cells#` (see `Lowering::frame_states`). No request is
        // out where a turn starts, so each mail is empty: a stop leaves the
        // loop.
        if (!self.futures.is_empty() || !self.mails.is_empty()) && self.frame_cells.is_empty() {
            let uninit = self.tree.ctor("Uninitialized");
            let ty = token(self, "slots", uninit);
            states.push(LoopState {
                name: self.tree.ident("kids#"),
                ty: Some(ty),
                start: None,
            });
        }
        // A token the loop captured and an exit took would have the body
        // elaborated again for it (`lang.md` 2.14).
        let ty = mask_type(self.tree);
        states.push(LoopState {
            name: self.tree.ident(MASK),
            ty: Some(ty),
            start: None,
        });
        states
    }

    /// What runs after an `await`, with `value` as the value of the `await`:
    /// its binding, the rest of its block, and the frames outside.
    fn go_on(&mut self, cont: &Cont, reply: ExprId, out: &mut Vec<StmtId>) -> Elab<'r, ExprId> {
        // The fields read off it, and the `match` on it, whose value goes
        // where the `await`'s would.
        let mut reply = reply;
        for field in &cont.around.fields {
            reply = self.tree.expr(Expr::Path {
                base: reply,
                field: *field,
            });
        }
        if let Some(branches) = cont.around.matched {
            let rest = match cont.binding {
                Binding::Tail => cont.rest.clone(),
                Binding::Let(..) | Binding::Expr => {
                    let bind = match cont.binding {
                        Binding::Let(pat, ty, _) => Some((pat, ty)),
                        _ => None,
                    };
                    let mut frames = vec![Frame {
                        bind,
                        stmts: cont.stmts.clone(),
                        tail: cont.tail,
                        looped: None,
                    }];
                    frames.extend(cont.rest.iter().cloned());
                    Rc::new(frames)
                }
            };
            return self.cut_match_on(reply, branches, &rest);
        }
        Ok(match cont.binding {
            Binding::Let(pat, ty, exits) => {
                let pat = self.copy_pat(pat)?;
                let ty = match ty {
                    Some(ty) => Some(self.copy_expr(ty)?),
                    None => None,
                };
                let exits = match exits {
                    Some(exits) => Some(self.exit_branches(exits, &cont.rest)?),
                    None => None,
                };
                out.push(self.tree.let_stmt(pat, ty, reply, exits));
                self.lower(&cont.stmts, cont.tail.map(Val::Source), &cont.rest, out)?
            }
            Binding::Expr => {
                out.push(self.tree.expr_stmt(reply));
                self.lower(&cont.stmts, cont.tail.map(Val::Source), &cont.rest, out)?
            }
            Binding::Tail => self.flow(Some(Val::Made(reply)), &cont.rest, out)?,
        })
    }

    // ---- what a state keeps ------------------------------------------------------

    /// What the state after an `await` keeps (`lang.md` 2.5): what the code
    /// after it reads by name, the tokens nothing used yet, an erased copy of
    /// each value its request names that is not kept otherwise, and every
    /// erased value the types of those name. What the driver gives is found
    /// again after the stop, and is not kept.
    fn stop_of(&mut self, at: usize, node: ExprId, cont: &Cont) -> Elab<'r, Stop> {
        let Some(seen) = self.seen.get(&at).cloned() else {
            return Err(not_kept(
                self.ctx,
                node,
                "this `await` was not checked in the body".to_string(),
            ));
        };
        let named = cont_names(self.tree.src, cont);
        let looped: BTreeSet<Symbol> = cont
            .rest
            .iter()
            .filter_map(|frame| frame.looped)
            .flat_map(|(looped, _)| bound_in(self.tree.src, looped))
            .collect();
        let mut stop = self.stop_with(Some(at), node, seen, named, looped, BTreeSet::new())?;
        stop.unseen = self.unseen.contains(&at);
        Ok(stop)
    }

    /// What the part of the loop numbered `number` takes where the step
    /// enters it, as a stop keeps it: what the loop and the code after it
    /// read by name, the tokens nothing used yet, and the facts of those,
    /// from what the plain function showed where the loop starts. `after`
    /// is the frames after the loop.
    fn entry_stop(&mut self, number: usize, looped: ExprId, after: &[Frame]) -> Elab<'r, Stop> {
        let Some(seen) = self.entries.get(&number).cloned() else {
            return Err(not_kept(
                self.ctx,
                looped,
                "this loop was not checked in the body".to_string(),
            ));
        };
        let src = self.tree.src;
        let mut walk = Free {
            src,
            bound: Vec::new(),
            out: BTreeSet::new(),
        };
        if let Expr::Loop(id) = *src.expr(looped)
            && let Some(data) = src.loop_data(id).copied()
        {
            // The first values are read where the loop is entered, and given
            // to the part; a type the part writes of a state whose type is
            // not written is read off what its first value names.
            for state in src.loop_states(data.states).to_vec() {
                match (state.ty, state.start) {
                    (Some(ty), _) => walk.expr(ty),
                    (None, Some(start)) => walk.expr(start),
                    (None, None) => {}
                }
                walk.bound.push(state.name.sym);
            }
            if let Some(label) = data.label {
                walk.bound.push(label.sym);
            }
            walk.expr(data.body);
        }
        walk.bound.clear();
        let cont = Cont {
            binding: Binding::Expr,
            around: Around::default(),
            stmts: Vec::new(),
            tail: None,
            rest: Rc::new(after.to_vec()),
        };
        let mut named = walk.out;
        named.extend(cont_names(src, &cont));
        let mut looped_names = bound_in(src, looped);
        for frame in after {
            if let Some((outer, _)) = frame.looped {
                looped_names.extend(bound_in(src, outer));
            }
        }
        // What the first values of the states take where the loop starts:
        // a token a state is found as, and a local a first value is whole,
        // which it moves. The caller gives the first values, and the part
        // does not take them again.
        let mut taken = BTreeSet::new();
        if let Some(inner) = lus_syntax::ast::async_awaits(src, looped)
            .first()
            .and_then(|node| self.numbers.get(node))
            .and_then(|at| self.seen.get(at))
            .cloned()
        {
            for (level, local) in inner.locals.range(seen.depth..) {
                let Some(value) = local.value else {
                    break;
                };
                let whole = matches!(self.ctx.cx().store().term(value), Some(Term::Var(_)));
                for named in free_levels(self.ctx.cx(), value, *level)? {
                    let token = seen
                        .locals
                        .get(&named)
                        .is_some_and(|local| local.held == Held::Token);
                    if named < seen.depth && (whole || token) {
                        taken.insert(named);
                    }
                }
            }
        }
        self.stop_with(None, looped, seen, named, looped_names, taken)
    }

    /// [`Lowering::stop_of`], of the `await` numbered `at` or, with none, of
    /// the entry of a loop, from what was seen there, the names the code
    /// after it reads, and the names a loop around it binds.
    fn stop_with(
        &mut self,
        at: Option<usize>,
        node: ExprId,
        seen: Rc<Seen>,
        named: BTreeSet<Symbol>,
        looped: BTreeSet<Symbol>,
        taken: BTreeSet<u32>,
    ) -> Elab<'r, Stop> {
        let (want, want_level) = match (at, seen.want, seen.child) {
            (Some(at), Some((want, level)), _) => {
                let (want, level) = self.through_equation(&seen, at, want, level);
                (Some(want), level)
            }
            // A future names no request: what it waits on is the child's,
            // read off the slot.
            (Some(_), None, Some((machine, level))) => (Some(machine), level),
            (Some(_), None, None) => {
                return Err(never(
                    self.ctx,
                    node,
                    "an `await` whose request the plain function does not hand up",
                ));
            }
            (None, _, _) => (None, 0),
        };
        let child = seen.child.filter(|_| seen.want.is_none() && at.is_some());
        // The future an `await` waits on is made and taken apart where it
        // stands, before the stop: what its operand reads by name went into
        // it, and does not live across the stop (`lang.md` 2.5).
        let mut awaited: BTreeSet<u32> = match (child, *self.tree.src.expr(node)) {
            (Some(_), Expr::Await(operand)) => {
                let mut walk = Free {
                    src: self.tree.src,
                    bound: Vec::new(),
                    out: BTreeSet::new(),
                };
                walk.expr(operand);
                walk.out
                    .iter()
                    .filter_map(|sym| {
                        seen.locals
                            .iter()
                            .rev()
                            .find(|(_, local)| local.sym == Some(*sym))
                            .map(|(level, _)| *level)
                    })
                    .collect()
            }
            _ => BTreeSet::new(),
        };
        // What the first values of a loop's states take.
        awaited.extend(&taken);
        let excluded = |local: &SeenLocal| {
            local.sym.is_some_and(|sym| {
                let text = self.tree.interner.get(sym);
                text == PERFORM
                    || text == CHILD
                    || text.starts_with("want#")
                    || GIVEN.contains(&text)
            })
        };
        // A key is a binder of every part, never a field of a state
        // (`lang.md` 2.5).
        let keys = u32::try_from(self.keys.len()).unwrap_or(u32::MAX);
        let mut kept: BTreeMap<u32, How> = BTreeMap::new();
        // What the code after reads by name.
        for sym in named {
            let Some((level, local)) = seen
                .locals
                .iter()
                .rev()
                .find(|(_, local)| local.sym == Some(sym))
            else {
                continue;
            };
            if excluded(local) || *level < keys {
                continue;
            }
            // A token the body used before the stop is not there to keep: in
            // a loop the code after names a state again where `self` gives it
            // anew. So is one the future awaited took, which went into the
            // child's arguments.
            if local.held == Held::Token
                && (!seen.unused.iter().any(|(root, _, _)| root == level)
                    || awaited.contains(level))
            {
                continue;
            }
            let how = match (local.held, self.alias_held(&seen, *level, local)) {
                // A local with an address whose cell is in the frame stays
                // there: the state keeps what it holds erased (`lang.md`
                // 2.10, 4.11).
                _ if let Some(k) = self.frame_of(&seen, *level) => How::Frame(k),
                // Any other local with an address is read through its cell;
                // the state keeps what the cell holds, by value, and the
                // step gives it a cell again where it binds it (`lang.md`
                // 2.10).
                (Held::Erased, _) if seen.places.contains(level) => How::Kept(Held::Many),
                // A name bound to another local, `first = reply#0`, is kept
                // as that local is held: the code after reads it in the
                // program.
                (Held::Erased, Some(held)) => How::Kept(held),
                // A name bound to a value in hand, `x: u64 = 1`, is a
                // definition the plain function reads through, and the code
                // after reads it in the program: the state keeps its value.
                (Held::Erased, None) if local.value.is_some() && !local.zero && !local.token => {
                    How::Kept(Held::Many)
                }
                (Held::Erased, None) => How::Erased,
                (held, _) => How::Kept(held),
            };
            kept.insert(*level, how);
        }
        // A cell in the frame that holds a value is kept so, named after the
        // stop or not: its access is among the tokens of the slots, and the
        // cell ends where its local's scope does (`lang.md` 2.10, 4.11).
        for (level, place) in &seen.frames {
            if place.held != CellHeld::Full || place.sym.is_none() || kept.contains_key(level) {
                continue;
            }
            if let Some(k) = self.frame_of(&seen, *level) {
                kept.insert(*level, How::Frame(k));
            }
        }
        // A token the request names goes into the request where the call
        // that answers it takes it, after the scope was noted: the reply
        // gives it back, and the state does not keep it (`lang.md` 4.11).
        let into_request = match (child, want) {
            (None, Some(want)) => self.named_in_value(&seen, want, want_level)?,
            _ => BTreeSet::new(),
        };
        // The tokens nothing used yet: the code after finds them by type.
        for (root, steps, path) in &seen.unused {
            let Some(local) = seen.locals.get(root) else {
                continue;
            };
            if excluded(local)
                || into_request.contains(root)
                || kept.contains_key(root)
                || seen.cells.contains(root)
                || awaited.contains(root)
            {
                continue;
            }
            // What holds the access of the cell of a local, as `placed`
            // gives it back, is of that cell.
            let names = self.through_values(&seen, local.ty, *root)?;
            if names.iter().any(|named| seen.cells.contains(named)) {
                continue;
            }
            if *steps > 0 {
                let text = local
                    .sym
                    .map_or("a value with no name", |sym| self.tree.interner.get(sym));
                return Err(cannot_keep(
                    self.ctx,
                    node,
                    format!(
                        "`{text}` cannot live across this `await`: its field `{path}` is a token that nothing after it names"
                    ),
                    "a state keeps a token that nothing used yet by its own name, and one in a field of a record has none",
                    format!(
                        "name `{text}` after the `await`, which keeps it whole, or take it apart before it: `.C(field = name, ...) = {text};`, or `(field = name, ...) = {text};` for a tuple"
                    ),
                ));
            }
            kept.insert(*root, How::Kept(Held::Token));
        }
        // What the request names, through the transparent bindings it reads.
        let named_by_request = match (child, want) {
            (None, Some(want)) => self.through_values(&seen, want, want_level)?,
            _ => BTreeSet::new(),
        };
        // A value of an `await` the request reads through the program's
        // name for it is kept by that name, as a type that names it is (see
        // `keep_named`).
        let mut aliased = BTreeMap::new();
        for level in named_by_request {
            let level = match self.named_alias(&seen, level) {
                Some(alias) => {
                    aliased.insert(level, alias);
                    alias
                }
                None => level,
            };
            let Some(local) = seen.locals.get(&level) else {
                continue;
            };
            if kept.contains_key(&level) || level < keys {
                continue;
            }
            if excluded(local) {
                let text = local.sym.map_or("", |sym| self.tree.interner.get(sym));
                return Err(cannot_keep(
                    self.ctx,
                    node,
                    format!(
                        "this request names `{text}`, which the driver gives the step again where it resumes"
                    ),
                    GIVEN_WHY,
                    format!(
                        "build the request of what the task holds; `{text}` is the driver's, and the body names it again after the `await`"
                    ),
                ));
            }
            // The state keeps it erased: the request, which may take it, is
            // rebuilt from the state only in types (`lang.md` 2.5).
            if local
                .sym
                .filter(|sym| visible(&seen, level, *sym))
                .is_none()
            {
                // A proof the checker found for the request reads the facts
                // in scope, one a pattern left out among them.
                if let Some(origin) = &local.origin {
                    return Err(cannot_keep(
                        self.ctx,
                        node,
                        format!("this request names {origin}, which has no name"),
                        "the state keeps a copy of each value the request names, by the name that reaches it where the step resumes",
                        "name it where it is bound, `.Yes(proof = below) = i < n`, and leave the argument that reads it out: the checker finds it from that name".to_string(),
                    ));
                }
                return Err(not_kept(
                    self.ctx,
                    node,
                    "this request names a value with no name, which the state keeps a copy of: bind it to a name".to_string(),
                ));
            }
            kept.insert(level, How::Erased);
        }
        // The address of the cell of an `alloca` in the frame is the same at
        // every step: the step binds its names to it again where it resumes,
        // and the state keeps none of them (`lang.md` 4.11).
        let mut frame_addresses = Vec::new();
        for (cell, place) in &seen.frames {
            if place.sym.is_some() {
                continue;
            }
            let Some(k) = self.frame_of(&seen, *cell) else {
                continue;
            };
            let Some(name) = self.alloca_address_name(k) else {
                continue;
            };
            let found = seen
                .locals
                .iter()
                .rev()
                .find(|(level, local)| **level > *cell && local.sym == Some(name));
            if let Some((level, _)) = found {
                kept.remove(level);
                frame_addresses.push((*level, name, k));
            }
        }
        let in_frame = |level: &u32| {
            self.frame_of(&seen, *level).is_some()
                || frame_addresses.iter().any(|(at, _, _)| at == level)
        };
        // The child's arguments: the state keeps erased what they name, as
        // what a request names, and their equation to `fa#k`, so the result
        // the child gives where the parent resumes is at the values the
        // parent passed (`lang.md` 4.11). A state of a loop around the
        // `await` is kept as any other: the loop written again where the
        // step resumes starts it from its field. An argument that names a
        // cell of the frame cannot be in a state, which names no frame, and
        // one that names a value with no name the step can read, as a proof
        // the checker decided over the whole scope does, cannot either; the
        // child's arguments are then the slot's alone. A name the lowering
        // made for itself, with a `#`, is no name the step binds.
        let args = match (child, seen.args) {
            (Some(_), Some((args, level))) => {
                let named = |at: &u32| {
                    *at < keys
                        || kept.contains_key(at)
                        || seen.locals.get(at).is_some_and(|local| {
                            !excluded(local)
                                && !seen.cells.contains(at)
                                && !in_frame(at)
                                && local.sym.is_some_and(|sym| {
                                    visible(&seen, *at, sym)
                                        && !self.tree.interner.get(sym).contains('#')
                                })
                        })
                };
                let mut through = BTreeMap::new();
                let mut reached = true;
                let mut todo = vec![(args, level)];
                let mut read = BTreeSet::new();
                'names: while let Some((term, depth)) = todo.pop() {
                    for at in free_levels(self.ctx.cx(), term, depth)? {
                        if named(&at) {
                            through.insert(at, at);
                            continue;
                        }
                        // A value the checker bound for itself and the
                        // program named, `first = reply#0`, is read by the
                        // program's name.
                        if let Some(alias) = self
                            .aliases_of(&seen, at)
                            .into_iter()
                            .find(|alias| named(alias))
                        {
                            through.insert(at, alias);
                            continue;
                        }
                        // One it bound with no name, as a cast does, is read
                        // through its value, as every part reads it.
                        match seen.locals.get(&at).and_then(|local| local.value) {
                            Some(value) if !seen.cells.contains(&at) && !in_frame(&at) => {
                                if read.insert(at) {
                                    todo.push((value, at));
                                }
                            }
                            _ => {
                                reached = false;
                                break 'names;
                            }
                        }
                    }
                }
                match reached {
                    true => {
                        for at in through.values() {
                            if *at >= keys {
                                kept.entry(*at).or_insert(How::Erased);
                            }
                        }
                        through.retain(|at, alias| at != alias);
                        Some(ChildArgs {
                            term: args,
                            level,
                            through,
                        })
                    }
                    false => None,
                }
            }
            _ => None,
        };
        // An erased local whose type holds a type is reached by its
        // definition where that reads only the keys and what the state may
        // keep: the state keeps what the definition reads, and no field of
        // the local (`lang.md` 2.5).
        let mut defined = Vec::new();
        let candidates: Vec<u32> = kept
            .iter()
            .filter(|(level, how)| **how == How::Erased && **level >= keys)
            .map(|(level, _)| *level)
            .collect();
        for level in candidates {
            let Some(local) = seen.locals.get(&level) else {
                continue;
            };
            let (Some(value), Some(user)) = (
                local.value,
                local.sym.filter(|sym| visible(&seen, level, *sym)),
            ) else {
                continue;
            };
            if looped.contains(&user) || !self.holds_a_type(local.ty) {
                continue;
            }
            let read = self.through_values(&seen, value, level)?;
            let reached = read.iter().all(|at| {
                *at < keys
                    || kept.contains_key(at)
                    || seen.locals.get(at).is_some_and(|other| {
                        !excluded(other)
                            && !seen.cells.contains(at)
                            && !in_frame(at)
                            && other.sym.is_some_and(|sym| {
                                visible(&seen, *at, sym)
                                    && !self.tree.interner.get(sym).contains('#')
                            })
                    })
            });
            if !reached {
                continue;
            }
            for at in read {
                if at >= keys {
                    kept.entry(at).or_insert(How::Erased);
                }
            }
            kept.remove(&level);
            defined.push(Defined {
                level,
                user: Some(user),
                value: Some(value),
            });
        }
        // What the types of what is kept name, erased. A fact below is kept
        // where it names only kept values, and these are kept values: so
        // they are reached first (`lang.md` 2.5).
        let roots: Vec<u32> = kept.keys().copied().collect();
        self.keep_named(
            &seen,
            &mut kept,
            &mut aliased,
            &roots,
            keys,
            &in_frame,
            &excluded,
            node,
        )?;
        // The facts the checker holds of what is kept: each local whose type
        // is a fact of numbers or an equation of addresses that names only
        // kept values, so that the code after the stop is checked under what
        // the code before it knew (`lang.md` 2.5). A fact has no bytes, and
        // the stop leaves it out, for the checker to decide again (`lang.md`
        // 3.1). One that names a cell in the frame is kept in `SlotAccess`.
        let mut kids_levels = Vec::new();
        for (level, local) in &seen.locals {
            if kept.contains_key(level)
                || local.held == Held::Token
                || local.value.is_some()
                || excluded(local)
                || !self.a_fact(local.ty)
            {
                continue;
            }
            let names = self.through_values(&seen, local.ty, *level)?;
            if names.is_empty()
                || !names.iter().all(|named| {
                    *named < keys
                        || kept.contains_key(named)
                        || in_frame(named)
                        || self
                            .named_alias(&seen, *named)
                            .is_some_and(|alias| kept.contains_key(&alias))
                })
            {
                continue;
            }
            // A fact of the cell of a local, where it is placed, is of that
            // cell, which ends at the stop: the step gives the local a cell
            // of its own, and states it again there (`lang.md` 2.10, 4.6).
            // A cell in the frame does not end, and keeps its address.
            if names
                .iter()
                .any(|named| seen.cells.contains(named) && self.frame_of(&seen, *named).is_none())
            {
                continue;
            }
            for named in &names {
                if let Some(alias) = self
                    .named_alias(&seen, *named)
                    .filter(|alias| !kept.contains_key(named) && kept.contains_key(alias))
                {
                    aliased.insert(*named, alias);
                }
            }
            match names.iter().any(in_frame) {
                true => kids_levels.push(*level),
                false => {
                    kept.insert(*level, How::Fact);
                }
            }
        }
        // What the types of the facts name, erased: kept values all, but for
        // the facts of the frame's cells, whose types may name more.
        self.keep_named(
            &seen,
            &mut kept,
            &mut aliased,
            &kids_levels,
            keys,
            &in_frame,
            &excluded,
            node,
        )?;
        // The child's arguments, where they hold a type and the state names
        // them, are that term, and no field keeps them (`lang.md` 2.5).
        let args_defined = args
            .as_ref()
            .is_some_and(|args| self.args_hold_a_type(args.term));
        // A parameter whose type holds a type is read through the
        // arguments, and no field keeps it (`lang.md` 2.5).
        for (index, level) in self.param_levels.clone().into_iter().enumerate() {
            if !self.param_defined(index) || kept.remove(&level).is_none() {
                continue;
            }
            let user = seen
                .locals
                .get(&level)
                .and_then(|local| local.sym)
                .filter(|sym| visible(&seen, level, *sym) && !self.through_defined.contains(sym));
            defined.push(Defined {
                level,
                user,
                value: None,
            });
        }
        let mut fields = Vec::new();
        for (index, (level, how)) in kept.iter().enumerate() {
            let Some(local) = seen.locals.get(level) else {
                continue;
            };
            if index >= MACHINE_LIMIT / 2 {
                return Err(not_kept(
                    self.ctx,
                    node,
                    "a state keeps 128 fields at most".to_string(),
                ));
            }
            let user = local.sym.filter(|sym| visible(&seen, *level, *sym));
            fields.push(Field {
                level: *level,
                field: self.tree.sym(&format!("f#{index}")),
                user,
                how: *how,
                ty: local.ty,
            });
        }
        let mut kids_facts = Vec::new();
        for (index, level) in kids_levels.iter().enumerate() {
            let Some(local) = seen.locals.get(level) else {
                continue;
            };
            kids_facts.push(Field {
                level: *level,
                field: self.tree.sym(&format!("kf#{index}")),
                user: None,
                how: How::Fact,
                ty: local.ty,
            });
        }
        // Two names the program gave one value of an `await`, `first =
        // reply#0` and `second = first`, are one value. Where a stop keeps
        // them, it reads the value by one of them, and keeps the definition
        // of each other one as its equation to that one (`lang.md` 2.5).
        let store = self.ctx.cx().store();
        let roots: Vec<u32> = kept
            .keys()
            .filter_map(|level| {
                let value = seen.locals.get(level)?.value?;
                let Some(Term::Var(Ix(ix))) = store.term(value) else {
                    return None;
                };
                level.checked_sub(ix.checked_add(1)?)
            })
            .collect();
        for root in roots {
            if aliased.contains_key(&root) || self.named_alias(&seen, root).is_none() {
                continue;
            }
            if let Some(alias) = self
                .aliases_of(&seen, root)
                .into_iter()
                .find(|alias| kept.contains_key(alias))
            {
                aliased.insert(root, alias);
            }
        }
        // The definition of each kept local bound to a value whose value
        // names only kept values, as an equation kept erased.
        let mut eqs = Vec::new();
        for field in &fields {
            let Some(value) = seen.locals.get(&field.level).and_then(|local| local.value) else {
                continue;
            };
            if !matches!(field.how, How::Kept(_) | How::Erased) {
                continue;
            }
            // A local with an address is what its cell holds, which a write
            // changes: what it was bound to says nothing of it at the stop.
            if seen.places.contains(&field.level) {
                continue;
            }
            let names = self.through_values(&seen, value, field.level)?;
            if !names.iter().all(|named| {
                *named < keys
                    || kept.contains_key(named)
                    || aliased
                        .get(named)
                        .is_some_and(|alias| *alias != field.level && kept.contains_key(alias))
            }) {
                continue;
            }
            if eqs.len() >= MACHINE_LIMIT / 4 {
                return Err(not_kept(
                    self.ctx,
                    node,
                    "a state keeps 64 definitions at most".to_string(),
                ));
            }
            eqs.push(Equation {
                level: field.level,
                of: field.field,
                field: self
                    .tree
                    .sym(&format!("f#{}", MACHINE_LIMIT / 2 + eqs.len())),
                value,
            });
        }
        // A kept local whose definition computes nothing from what the state
        // holds in the program is kept erased: the step binds it again to
        // its definition, so the state holds one word where it held two
        // (`lang.md` 2.5). A local a loop around the `await` binds as a
        // state starts that loop from its field, and is held.
        let mut held = kept;
        for eq in &eqs {
            let Some(field) = fields.iter().find(|field| field.level == eq.level) else {
                continue;
            };
            if field.how != How::Kept(Held::Many)
                || field.user.is_none_or(|user| looped.contains(&user))
                || seen.places.contains(&eq.level)
            {
                continue;
            }
            if self.computes_nothing(&seen, &held, keys, eq.value, eq.level, 0)? {
                held.insert(eq.level, How::Linked);
            }
        }
        for field in &mut fields {
            if let Some(how) = held.get(&field.level) {
                field.how = *how;
            }
        }
        Ok(Stop {
            kids_facts,
            frame_addresses,
            seen,
            fields,
            eqs,
            want,
            want_level,
            child,
            args,
            aliased,
            unseen: false,
            defined,
            args_defined,
        })
    }

    /// Keeps erased what the types of the locals at `roots` name, and what
    /// the types of those name in turn, each with the kept local it is read
    /// for, which an error names. A local the lowering bound for itself is
    /// kept by the name the program bound to it, noted in `aliased`.
    #[allow(clippy::too_many_arguments)]
    fn keep_named(
        &self,
        seen: &Seen,
        kept: &mut BTreeMap<u32, How>,
        aliased: &mut BTreeMap<u32, u32>,
        roots: &[u32],
        keys: u32,
        in_frame: &dyn Fn(&u32) -> bool,
        excluded: &dyn Fn(&SeenLocal) -> bool,
        node: ExprId,
    ) -> Elab<'r, ()> {
        let mut todo: Vec<TermId> = Vec::new();
        let mut depths: Vec<u32> = Vec::new();
        let mut owners: Vec<u32> = Vec::new();
        for level in roots {
            if let Some(local) = seen.locals.get(level) {
                todo.push(local.ty);
                depths.push(*level);
                owners.push(*level);
            }
        }
        while let (Some(term), Some(depth), Some(owner)) = (todo.pop(), depths.pop(), owners.pop())
        {
            for level in self.through_values(seen, term, depth)? {
                // The value of an `await` is bound to `reply#k`, a name only
                // the part after it binds. A type of the program reads it
                // where it was bound, `b = one(x = a).await` after `a =
                // reply#0`, and a later stop keeps it: by the program's name,
                // which every part that holds the value binds (`lang.md` 2.5).
                let level = match self.named_alias(seen, level) {
                    Some(alias) => {
                        aliased.insert(level, alias);
                        alias
                    }
                    None => level,
                };
                if kept.contains_key(&level)
                    || seen.cells.contains(&level)
                    || level < keys
                    || in_frame(&level)
                {
                    continue;
                }
                let Some(local) = seen.locals.get(&level) else {
                    continue;
                };
                if excluded(local) {
                    let text = local.sym.map_or("", |sym| self.tree.interner.get(sym));
                    let held = seen
                        .locals
                        .get(&owner)
                        .and_then(|owner| owner.sym)
                        .map_or("what lives across it", |sym| self.tree.interner.get(sym));
                    return Err(cannot_keep(
                        self.ctx,
                        node,
                        format!(
                            "`{held}` cannot live across this `await`: its type names `{text}`, which the driver gives again at each step"
                        ),
                        GIVEN_WHY,
                        format!(
                            "use `{held}` before the `await`, or make it again after it from what the driver gives there"
                        ),
                    ));
                }
                kept.insert(level, How::Erased);
                todo.push(local.ty);
                depths.push(level);
                owners.push(owner);
            }
        }
        Ok(())
    }

    /// The frame cell of the local at that level where an `await` saw it,
    /// when its cell is one.
    fn frame_of(&self, seen: &Seen, level: u32) -> Option<usize> {
        let place = seen
            .frames
            .get(&level)
            .or_else(|| seen.frames.values().find(|place| place.cell == level))?;
        self.frame_cells
            .iter()
            .position(|cell| cell.sym == place.sym && cell.site == place.site)
    }

    /// The cells in the frame whose local is in scope where the loop of
    /// the source `looped` is: its value is in the cell at every turn.
    fn frame_cells_live_at(&self, looped: ExprId) -> Vec<usize> {
        use lus_syntax::ast::NodeId;
        let src = self.tree.src;
        let within = |scope: &[NodeId]| {
            let mut todo: Vec<NodeId> = scope.to_vec();
            while let Some(node) = todo.pop() {
                if node == NodeId::Expr(looped) {
                    return true;
                }
                src.children_into(node, &mut todo);
            }
            false
        };
        self.frame_cells
            .iter()
            .enumerate()
            .filter(|(_, cell)| cell.sym.is_some() && within(&cell.scope))
            .map(|(k, _)| k)
            .collect()
    }

    /// The states a loop the step writes carries the cells of the frame in
    /// (`lang.md` 2.14): what each cell whose local is in scope holds, that
    /// it is filled, and the tokens of the record of slots, each slot of a
    /// child and each mail empty. Nothing writes them in a turn but a stop
    /// or the end, which leave the loop.
    ///
    /// ```text
    /// fc#k: ghost T = x, ffc#k: ghost Filled(fc#k),
    /// cells#: (record: std.memory.Shell(at#.slots.pointer, .Uninitialized),
    ///          c#j: std.memory.Access(at#.slots.c#j.pointer, .Uninitialized), ...,
    ///          l#k: std.memory.Access(at#.slots.l#k.pointer, .Initialized(fc#k)), ...,
    ///          m#K: std.memory.Access(at#.slots.m#K.pointer, .Uninitialized), ...),
    /// ```
    fn frame_states(&mut self, looped: ExprId) -> Vec<LoopState> {
        if self.frame_cells.is_empty() {
            return Vec::new();
        }
        let live = self.frame_cells_live_at(looped);
        let mut states = Vec::new();
        for k in &live {
            let Some(cell) = self.frame_cells.get(*k).cloned() else {
                continue;
            };
            let Some(sym) = cell.sym else {
                continue;
            };
            let reach = self.params_reach();
            let ty = self.core_of(cell.ty, cell.depth, reach);
            let ty = self.tree.marked(Mark::Zero, ty);
            let start = self.tree.name_of(sym);
            states.push(LoopState {
                name: self.tree.ident(&format!("fc#{k}")),
                ty: Some(ty),
                start: Some(start),
            });
            let head = self.tree.name("Filled");
            let of = self.tree.name(&format!("fc#{k}"));
            let arg = self.tree.arg(None, of);
            let ty = self.tree.call(head, &[arg]);
            let ty = self.tree.marked(Mark::Zero, ty);
            states.push(LoopState {
                name: self.tree.ident(&format!("ffc#{k}")),
                ty: Some(ty),
                start: None,
            });
        }
        let mut binders = Vec::new();
        let slots = {
            let at = self.tree.name("at#");
            let slots = self.tree.field(at, "slots");
            self.tree.expr(Expr::AddressOf(slots))
        };
        let uninit = self.tree.ctor("Uninitialized");
        let shell = self.tree.path(&["std", "memory", "Shell"]);
        let list = [self.tree.arg(None, slots), self.tree.arg(None, uninit)];
        let ty = self.tree.call(shell, &list);
        binders.push(self.tree.binder("record", ty));
        let mut slots: Vec<usize> = self.slots.values().copied().collect();
        slots.sort_unstable();
        slots.dedup();
        for slot in slots {
            let name = format!("c#{slot}");
            let at = self.tree.name("at#");
            let place = self.tree.field(at, "slots");
            let place = self.tree.field(place, &name);
            let place = self.tree.expr(Expr::AddressOf(place));
            let uninit = self.tree.ctor("Uninitialized");
            let access = self.tree.path(&["std", "memory", "Access"]);
            let list = [self.tree.arg(None, place), self.tree.arg(None, uninit)];
            let ty = self.tree.call(access, &list);
            binders.push(self.tree.binder(&name, ty));
        }
        for k in 0..self.frame_cells.len() {
            let place = self.frame_place(k);
            let place = self.tree.expr(Expr::AddressOf(place));
            let content = match live.contains(&k) {
                true => {
                    let init = self.tree.ctor("Initialized");
                    let value = self.tree.name(&format!("fc#{k}"));
                    let arg = self.tree.arg(None, value);
                    self.tree.call(init, &[arg])
                }
                false => self.tree.ctor("Uninitialized"),
            };
            let access = self.tree.path(&["std", "memory", "Access"]);
            let list = [self.tree.arg(None, place), self.tree.arg(None, content)];
            let ty = self.tree.call(access, &list);
            binders.push(self.tree.binder(&format!("l#{k}"), ty));
        }
        // Each mail, empty: no request is out where a turn starts.
        for kind in self.mails.clone() {
            let name = mail_field(&kind);
            let at = self.tree.name("at#");
            let place = self.tree.field(at, "slots");
            let place = self.tree.field(place, &name);
            let place = self.tree.expr(Expr::AddressOf(place));
            let uninit = self.tree.ctor("Uninitialized");
            let access = self.tree.path(&["std", "memory", "Access"]);
            let list = [self.tree.arg(None, place), self.tree.arg(None, uninit)];
            let ty = self.tree.call(access, &list);
            binders.push(self.tree.binder(&name, ty));
        }
        let ty = self.tree.tuple_type(&binders);
        states.push(LoopState {
            name: self.tree.ident("cells#"),
            ty: Some(ty),
            start: None,
        });
        states
    }

    /// The binding of the source that makes the cell of the frame numbered
    /// `k`, written in the step (`lang.md` 2.10, 4.11). `x = e;` writes `e`
    /// to the cell and binds `x` to it. `(at, access) = alloca(...)`, the
    /// cell of an `alloca`, binds `at` to the address of the cell and
    /// `access` to its access, empty.
    fn frame_binding(&mut self, stmt: StmtId, k: usize, out: &mut Vec<StmtId>) -> Elab<'r, ()> {
        let bad = || ElabError::Core(CoreError::BadId);
        let Stmt::Let { pat, value, .. } = *self.tree.src.stmt(stmt) else {
            return Err(bad());
        };
        if let Some(sym) = self.frame_cells.get(k).and_then(|cell| cell.sym) {
            let value = self.copy_expr(value)?;
            let place = self.frame_place(k);
            out.push(self.tree.write(place, value));
            out.push(self.bind_in_frame(sym, k));
            return Ok(());
        }
        let Pat::Tuple(fields) = *self.tree.src.pat(pat) else {
            return Err(bad());
        };
        let fields: Vec<FieldPat> = self.tree.src.field_pats(fields).to_vec();
        for (position, field) in fields.iter().enumerate() {
            let label = field.name.map(|name| self.text(name.sym).to_string());
            let is_access = match label.as_deref() {
                Some("at") => false,
                Some("access") => true,
                Some(_) => return Err(bad()),
                None => position == 1,
            };
            let named = match *self.tree.src.pat(field.pat) {
                Pat::Name(name) => name.sym,
                Pat::Wildcard => continue,
                _ => return Err(bad()),
            };
            let place = self.frame_place(k);
            let address = self.tree.expr(Expr::AddressOf(place));
            if !is_access {
                let pat = self.tree.pat_name(named);
                out.push(self.tree.let_stmt(pat, None, address, None));
                continue;
            }
            // `(access = name) = std.driver.emptied(at = at#.slots.l#k.pointer);`
            let emptied = self.tree.path(&["std", "driver", "emptied"]);
            let arg = self.tree.arg(Some("at"), address);
            let call = self.tree.call(emptied, &[arg]);
            let access = self.tree.sym("access");
            let bound = self.tree.pat_name(named);
            let pat = self.tree.pat_tuple(&[(Some(access), bound)]);
            out.push(self.tree.let_stmt(pat, None, call, None));
        }
        Ok(())
    }

    /// Each parameter the state keeps equal to its argument, reached as
    /// its field of `arguments#`, which every part over the arguments binds.
    fn params_reach(&self) -> Rc<BTreeMap<u32, Reach>> {
        let args = self.tree.sym("args#");
        let mut reach = BTreeMap::new();
        if !self.by_args {
            return Rc::new(reach);
        }
        for (number, (level, sym)) in self.param_levels.iter().zip(&self.params).enumerate() {
            if !self.param_equated(number) {
                continue;
            }
            let number = u32::try_from(number).unwrap_or(u32::MAX);
            reach.insert(*level, Reach::Field(args, number, *sym));
        }
        Rc::new(reach)
    }

    /// `at#.slots.l#k`: the cell of the frame numbered `k`.
    fn frame_place(&mut self, k: usize) -> ExprId {
        let at = self.tree.name("at#");
        let slots = self.tree.field(at, "slots");
        self.tree.field(slots, &format!("l#{k}"))
    }

    /// `name = in_frame(at#.slots.l#k.pointer);`: the local bound to its cell in
    /// the frame, with nothing written (`lang.md` 2.10, 4.11).
    fn bind_in_frame(&mut self, name: Symbol, k: usize) -> StmtId {
        let place = self.frame_place(k);
        let address = self.tree.expr(Expr::AddressOf(place));
        let value = self.tree.expr(Expr::InFrame(address));
        let pat = self.tree.pat_name(name);
        self.tree.let_stmt(pat, None, value, None)
    }

    /// The name the binding of the cell of an `alloca` numbered `k` gives
    /// its address: the first entry of its pattern, or the one labelled
    /// `at`.
    fn alloca_address_name(&self, k: usize) -> Option<Symbol> {
        let src = self.tree.src;
        let (stmt, _) = self.frame_stmts.iter().find(|(_, number)| **number == k)?;
        let Stmt::Let { pat, .. } = *src.stmt(*stmt) else {
            return None;
        };
        let Pat::Tuple(fields) = *src.pat(pat) else {
            return None;
        };
        for (position, field) in src.field_pats(fields).iter().enumerate() {
            let at = match field.name {
                Some(name) => self.text(name.sym) == "at",
                None => position == 0,
            };
            if at && let Pat::Name(name) = *src.pat(field.pat) {
                return Some(name.sym);
            }
        }
        None
    }

    /// The reach of a fact `SlotAccess` keeps: what the state keeps by its
    /// fields, and a cell in the frame, or a name of its address, by
    /// `la#k`, which `SlotAccess` binds to the address.
    fn kids_reach(&mut self, stop: &Stop) -> Elab<'r, Rc<BTreeMap<u32, Reach>>> {
        let mut reach = (*self.field_reach(stop)?).clone();
        for (level, place) in &stop.seen.frames {
            if let Some(k) = self.frame_of(&stop.seen, *level) {
                reach.insert(place.cell, Reach::Cell(self.tree.sym(&format!("la#{k}"))));
            }
        }
        for (level, _, k) in &stop.frame_addresses {
            reach.insert(*level, Reach::Name(self.tree.sym(&format!("la#{k}"))));
        }
        Ok(Rc::new(reach))
    }

    /// The name the program reads a local whose cell is in the frame by.
    fn frame_name(&self, field: &Field, k: usize) -> Symbol {
        match (
            field.user,
            self.frame_cells.get(k).and_then(|cell| cell.sym),
        ) {
            (Some(user), _) => user,
            (None, Some(sym)) => sym,
            (None, None) => field.field,
        }
    }

    /// The field of a state that says what the field `f#i` keeps of a cell
    /// in the frame is filled: `ff#i`.
    fn filled_sym(&self, field: Symbol) -> Symbol {
        let text = format!("f{}", self.text(field));
        self.tree.sym(&text)
    }

    /// Whether a definition, under `depth` binders, computes nothing from
    /// what a state holds in the program, so that the step can bind it
    /// again where it resumes for no instruction but a constant offset: a
    /// literal, a constant, a function, a constructor with no field, a key,
    /// a local the state holds in the program or binds so again, a field of
    /// one of these, or the address of a field of one (`lang.md` 2.5, 5). A
    /// local with an address is no such local.
    fn computes_nothing(
        &self,
        seen: &Seen,
        held: &BTreeMap<u32, How>,
        keys: u32,
        term: TermId,
        depth: u32,
        rec: u32,
    ) -> Elab<'r, bool> {
        if rec >= MAX_DEPTH {
            return Ok(false);
        }
        let store = self.ctx.cx().store();
        let Some(node) = store.term(term) else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        Ok(match node {
            Term::Var(Ix(ix)) => {
                let Some(level) = depth.checked_sub(ix.saturating_add(1)) else {
                    return Err(ElabError::Core(CoreError::BadId));
                };
                match held.get(&level) {
                    _ if level < keys => true,
                    // A local with an address is read through its cell.
                    _ if seen.places.contains(&level) => false,
                    Some(How::Kept(Held::Many) | How::Linked) => true,
                    Some(_) => false,
                    None => match seen.locals.get(&level).and_then(|local| local.value) {
                        Some(value) => {
                            self.computes_nothing(seen, held, keys, value, level, rec + 1)?
                        }
                        None => false,
                    },
                }
            }
            Term::Integer(..) | Term::Str(_) | Term::Global(..) | Term::Ctor(..) => true,
            Term::Const(..) => true,
            Term::Proj(base, _, _) => {
                self.computes_nothing(seen, held, keys, base, depth, rec + 1)?
            }
            Term::Form(form) => match store.form(form) {
                Some(lus_term::term::Form::Field(base, _, _)) => {
                    self.computes_nothing(seen, held, keys, base, depth, rec + 1)?
                }
                _ => false,
            },
            _ => false,
        })
    }

    /// Whether a type is of class `ghost` by its head: a former declared `ghost`, or
    /// a function whose result is `ghost Type` or `proposition Type`, applied
    /// or not, as `NaturalLess` is. A field holds such a type erased with no
    /// mark (`lang.md` 1.1, 1.2).
    fn declared_zero(&self, ty: TermId) -> bool {
        use lus_term::term::SortClass;
        let cx = self.ctx.cx();
        let store = cx.store();
        let head = match store.term(ty) {
            Some(Term::App(head, _)) => head,
            _ => ty,
        };
        match store.term(head) {
            Some(Term::TypeCon(id, ..)) => cx
                .signature()
                .type_con(id)
                .is_some_and(|decl| decl.class == Some(lus_term::ids::Class::Zero)),
            Some(Term::Global(id, ..)) => {
                let Some(decl) = cx.signature().global(id) else {
                    return false;
                };
                let Some(Term::Pi(_, result, _)) = store.term(decl.ty) else {
                    return false;
                };
                matches!(
                    store.term(result),
                    Some(Term::Sort(_, SortClass::Zero | SortClass::Prop))
                )
            }
            _ => false,
        }
    }

    /// Whether a field of a stop is of a type of class `ghost`: by its head, or
    /// by the class of the local it keeps, as the plain function saw it.
    /// Whether a value of a type holds a type: the type is a sort, a
    /// function or a tuple with one in a binder or its result, or a type
    /// one of whose constructors has a field that holds one, its
    /// parameters aside, which raise no level (`lang.md` 1.4). A value of
    /// it stands above the lowest level. Read off the terms, and no for
    /// what does not show it, as a variable or a `match`.
    ///
    /// Cost: linear in the declarations it reaches, each read once.
    fn holds_a_type(&self, ty: TermId) -> bool {
        let mut formers = BTreeSet::new();
        let mut globals = BTreeSet::new();
        self.holds_a_type_in(ty, &mut formers, &mut globals, 0)
    }

    /// Whether the arguments of a child, a tuple of the values given, hold a
    /// type: whether the tuple's type does.
    fn args_hold_a_type(&self, term: TermId) -> bool {
        match self.ctx.cx().store().term(term) {
            Some(Term::Tuple(ty, _)) => self.holds_a_type(ty),
            _ => false,
        }
    }

    /// The child's arguments of a stop as the term the state names them by,
    /// under `reach`, each local read by another through its alias.
    fn child_args_term(&mut self, stop: &Stop, reach: &Rc<BTreeMap<u32, Reach>>) -> Option<ExprId> {
        let args = stop.args.as_ref()?;
        let mut by = (**reach).clone();
        by.extend((*self.params_reach()).clone());
        for (named, alias) in &args.through {
            if let Some(how) = by.get(alias).cloned() {
                by.insert(*named, how);
            }
        }
        Some(self.core_of(args.term, args.level, Rc::new(by)))
    }

    fn holds_a_type_in(
        &self,
        ty: TermId,
        formers: &mut BTreeSet<lus_term::ids::TypeConId>,
        globals: &mut BTreeSet<GlobalId>,
        rec: u32,
    ) -> bool {
        if rec >= MAX_DEPTH {
            return false;
        }
        let cx = self.ctx.cx();
        let store = cx.store();
        let binders = |telescope| -> Vec<TermId> {
            store
                .telescope(telescope)
                .map(|list| list.iter().map(|binder| binder.ty).collect())
                .unwrap_or_default()
        };
        let head = match store.term(ty) {
            Some(Term::Sort(..)) => return true,
            Some(Term::Pi(telescope, result, _)) => {
                let mut inner = binders(telescope);
                inner.push(result);
                return inner
                    .into_iter()
                    .any(|one| self.holds_a_type_in(one, formers, globals, rec + 1));
            }
            Some(Term::TupleTy(telescope, _)) => {
                return binders(telescope)
                    .into_iter()
                    .any(|one| self.holds_a_type_in(one, formers, globals, rec + 1));
            }
            Some(Term::App(head, _)) => head,
            // A field of a record a global defines, as `F.Arguments` of the
            // machine of a child: the value the record gives it.
            Some(Term::Proj(base, index, _)) => {
                let base = match store.term(base) {
                    Some(Term::App(head, _)) => head,
                    _ => base,
                };
                let Some(Term::Global(id, ..)) = store.term(base) else {
                    return false;
                };
                if !globals.insert(id) {
                    return false;
                }
                let Some(body) = cx.signature().global(id).and_then(|decl| decl.body()) else {
                    return false;
                };
                let body = match store.term(body) {
                    Some(Term::Lam(_, inner)) => inner,
                    _ => body,
                };
                let Some(Term::App(made, given)) = store.term(body) else {
                    return false;
                };
                let Some(Term::Ctor(ctor, ..)) = store.term(made) else {
                    return false;
                };
                let params = cx
                    .signature()
                    .ctor(ctor)
                    .and_then(|ctor| cx.signature().type_con(ctor.type_con))
                    .and_then(|decl| store.telescope(decl.own_params))
                    .map_or(0, <[_]>::len);
                let at = params.saturating_add(index as usize);
                let Some(field) = store.terms(given).get(at).copied() else {
                    return false;
                };
                return self.holds_a_type_in(field, formers, globals, rec + 1);
            }
            _ => ty,
        };
        match store.term(head) {
            Some(Term::TypeCon(id, ..)) => {
                if !formers.insert(id) {
                    return false;
                }
                let fields: Vec<TermId> = cx
                    .signature()
                    .type_con(id)
                    .map(|decl| decl.ctors.clone())
                    .unwrap_or_default()
                    .into_iter()
                    .filter_map(|ctor| cx.signature().ctor(ctor).map(|ctor| ctor.own_fields))
                    .flat_map(binders)
                    .collect();
                fields
                    .into_iter()
                    .any(|one| self.holds_a_type_in(one, formers, globals, rec + 1))
            }
            Some(Term::Global(id, ..)) => {
                if !globals.insert(id) {
                    return false;
                }
                let Some(body) = cx.signature().global(id).and_then(|decl| decl.body()) else {
                    return false;
                };
                let body = match store.term(body) {
                    Some(Term::Lam(_, inner)) => inner,
                    _ => body,
                };
                self.holds_a_type_in(body, formers, globals, rec + 1)
            }
            _ => false,
        }
    }

    fn zero_field(&self, stop: &Stop, field: &Field) -> bool {
        self.declared_zero(field.ty)
            || stop
                .seen
                .locals
                .get(&field.level)
                .is_some_and(|local| local.zero)
    }

    /// Whether a type is a fact the checker decides where a stop leaves it
    /// out (`lang.md` 3.1): `Equal` over `Natural` or `Integer`, `NaturalLessOrEqual`, or a proposition
    /// a function gives, `NaturalLess`, `Not`, or one of `fixed_integers.lus` on integers,
    /// which are those over numbers. Another proof, a fuel or the equation
    /// a branch leaves of a value that is no number, is no such fact.
    fn a_fact(&self, ty: TermId) -> bool {
        use lus_term::library::Known;
        let cx = self.ctx.cx();
        let store = cx.store();
        let Some(Term::App(head, args)) = store.term(ty) else {
            return false;
        };
        let builtins = cx.signature().builtins();
        // `Equal` written in a signature is the global the prelude defines it
        // by, a function to the type: the same equation.
        let is_eq = |head: TermId| match store.term(head) {
            Some(Term::TypeCon(id, ..)) => builtins.type_con(Known::PreludeEqual) == Some(id),
            Some(Term::Global(id, ..)) => cx
                .signature()
                .global(id)
                .and_then(|decl| {
                    lus_term::read_set::body(id);
                    decl.body()
                })
                .and_then(|body| match store.term(body) {
                    Some(Term::Lam(_, inner)) => store.term(inner),
                    other => other,
                })
                .is_some_and(|inner| {
                    matches!(inner, Term::App(head, _)
                    if matches!(store.term(head), Some(Term::TypeCon(found, ..))
                        if builtins.type_con(Known::PreludeEqual) == Some(found)))
                }),
            _ => false,
        };
        match store.term(head) {
            _ if is_eq(head) => {
                let over = store.terms(args).first().and_then(|over| store.term(*over));
                let number = |known: Known| builtins.type_con(known);
                // An equation of two addresses, as `index` gives of the
                // address of a cell (`lang.md` 2.5, 3.2).
                let address = |head: TermId| {
                    matches!(store.term(head), Some(Term::Global(found, ..))
                        if Some(found) == builtins.global(Known::MemoryPointer))
                };
                match over {
                    Some(Term::TypeCon(found, ..)) => {
                        Some(found) == number(Known::PreludeNatural)
                            || Some(found) == number(Known::PreludeInteger)
                    }
                    Some(Term::App(head, _)) => address(head),
                    _ => false,
                }
            }
            Some(Term::Global(id, ..))
                if builtins.global(Known::PreludeNaturalLessOrEqual) == Some(id) =>
            {
                true
            }
            Some(Term::Global(..)) => self.declared_zero(ty),
            _ => false,
        }
    }

    /// The request of the `await` numbered `at`, read as the other side of
    /// the equation `same#k` where a call built it: the call gave the request
    /// with the request it is (`lang.md` 1.3, 2.6). Any other request is read
    /// as the call that answers it takes it.
    fn through_equation(&self, seen: &Seen, at: usize, want: TermId, depth: u32) -> (TermId, u32) {
        let store = self.ctx.cx().store();
        let same = self.tree.sym(&format!("same#{at}"));
        let found = seen
            .locals
            .iter()
            .rev()
            .find(|(_, local)| local.sym == Some(same));
        // The checker wrote its type, `Equal(want, _)`: the hole is the request.
        let Some((level, local)) = found else {
            return (want, depth);
        };
        let Some(Term::App(_, args)) = store.term(local.ty) else {
            return (want, depth);
        };
        match store.terms(args) {
            [_, _, other] => (*other, *level),
            _ => (want, depth),
        }
    }

    /// The kind of the request of each `await` on one, read off the
    /// request the plain function hands up: the mail its stop writes the
    /// request into is the one of that kind (`lang.md` 4.11).
    fn find_kinds(&mut self, awaits: &[ExprId]) -> Elab<'r, ()> {
        for (at, node) in awaits.iter().enumerate() {
            if self.futures.contains(&at) {
                continue;
            }
            let Some(seen) = self.seen.get(&at).cloned() else {
                continue;
            };
            let Some((want, level)) = seen.want else {
                continue;
            };
            let (want, level) = self.through_equation(&seen, at, want, level);
            let Some(kind) = self.request_kind(&seen, want, level) else {
                // The operation is known only when the step runs: the stop
                // has the mail of every kind, and switches on it.
                if self.ops.is_empty() {
                    self.ops = self.op_ctors(*node)?;
                }
                for (kind, _) in &self.ops {
                    self.mails.insert(kind.clone());
                }
                self.unseen.insert(at);
                continue;
            };
            // The frame of a machine with keys may have no layout where the
            // step is checked, and a tag is read through a shell only where
            // it has one (`lang.md` 2.10): its mails stay in the slots.
            // So do the mails of a stop where a token is live: the cut that
            // lends the mail gives each token out by a name of its own, and
            // the mend at the reply builds the state of those names, which
            // the facts the state keeps of its fields do not name. So do
            // the mails of a stop in a loop of a function with an erased
            // parameter: the loop's part takes the equations of the
            // parameters to the arguments, which the erased fields of the
            // frame read at the reply do not meet.
            let span = self.tree.src.expr_span(*node);
            let in_loop = self.loops.keys().any(|looped| {
                let around = self.tree.src.expr_span(*looped);
                around.start <= span.start && span.end <= around.end
            });
            let params_kept = !in_loop
                || (0..self.params.len())
                    .all(|index| self.param_runs(index) || self.param_is_token(index));
            match self.keys.is_empty() && seen.unused.is_empty() && params_kept {
                true => {
                    // The stop builds the mail from the fields of the
                    // operation, which it takes apart by its kind.
                    if self.ops.is_empty() {
                        self.ops = self.op_ctors(*node)?;
                    }
                    self.in_state.insert(at);
                }
                false => {
                    self.mails.insert(kind.clone());
                }
            }
            self.kinds.insert(at, kind);
        }
        Ok(())
    }

    /// The constructors of `std.driver.Operation`, each the name of a kind, with the
    /// names of its fields: those given by name or position first, then the
    /// others, as a pattern and a call write them (`lang.md` 2.3, 2.6).
    fn op_ctors(&self, node: ExprId) -> Elab<'r, Vec<(String, Vec<Symbol>)>> {
        let cx = self.ctx.cx();
        let signature = cx.signature();
        let missing = || {
            never(
                self.ctx,
                node,
                "an `await` with no `Operation` of `std.driver`",
            )
        };
        let op = signature
            .builtins()
            .type_con(lus_term::library::Known::DriverOperation)
            .and_then(|op| signature.type_con(op))
            .ok_or_else(missing)?;
        let mut out = Vec::with_capacity(op.ctors.len());
        for ctor in &op.ctors {
            let decl = signature.ctor(*ctor).ok_or_else(missing)?;
            let mut binders = cx
                .store()
                .telescope(decl.own_fields)
                .unwrap_or_default()
                .to_vec();
            binders.sort_by_key(|binder| {
                !matches!(
                    binder.role,
                    lus_term::term::Role::Named | lus_term::term::Role::Positional
                )
            });
            let fields = binders
                .iter()
                .map(|binder| self.tree.sym(&self.ctx.text_of(binder.name)))
                .collect();
            out.push((self.ctx.text_of(decl.name), fields));
        }
        Ok(out)
    }

    /// The name of the constructor of the operation of a request, a term
    /// under `depth` binders: `.Request(operation = .Read(...), bound)` is a read.
    /// A local the term names is read through its value, where its binding
    /// is transparent.
    fn request_kind(&self, seen: &Seen, want: TermId, depth: u32) -> Option<String> {
        let cx = self.ctx.cx();
        let store = cx.store();
        let signature = cx.signature();
        let mut term = want;
        let mut depth = depth;
        let mut operation = false;
        // A chain of bindings is as long as the body; the bound only stops a
        // cycle the store cannot have.
        for _ in 0..=seen.locals.len() {
            match store.term(term)? {
                Term::Var(Ix(ix)) => {
                    let level = depth.checked_sub(ix.checked_add(1)?)?;
                    term = seen.locals.get(&level)?.value?;
                    depth = level;
                }
                Term::Const(_, value) => term = value,
                Term::Ctor(ctor, ..) if operation => {
                    return Some(self.ctx.text_of(signature.ctor(ctor)?.name));
                }
                Term::App(head, args) => {
                    let Some(Term::Ctor(ctor, ..)) = store.term(head) else {
                        return None;
                    };
                    let name = self.ctx.text_of(signature.ctor(ctor)?.name);
                    if operation {
                        return Some(name);
                    }
                    if name != "Request" {
                        return None;
                    }
                    term = *store.terms(args).first()?;
                    operation = true;
                }
                _ => return None,
            }
        }
        None
    }

    /// The locals whose value is the local at `level`, as `first = reply#0`
    /// makes one: the names the program gave that value, the innermost
    /// first. `second = first` reads `reply#0` as well, and the code after
    /// it writes `second`, so a stop keeps the value by the innermost name,
    /// and every stop by the same one.
    fn aliases_of(&self, seen: &Seen, level: u32) -> Vec<u32> {
        let store = self.ctx.cx().store();
        seen.locals
            .iter()
            .rev()
            .filter_map(|(alias, local)| {
                let value = local.value?;
                let Some(Term::Var(Ix(ix))) = store.term(value) else {
                    return None;
                };
                (alias.checked_sub(ix.checked_add(1)?)? == level).then_some(*alias)
            })
            .collect()
    }

    /// The local the program bound to the local at `level`, where the
    /// lowering bound that one for itself: `first` for `reply#0` after
    /// `first = reply#0`, the innermost of them (see [`Lowering::aliases_of`]).
    /// A name with a `#` is bound only by the part that made it; the
    /// program's name is bound by every part the value lives in.
    fn named_alias(&self, seen: &Seen, level: u32) -> Option<u32> {
        let made = seen.locals.get(&level)?.sym?;
        if !self.tree.interner.get(made).contains('#') {
            return None;
        }
        self.aliases_of(seen, level).into_iter().find(|alias| {
            seen.locals
                .get(alias)
                .and_then(|local| local.sym)
                .is_some_and(|user| {
                    visible(seen, *alias, user) && !self.tree.interner.get(user).contains('#')
                })
        })
    }

    /// The levels a term names, under `depth` binders, read through the
    /// value of each transparent binding: such a binding is no field, its
    /// value is written where it is read.
    /// How the local a transparent binding names is held, where its value is
    /// that local or a field of it, held in the program; `None` otherwise.
    fn alias_held(&self, seen: &Seen, level: u32, local: &SeenLocal) -> Option<Held> {
        // A field of a local, `first = reply#0.a`, is held as the local is.
        let store = self.ctx.cx().store();
        let mut value = local.value?;
        while let Some(Term::Proj(base, _, _)) = store.term(value) {
            value = base;
        }
        let Some(Term::Var(Ix(ix))) = store.term(value) else {
            return None;
        };
        let named = level.checked_sub(ix.checked_add(1)?)?;
        let held = seen.locals.get(&named)?.held;
        (held != Held::Erased).then_some(held)
    }

    /// The locals a value holds, through the transparent bindings it reads:
    /// as [`Lowering::through_values`], but not the proof that a list given
    /// for an array is as long as it, which nothing computes on and which
    /// may name the whole scope.
    fn named_in_value(&self, seen: &Seen, term: TermId, depth: u32) -> Elab<'r, BTreeSet<u32>> {
        let mut out = BTreeSet::new();
        let mut todo = vec![(term, depth)];
        let mut read = BTreeSet::new();
        while let Some((term, depth)) = todo.pop() {
            for level in levels_held(self.ctx.cx(), term, depth)? {
                match seen.locals.get(&level).and_then(|local| local.value) {
                    Some(value) => {
                        if read.insert(level) {
                            todo.push((value, level));
                        }
                    }
                    None => {
                        out.insert(level);
                    }
                }
            }
        }
        Ok(out)
    }

    fn through_values(&self, seen: &Seen, term: TermId, depth: u32) -> Elab<'r, BTreeSet<u32>> {
        let mut out = BTreeSet::new();
        let mut todo = vec![(term, depth)];
        let mut read = BTreeSet::new();
        while let Some((term, depth)) = todo.pop() {
            for level in free_levels(self.ctx.cx(), term, depth)? {
                match seen.locals.get(&level).and_then(|local| local.value) {
                    Some(value) => {
                        if read.insert(level) {
                            todo.push((value, level));
                        }
                    }
                    None => {
                        out.insert(level);
                    }
                }
            }
        }
        Ok(out)
    }
}

/// Each local a stop keeps by the program's name for it is read by the
/// field of that name. Where that name is no field, the local is read as
/// before, never by the name's value, which is the local itself.
fn aliases_reach(stop: &Stop, reach: &mut BTreeMap<u32, Reach>) {
    for (level, alias) in &stop.aliased {
        if stop.fields.iter().any(|field| field.level == *alias)
            && let Some(how) = reach.get(alias).cloned()
        {
            reach.insert(*level, how);
        }
    }
}

/// Whether the innermost local of that name where the `await` stands is the
/// one at `level`: the name reaches it there.
fn visible(seen: &Seen, level: u32, sym: Symbol) -> bool {
    seen.locals
        .iter()
        .rev()
        .find(|(_, local)| local.sym == Some(sym))
        .is_some_and(|(found, _)| *found == level)
}

/// The names the code after an `await` reads before it binds them: its
/// binding, the rest of its block, and the frames outside.
fn cont_names(src: &Ast, cont: &Cont) -> BTreeSet<Symbol> {
    let mut walk = Free {
        src,
        bound: Vec::new(),
        out: BTreeSet::new(),
    };
    if let Some(branches) = cont.around.matched {
        walk.branches(branches);
    }
    if let Binding::Let(pat, ty, exits) = cont.binding {
        if let Some(ty) = ty {
            walk.expr(ty);
        }
        if let Some(exits) = exits {
            walk.branches(exits);
        }
        walk.bind_pat(pat);
    }
    walk.stmts(&cont.stmts, cont.tail);
    for frame in cont.rest.iter() {
        // A loop around starts again from its states, and its body reads
        // what it reads from outside at every turn.
        if let Some((looped, _)) = frame.looped
            && let Expr::Loop(id) = *src.expr(looped)
            && let Some(data) = src.loop_data(id)
        {
            for state in src.loop_states(data.states) {
                walk.out.insert(state.name.sym);
            }
            walk.expr(data.body);
        }
        if let Some((pat, ty)) = frame.bind {
            if let Some(ty) = ty {
                walk.expr(ty);
            }
            walk.bind_pat(pat);
        }
        walk.stmts(&frame.stmts, frame.tail);
    }
    walk.out
}

/// The names a piece of code reads that it does not bind itself.
struct Free<'a> {
    src: &'a Ast,
    bound: Vec<Symbol>,
    out: BTreeSet<Symbol>,
}

impl Free<'_> {
    fn stmts(&mut self, stmts: &[StmtId], tail: Option<ExprId>) {
        for stmt in stmts {
            match *self.src.stmt(*stmt) {
                Stmt::Let {
                    pat,
                    ty,
                    value,
                    exits,
                } => {
                    if let Some(ty) = ty {
                        self.expr(ty);
                    }
                    self.expr(value);
                    if let Some(exits) = exits {
                        self.branches(exits);
                    }
                    self.bind_pat(pat);
                }
                Stmt::Write { target, value } => {
                    self.expr(target);
                    self.expr(value);
                }
                Stmt::Expr(value) => self.expr(value),
                Stmt::Def {
                    name, ty, value, ..
                } => {
                    if let Some(ty) = ty {
                        self.expr(ty);
                    }
                    if let Some(value) = value {
                        self.expr(value);
                    }
                    self.bound.push(name.sym);
                }
                Stmt::Extern { .. } | Stmt::Error => {}
            }
        }
        if let Some(tail) = tail {
            self.expr(tail);
        }
    }

    fn branches(&mut self, range: Range<Branch>) {
        for branch in self.src.branches(range).to_vec() {
            let mark = self.bound.len();
            self.bind_pat(branch.pat);
            self.expr(branch.body);
            self.bound.truncate(mark);
        }
    }

    fn bind_pat(&mut self, pat: PatId) {
        match *self.src.pat(pat) {
            Pat::Name(name) => self.bound.push(name.sym),
            Pat::Ctor { fields, .. } | Pat::Tuple(fields) => {
                for field in self.src.field_pats(fields).to_vec() {
                    self.bind_pat(field.pat);
                }
            }
            Pat::As { pat, name } => {
                self.bind_pat(pat);
                self.bound.push(name.sym);
            }
            // Both sides bind the same names.
            Pat::Or { left, .. } => self.bind_pat(left),
            Pat::Error | Pat::Wildcard => {}
        }
    }

    fn expr(&mut self, id: ExprId) {
        let mark = self.bound.len();
        match *self.src.expr(id) {
            Expr::Name(name) => {
                if !self.bound.contains(&name.sym) {
                    self.out.insert(name.sym);
                }
            }
            Expr::Block { stmts, tail } => {
                let list = self.src.stmt_list(stmts).to_vec();
                self.stmts(&list, tail);
            }
            Expr::Match {
                scrutinee,
                branches,
            } => {
                self.expr(scrutinee);
                self.branches(branches);
            }
            Expr::Lambda { params, body } => {
                for field in self.src.field_pats(params).to_vec() {
                    self.bind_pat(field.pat);
                }
                self.expr(body);
            }
            Expr::Function(data) => {
                if let Some(data) = self.src.function(data).copied() {
                    if let Some(label) = data.label {
                        self.bound.push(label.sym);
                    }
                    for binder in self.src.binders(data.params).to_vec() {
                        self.expr(binder.ty);
                        self.bound.push(binder.name.sym);
                    }
                    if let Some(result) = data.result {
                        self.expr(result);
                    }
                    if let Some(body) = data.body {
                        self.expr(body);
                    }
                }
            }
            Expr::Loop(data) => {
                if let Some(data) = self.src.loop_data(data).copied() {
                    for state in self.src.loop_states(data.states).to_vec() {
                        if let Some(ty) = state.ty {
                            self.expr(ty);
                        }
                        if let Some(start) = state.start {
                            self.expr(start);
                        }
                    }
                    for state in self.src.loop_states(data.states).to_vec() {
                        self.bound.push(state.name.sym);
                    }
                    if let Some(label) = data.label {
                        self.bound.push(label.sym);
                    }
                    self.expr(data.body);
                }
            }
            _ => {
                for child in self.src.children(lus_syntax::ast::NodeId::Expr(id)) {
                    match child {
                        lus_syntax::ast::NodeId::Expr(child) => self.expr(child),
                        other => {
                            for inner in self.src.children(other) {
                                if let lus_syntax::ast::NodeId::Expr(inner) = inner {
                                    self.expr(inner);
                                }
                            }
                        }
                    }
                }
            }
        }
        self.bound.truncate(mark);
    }
}

/// The names of the definitions of the parts of one async function.
#[derive(Clone, Copy)]
struct PartNames {
    args: Symbol,
    start: Symbol,
    frame: Symbol,
    held: Symbol,
    state: Symbol,
    output: Symbol,
    children: Symbol,
    kids: Symbol,
    asks: Symbol,
    step: Symbol,
}

impl PartNames {
    fn new(tree: &Gen, name: &str) -> Self {
        let of = |part: MachinePart| tree.sym(&format!("{name}{}", part.suffix()));
        PartNames {
            args: of(MachinePart::Args),
            start: of(MachinePart::Start),
            frame: of(MachinePart::Frame),
            held: of(MachinePart::Held),
            state: of(MachinePart::State),
            output: of(MachinePart::Output),
            children: of(MachinePart::Children),
            kids: of(MachinePart::Kids),
            asks: of(MachinePart::Asks),
            step: of(MachinePart::Step),
        }
    }
}

impl<'r> Lowering<'_, '_, '_, '_, 'r> {
    /// How the locals of the plain function are reached where the fields of
    /// the state after an `await` are bound by their names: each field by its
    /// name, and a transparent binding by its value.
    fn field_reach(&mut self, stop: &Stop) -> Elab<'r, Rc<BTreeMap<u32, Reach>>> {
        let mut reach = BTreeMap::new();
        for (level, local) in &stop.seen.locals {
            if let Some(value) = local.value {
                reach.insert(*level, Reach::Value(value));
            }
        }
        for field in &stop.fields {
            reach.insert(field.level, Reach::Name(field.field));
        }
        aliases_reach(stop, &mut reach);
        // A parameter the state keeps equal to its argument is read as the
        // argument: every part over the arguments names it so, and the step
        // makes the two one where it matches the equation (`lang.md` 4.11).
        reach.extend((*self.params_reach()).clone());
        Ok(Rc::new(reach))
    }

    /// The binder a field of a stop is read by: its field, `f#i`, in the
    /// state and, where a part after an `await` or of a loop takes it
    /// (`parts`), the name the program reads a token or a fact by, which
    /// the search finds there as the step found it; a value is bound again
    /// to its name in the part, and keeps its field, which no name the turn
    /// binds hides.
    fn binder_name(&self, field: &Field, parts: bool) -> Symbol {
        match (parts, field.how, field.user) {
            (true, How::Kept(Held::Token) | How::Fact, Some(user)) => user,
            _ => field.field,
        }
    }

    /// [`Lowering::field_reach`], with each field read by the binder a part
    /// takes it as.
    fn part_reach(&mut self, stop: &Stop) -> Elab<'r, Rc<BTreeMap<u32, Reach>>> {
        let mut reach = (*self.field_reach(stop)?).clone();
        for field in &stop.fields {
            reach.insert(field.level, Reach::Name(self.binder_name(field, true)));
        }
        aliases_reach(stop, &mut reach);
        reach.extend((*self.params_reach()).clone());
        Ok(Rc::new(reach))
    }

    /// A `Core` of a term under `depth` binders of the plain function.
    fn core_of(&mut self, term: TermId, depth: u32, reach: Rc<BTreeMap<u32, Reach>>) -> ExprId {
        // A key is a binder of every part, by its name (`lang.md` 2.5).
        let reach = match self.keys.is_empty() {
            true => reach,
            false => {
                let mut with_keys = (*reach).clone();
                for (level, key) in self.keys.iter().enumerate() {
                    let level = u32::try_from(level).unwrap_or(u32::MAX);
                    with_keys.insert(level, Reach::Name(key.name.sym));
                }
                Rc::new(with_keys)
            }
        };
        self.tree.core(Core { term, depth, reach })
    }

    /// The keys as binders of a part: as written in a part that runs, and
    /// without `constant` in an erased one, a `type` or a function of class
    /// `ghost`, which reads them in types only and is given them as any erased
    /// binder is (`lang.md` 2.15).
    fn key_binders(&mut self, erased: bool) -> Elab<'r, Vec<Binder>> {
        let keys = self.keys.clone();
        let mut binders = Vec::with_capacity(keys.len());
        for key in keys {
            let written = match erased {
                true => crate::function::under_const(self.tree.src, key.ty).unwrap_or(key.ty),
                false => key.ty,
            };
            binders.push(Binder {
                name: key.name,
                ty: self.copy_expr(written)?,
                default: None,
            });
        }
        Ok(binders)
    }

    /// The binders a call of a part leaves out or writes by name, `= _`: a
    /// part is a `ghost` declaration, and of an erased callee only a binder
    /// with a default is left out (`lang.md` 2.3).
    fn found_by_checker(&mut self, binders: &mut [Binder]) {
        for binder in binders {
            binder.default = Some(self.tree.expr(Expr::Hole));
        }
    }

    /// A part at the keys and `arguments`: the keys first by position, or, where a
    /// later binder of the part names them, by name before the first entry
    /// by name, as entries a call may leave out (`lang.md` 2.3). With no key
    /// and no entry, the bare name.
    fn keyed(&mut self, part: Symbol, mut args: Vec<Arg>, found: bool) -> ExprId {
        let mut keys = self.key_entries();
        if !found {
            for key in &mut keys {
                key.name = None;
            }
        }
        let at = match found {
            true => args
                .iter()
                .position(|arg| arg.name.is_some())
                .unwrap_or(args.len()),
            false => 0,
        };
        args.splice(at..at, keys);
        let head = self.tree.name_of(part);
        match args.is_empty() {
            true => head,
            false => self.tree.call(head, &args),
        }
    }

    /// Whether a part over the arguments finds the keys through them: where
    /// the function has no other parameter, `name#Arguments` is a `type` over the
    /// keys.
    fn keys_in_args(&self) -> bool {
        self.params.is_empty()
    }

    /// `name#Frame`: a constructor for the start, with the parameters, and
    /// one for each `await`, with what its state keeps in the program and
    /// erased.
    fn frame_def(&mut self, params: &[Binder], stops: &[(usize, Stop)]) -> Elab<'r, ExprId> {
        // The type of a parameter names the parameters before it as the
        // arguments they equal, as every type of the frame does:
        // `Pointer(Array(u64, arguments#.n))`.
        let mut copied = self.start_binders()?;
        let start = self.tree.sym("Start");
        if self.start_needs_no_byte() {
            copied.insert(0, self.no_byte_binder());
        }
        let mut ctors = vec![(start, copied)];
        // A mail may hold a token, so the frame says no class of its own.
        let mut runs_once = !self.in_state.is_empty();
        if let Some((_, stop)) = stops.first() {
            for binder in params {
                let found = stop
                    .seen
                    .locals
                    .values()
                    .find(|local| local.sym == Some(binder.name.sym));
                if found.is_some_and(|local| matches!(local.held, Held::Once | Held::Token)) {
                    runs_once = true;
                }
            }
        }
        let mut next = 0;
        for at in 0..self.numbers.len() {
            let name = self.tree.sym(&format!("Await{}", at + 1));
            let Some((_, stop)) = stops.iter().find(|(number, _)| *number == at) else {
                // An `await` no path reaches keeps nothing.
                let fields = match self.in_state.is_empty() {
                    true => Vec::new(),
                    false => vec![self.no_byte_binder()],
                };
                ctors.push((name, fields));
                continue;
            };
            if stop
                .fields
                .iter()
                .any(|field| matches!(field.how, How::Kept(Held::Once | Held::Token)))
            {
                runs_once = true;
            }
            let mut fields = self.field_binders(Some(at), stop, false)?;
            if self.needs_no_byte(stop) {
                fields.insert(0, self.no_byte_binder());
            }
            if self.in_state.contains(&at) {
                fields.insert(0, self.stop_mail_binder(at)?);
            }
            next += 1;
            ctors.push((name, fields));
        }
        let _ = next;
        // A frame that holds nothing used once is copied as its bytes are; a
        // type with no field in the program would be of class `ghost` unmarked.
        // The state that holds the frame is used once where it is.
        self.frame_runs_once = runs_once;
        // A field whose type names a key has its class at each instance,
        // so the frame of a function with keys says none (`lang.md` 1.3).
        let mark = (!runs_once && self.keys.is_empty()).then_some(Mark::Many);
        let mut binders = self.key_binders(true)?;
        if self.by_args && self.keys_in_args() {
            self.found_by_checker(&mut binders);
        }
        if let Some(names) = self.names.filter(|_| self.by_args) {
            binders.push(self.args_binder(&names, true));
        }
        Ok(self.tree.type_def(mark, &binders, &ctors))
    }

    /// The fields of `.Start`, the parameters. The type of a parameter
    /// names the parameters before it as the arguments they equal, as every
    /// type of the frame does: `Pointer(Array(u64, arguments#.n))`.
    fn start_binders(&mut self) -> Elab<'r, Vec<Binder>> {
        let params = self.param_binders.clone();
        let all: Vec<Option<Symbol>> = self.params.iter().map(|param| Some(*param)).collect();
        let equated = match self.by_args {
            true => self.equated_in(&all),
            false => Vec::new(),
        };
        let mut copied = Vec::with_capacity(params.len());
        for (at, binder) in params.iter().enumerate() {
            if self.param_defined(at) {
                continue;
            }
            self.tree.through_args = (0..at)
                .filter(|index| equated.contains(index) || self.param_defined(*index))
                .filter_map(|index| self.params.get(index).copied())
                .collect();
            let ty = self.copy_expr(binder.ty);
            self.tree.through_args.clear();
            let ty = ty?;
            copied.push(Binder {
                name: binder.name,
                ty,
                default: None,
            });
        }
        Ok(copied)
    }

    /// `fm#: std.driver.MailOf(.K)`: the mail of the stop of the `await`
    /// numbered `at`, in its constructor (`lang.md` 2.5, 4.11).
    fn stop_mail_binder(&mut self, at: usize) -> Elab<'r, Binder> {
        let kind = self.kind_at(at)?;
        let mail_of = self.tree.path(&["std", "driver", "MailOf"]);
        let ctor = self.tree.ctor(&kind);
        let arg = self.tree.arg(None, ctor);
        let ty = self.tree.call(mail_of, &[arg]);
        Ok(self.tree.binder(STOP_MAIL, ty))
    }

    /// `z#: u8`: a field in the program the cut asks for.
    fn no_byte_binder(&mut self) -> Binder {
        let ty = self.tree.name("u8");
        self.tree.binder(NO_BYTE, ty)
    }

    /// Whether the frame is held cut and the constructor of `stop` has no
    /// other field in the program, so that it takes [`NO_BYTE`]: a cut by
    /// field leaves the shell the step reads the tag through (`lang.md`
    /// 2.10). The mail of a stop is no such field: the driver holds it.
    fn needs_no_byte(&self, stop: &Stop) -> bool {
        !self.in_state.is_empty()
            && (!stop.unseen || stop.child.is_some())
            && !stop
                .fields
                .iter()
                .any(|field| matches!(field.how, How::Kept(Held::Once | Held::Many)))
    }

    /// The same of `.Start`, whose fields are the parameters.
    fn start_needs_no_byte(&self) -> bool {
        !self.in_state.is_empty() && !(0..self.params.len()).any(|index| self.param_runs(index))
    }

    /// `name#Arguments`: the parameters as a tuple type; with none, a type of one
    /// constructor `.Arguments`, of class `free`, so that the step erases it as it
    /// erases any arguments (`lang.md` 1.2).
    fn args_def(&mut self, params: &[Binder]) -> Elab<'r, ExprId> {
        if params.is_empty() {
            let name = self.tree.sym("Arguments");
            let keys = self.key_binders(true)?;
            return Ok(self
                .tree
                .type_def(Some(Mark::Many), &keys, &[(name, Vec::new())]));
        }
        let mut fields = Vec::with_capacity(params.len());
        for binder in params {
            fields.push(Binder {
                name: binder.name,
                ty: self.copy_expr(binder.ty)?,
                default: None,
            });
        }
        let tuple = self.tree.tuple_type(&fields);
        if self.keys.is_empty() {
            return Ok(tuple);
        }
        // At the keys, a function of them (`lang.md` 2.5).
        let keys = self.key_binders(true)?;
        let sort = self.tree.expr(Expr::Type);
        let body = self.tree.block(&[], Some(tuple));
        Ok(self.tree.function(&keys, Some(sort), Some(body)))
    }

    /// Of each parameter, the field of the frame that keeps it at this
    /// stop, if the state keeps it.
    fn param_fields(&self, stop: &Stop) -> Vec<Option<Symbol>> {
        self.param_levels
            .iter()
            .map(|level| {
                stop.fields
                    .iter()
                    .find(|field| field.level == *level && field.user.is_some())
                    .map(|field| field.field)
            })
            .collect()
    }

    /// Whether the equation of the arguments holds the parameter numbered
    /// `index`: every one but a token and an array held in the program. A
    /// token in scope is placed and given back under a new name as the body
    /// reads it (`lang.md` 2.10), so no equation keeps its value, and no
    /// type reads it. An array held in the program is a value in hand in the
    /// frame; matched with the equation it would be read as the argument's
    /// path, which is erased in the step and no value in hand, so nothing
    /// would say its cells are full (`lang.md` 3.1). No type names the value
    /// of an array but through a binder held at `ghost`.
    fn param_equated(&self, index: usize) -> bool {
        let Some(level) = self.param_levels.get(index) else {
            return true;
        };
        let array = self.param_is_array(index);
        self.seen
            .values()
            .find_map(|seen| seen.locals.get(level))
            .map_or(!array, |local| {
                let token = local.held == Held::Token || local.token;
                !token && !array
            })
    }

    /// Whether the parameter numbered `index` is an array held in the
    /// program, as the plain function saw it.
    /// With no `await`, nothing saw it, and its declared type says it.
    fn param_is_array(&self, index: usize) -> bool {
        let Some(level) = self.param_levels.get(index) else {
            return false;
        };
        match self.seen.values().find_map(|seen| seen.locals.get(level)) {
            Some(local) => {
                matches!(local.held, Held::Once | Held::Many)
                    && self.names_an_array(local.ty, *level)
            }
            None => self
                .param_types
                .get(index)
                .copied()
                .flatten()
                .is_some_and(|ty| self.names_an_array(ty, *level)),
        }
    }

    /// Whether a type, under `depth` binders of the plain function, may
    /// hold an array: an array, or a type that names a key, whose layout is
    /// known only at each instance (`lang.md` 3.1). An address is one word
    /// at every instance, whatever the key it points to names.
    fn names_an_array(&self, ty: TermId, depth: u32) -> bool {
        use lus_term::library::Known;
        let cx = self.ctx.cx();
        let store = cx.store();
        match store.term(ty) {
            Some(Term::Array(..)) => return true,
            Some(Term::App(head, _))
                if matches!(store.term(head), Some(Term::Global(found, ..))
                    if Some(found) == cx.signature().builtins().global(Known::MemoryPointer)) =>
            {
                return false;
            }
            _ => {}
        }
        let keys = u32::try_from(self.keys.len()).unwrap_or(u32::MAX);
        keys > 0
            && free_levels(self.ctx.cx(), ty, depth)
                .is_ok_and(|levels| levels.iter().any(|level| *level < keys))
    }

    /// `f#i: Equal(value, arguments#.p)` for each parameter the state keeps, each
    /// the field `values` names, equal to its argument; a token is left
    /// out (see [`Lowering::param_equated`]). A type of the frame names a
    /// parameter as its argument (`lang.md` 4.11), so both sides of each
    /// equation have one type, whatever the parameters before it, and
    /// matched in the order of the parameters each makes the field its
    /// argument.
    ///
    /// Cost: linear in the parameters.
    /// Invariants: `values` has one entry per parameter.
    /// Mirrors: [`Lowering::args_value`], which builds the tuple of them all.
    /// Called by: [`Lowering::held_def`].
    fn args_eqs(&mut self, values: &[Option<Symbol>]) -> Vec<Binder> {
        let mut eqs = Vec::new();
        for index in self.equated_in(values) {
            let (Some(Some(value)), Some(param)) =
                (values.get(index), self.params.get(index).copied())
            else {
                continue;
            };
            let left = self.tree.name_of(*value);
            let right = self.arg_of(param);
            let head = self.tree.name("Equal");
            let list = [self.tree.arg(None, left), self.tree.arg(None, right)];
            let ty = self.tree.call(head, &list);
            eqs.push(self.tree.binder(&format!("f#{}", EQS + index), ty));
        }
        eqs
    }

    /// The numbers of the parameters kept equal to their arguments among
    /// those `values` names a field for.
    /// The fields of what a state holds that keep the parameters equal to
    /// the arguments, with the parameters `values` names a field for: one
    /// equation for each where the frame is typed by the arguments, and
    /// one of the two tuples elsewhere, typed by the parameters' own
    /// telescope, which casts no parameter along the ones its type names.
    fn held_eqs(&mut self, binders: &[Binder], values: &[Option<Symbol>]) -> Elab<'r, Vec<Binder>> {
        if self.by_args {
            return Ok(self.args_eqs(values));
        }
        if self.equated_in(values).is_empty() {
            return Ok(Vec::new());
        }
        let ty = self.args_eq(binders, values)?;
        Ok(vec![self.tree.binder(&format!("f#{EQS}"), ty)])
    }

    /// The names of the fields of [`Lowering::held_eqs`].
    fn held_names(&self, values: &[Option<Symbol>]) -> Vec<String> {
        let equated = self.equated_in(values);
        match (self.by_args, equated.is_empty()) {
            (_, true) => Vec::new(),
            (true, false) => equated
                .iter()
                .map(|index| format!("f#{}", EQS + index))
                .collect(),
            (false, false) => vec![format!("f#{EQS}")],
        }
    }

    fn equated_in(&self, values: &[Option<Symbol>]) -> Vec<usize> {
        (0..self.params.len())
            .filter(|index| self.param_equated(*index) && !self.param_defined(*index))
            .filter(|index| values.get(*index).is_some_and(Option::is_some))
            .collect()
    }

    /// Whether no state holds a field of the parameter numbered `index`:
    /// one that holds a type, which would put the state above the lowest
    /// level, where a driver keeps it, and, where the function has one,
    /// every erased one beside it. Every part reads it through the
    /// arguments, `arguments#.p`, which index the state (`lang.md` 1.4,
    /// 2.5, 4.11).
    fn param_defined(&self, index: usize) -> bool {
        let holds = self.params_defined.get(index).copied().unwrap_or(false);
        let erased =
            self.params_erased.get(index).copied().unwrap_or(false) && !self.param_is_token(index);
        self.by_args && (holds || (erased && self.params_defined.contains(&true)))
    }

    /// `Equal((p = value, ...), (p = arguments#.p, ...), T = (p: P, ...))`: the
    /// parameters the state keeps, each the field `values` names, equal to
    /// the arguments; a token is left out (see [`Lowering::param_equated`]).
    /// A parameter the state does not keep is not read, and its type may
    /// name one it keeps, so it is left out too. One equation of the two tuples, typed
    /// by the parameters' own telescope, casts no parameter along the
    /// parameters its type names: matched, it gives each field in the order
    /// of the type (`lang.md` 2.6, 2.13).
    ///
    /// Cost: linear in the parameters, with a copy of each type.
    /// Invariants: `values` has one entry per parameter; the type of a
    /// parameter in the equation names only parameters in it, as the state
    /// keeps what the types of what it keeps name.
    /// Mirrors: [`Lowering::args_value`], which builds the tuple of them all.
    /// Called by: [`Lowering::held_def`].
    fn args_eq(&mut self, binders: &[Binder], values: &[Option<Symbol>]) -> Elab<'r, ExprId> {
        let params = self.params.clone();
        let equated: Vec<usize> = (0..params.len())
            .filter(|index| self.param_equated(*index))
            .filter(|index| values.get(*index).is_some_and(Option::is_some))
            .collect();
        // A tuple of erased fields only takes two or more by position.
        let positional = equated.len() >= 2 && equated.iter().all(|index| !self.param_runs(*index));
        let mut fields = Vec::with_capacity(equated.len());
        let mut left = Vec::with_capacity(equated.len());
        let mut right = Vec::with_capacity(equated.len());
        for index in equated {
            let (Some(param), Some(binder), Some(value)) =
                (params.get(index), binders.get(index), values.get(index))
            else {
                continue;
            };
            fields.push(Binder {
                name: binder.name,
                ty: self.copy_expr(binder.ty)?,
                default: None,
            });
            let Some(field) = value else {
                continue;
            };
            let left_value = self.tree.name_of(*field);
            let pun = *field == *param;
            let mut entry = self.args_entry(index, *param, left_value, pun);
            if positional {
                entry.name = None;
            }
            left.push((index, entry));
            let right_value = self.arg_of(*param);
            let mut entry = self.args_entry(index, *param, right_value, false);
            if positional {
                entry.name = None;
            }
            right.push((index, entry));
        }
        let left = self.runs_first(left);
        let right = self.runs_first(right);
        let left = self.tree.tuple(&left);
        let right = self.tree.tuple(&right);
        let ty = self.tree.tuple_type(&fields);
        let eq = self.tree.name("Equal");
        let list = [
            self.tree.arg(None, left),
            self.tree.arg(None, right),
            self.tree.arg(Some("T"), ty),
        ];
        Ok(self.tree.call(eq, &list))
    }

    /// An entry of a value of `name#Arguments`: a parameter held in the program
    /// and given its own name is the bare name, which `name = name` written
    /// out is not; any other is `param = value` (`lang.md` 2.13).
    fn args_entry(&self, index: usize, param: Symbol, value: ExprId, pun: bool) -> Arg {
        let named = !(pun && self.param_runs(index));
        Arg {
            name: named.then(|| Ident::new(param, self.tree.span)),
            value,
        }
    }

    /// `arguments#.param`.
    fn arg_of(&mut self, param: Symbol) -> ExprId {
        let base = self.tree.name("args#");
        let field = Ident::new(param, self.tree.span);
        self.tree.expr(Expr::Path { base, field })
    }

    /// `name#Held`: of each state of the frame, the equation of each
    /// parameter it keeps to the argument the task started with.
    fn held_def(
        &mut self,
        names: &PartNames,
        binders_of: &[Binder],
        stops: &[(usize, Stop)],
    ) -> Elab<'r, ExprId> {
        let params: Vec<Symbol> = binders_of.iter().map(|binder| binder.name.sym).collect();
        let params = params.as_slice();
        let args_ty = self.args_at(names);
        let frame_ty = self.frame_at(names);
        // The arguments and the frame are only read in types here
        // (`lang.md` 4.11).
        let args_ty = self.tree.marked(Mark::Zero, args_ty);
        let frame_ty = self.tree.marked(Mark::Zero, frame_ty);
        let mut binders = self.key_binders(true)?;
        binders.push(self.tree.binder("args#", args_ty));
        // The keys are written by name, and the arguments too where the
        // type of the frame names them.
        let named = binders.len().saturating_sub(usize::from(!self.by_args));
        self.found_by_checker(&mut binders[..named]);
        binders.push(self.tree.binder("frame", frame_ty));
        let start = self.start_pattern(params);
        let values: Vec<Option<Symbol>> = params.iter().map(|param| Some(*param)).collect();
        let eqs = self.held_eqs(binders_of, &values)?;
        let start_held = self.tuple_or_unit(&eqs);
        let mut branches = vec![(start, self.tree.block(&[], Some(start_held)))];
        for at in 0..self.numbers.len() {
            let ctor = format!("Await{}", at + 1);
            let stop = stops
                .iter()
                .find(|(number, _)| *number == at)
                .map(|(_, stop)| stop.clone());
            let Some(stop) = stop else {
                let pat = self.tree.pat_ctor(&ctor, &[]);
                let unit = self.tree.name("Unit");
                branches.push((pat, self.tree.block(&[], Some(unit))));
                continue;
            };
            let mut fields: Vec<(Symbol, PatId)> = stop
                .fields
                .iter()
                .map(|field| (field.field, self.tree.pat_name(field.field)))
                .collect();
            if stop.child.is_some() {
                if !stop.args_defined {
                    let field = self.tree.sym(&format!("fa#{at}"));
                    let args = self.tree.sym(&format!("a#{at}"));
                    fields.push((field, self.tree.pat_name(args)));
                }
                let field = self.tree.sym(&format!("fs#{at}"));
                let state = self.tree.sym(&format!("s#{at}"));
                fields.push((field, self.tree.pat_name(state)));
            }
            let pat = self
                .tree
                .pat_ctor_with(&ctor, &fields, &erased_fields(self.tree, at, &stop));
            let values = self.param_fields(&stop);
            let held = self.held_eqs(binders_of, &values)?;
            let held = self.tuple_or_unit(&held);
            branches.push((pat, self.tree.block(&[], Some(held))));
        }
        let frame = self.tree.name("frame");
        let body = self.tree.matching(frame, &branches);
        let body = self.tree.block(&[], Some(body));
        let sort = self.tree.expr(Expr::Type);
        let sort = self.tree.marked(Mark::Zero, sort);
        Ok(self.tree.function(&binders, Some(sort), Some(body)))
    }

    /// The tuple type of these fields, or `Unit` with none.
    fn tuple_or_unit(&mut self, fields: &[Binder]) -> ExprId {
        if fields.is_empty() {
            self.tree.name("Unit")
        } else {
            self.tree.tuple_type(fields)
        }
    }

    /// `name#State`: the frame and what is held, over the arguments the
    /// task started with.
    fn state_def(&mut self, names: &PartNames, stops: &[(usize, Stop)]) -> Elab<'r, ExprId> {
        let mut params = self.key_binders(true)?;
        if self.keys_in_args() {
            self.found_by_checker(&mut params);
        }
        params.push(self.args_binder(names, true));
        let frame_ty = self.frame_at(names);
        let args_name = self.tree.name("args#");
        let frame_name = self.tree.name("frame");
        // Where the type of `frame` names the arguments, they are given by
        // name, after it (`lang.md` 2.3).
        let args = match self.by_args {
            true => vec![
                self.tree.arg(None, frame_name),
                self.tree.arg(Some("args#"), args_name),
            ],
            false => vec![
                self.tree.arg(None, args_name),
                self.tree.arg(None, frame_name),
            ],
        };
        let held_ty = self.keyed(names.held, args, true);
        let fields = vec![
            self.tree.binder("frame", frame_ty),
            self.tree.binder("held", held_ty),
        ];
        let state = self.tree.sym("State");
        let once = self.frame_runs_once
            || stops.iter().any(|(_, stop)| {
                stop.fields
                    .iter()
                    .any(|field| matches!(field.how, How::Kept(Held::Once | Held::Token)))
            });
        let mark = (!once && self.keys.is_empty()).then_some(Mark::Many);
        Ok(self.tree.type_def(mark, &params, &[(state, fields)]))
    }

    /// `name#State(arguments#)`.
    fn state_at(&mut self, names: &PartNames) -> ExprId {
        let args = self.tree.name("args#");
        let arg = self.tree.arg(None, args);
        let found = self.keys_in_args();
        self.keyed(names.state, vec![arg], found)
    }

    /// `name#Output(arguments#)`.
    fn output_at(&mut self, names: &PartNames) -> ExprId {
        let args = self.tree.name("args#");
        let arg = self.tree.arg(None, args);
        let found = self.keys_in_args();
        self.keyed(names.output, vec![arg], found)
    }

    /// `name#Arguments`, at the keys.
    fn args_at(&mut self, names: &PartNames) -> ExprId {
        self.keyed(names.args, Vec::new(), false)
    }

    /// `arguments#: ghost name#Arguments` where the arguments are erased, and `arguments#:
    /// name#Arguments` elsewhere.
    fn args_binder(&mut self, names: &PartNames, erased: bool) -> Binder {
        let ty = self.args_at(names);
        let ty = if erased {
            self.tree.marked(Mark::Zero, ty)
        } else {
            ty
        };
        self.tree.binder("args#", ty)
    }

    /// `name#Output`: the type of the result at the arguments, each
    /// parameter it names read off them.
    fn output_def(&mut self, names: &PartNames, result: ExprId) -> Elab<'r, ExprId> {
        let args = self.args_binder(names, true);
        // The result is a value the frame holds, so its type is of class
        // `linear` at most, as `Machine.Output` says (`lang.md` 4.11).
        let sort = self.tree.expr(Expr::Type);
        let sort = self.tree.marked(Mark::One, sort);
        // A parameter the body reads through the arguments is read so in
        // the result's type too, and is bound by no local, whose type the
        // backend would read where it lays the result out (`lang.md` 5).
        let hidden = bound_in(self.tree.src, result);
        let through: BTreeSet<Symbol> = self
            .through_defined
            .iter()
            .copied()
            .filter(|param| !hidden.contains(param))
            .collect();
        let mut stmts = Vec::new();
        for param in self.params.clone() {
            if through.contains(&param) {
                continue;
            }
            let pat = self.tree.pat_name(param);
            let base = self.tree.name("args#");
            let field = Ident::new(param, self.tree.span);
            let value = self.tree.expr(Expr::Path { base, field });
            stmts.push(self.tree.let_stmt(pat, None, value, None));
        }
        self.tree.through_args = through;
        let result = self.copy_expr(result);
        self.tree.through_args.clear();
        let result = result?;
        let body = self.tree.block(&stmts, Some(result));
        let mut binders = self.key_binders(true)?;
        if self.keys_in_args() {
            self.found_by_checker(&mut binders);
        }
        binders.push(args);
        Ok(self.tree.function(&binders, Some(sort), Some(body)))
    }

    /// `name#Asks`: of each state, the request it waits on, rebuilt from what
    /// it holds; `.None` at the start.
    fn asks_def(
        &mut self,
        names: &PartNames,
        params: &[Symbol],
        stops: &[(usize, Stop)],
    ) -> Elab<'r, ExprId> {
        let args = self.args_binder(names, true);
        let frame = self.frame_ref(names);
        let state = self.state_at(names);
        // The state is only read in types here (`lang.md` 4.11).
        let state = self.tree.marked(Mark::Zero, state);
        // The keys and the arguments are written by name.
        let mut binders = self.key_binders(true)?;
        binders.push(args);
        self.found_by_checker(&mut binders);
        binders.push(self.tree.binder(FRAME_AT, frame));
        binders.push(self.tree.binder("state", state));
        let option = self.tree.name("Option");
        let asking = self.tree.path(&["std", "driver", "Asking"]);
        let arg = self.tree.arg(None, asking);
        let result = self.tree.call(option, &[arg]);
        // `.State(frame = frame#, held = held#) = state;`
        let frame_pat = self.tree.pat_named("frame#");
        let held_pat = self.tree.pat_named("held#");
        let frame_sym = self.tree.sym("frame");
        let held_sym = self.tree.sym("held");
        let whole = self
            .tree
            .pat_ctor("State", &[(frame_sym, frame_pat), (held_sym, held_pat)]);
        let state_name = self.tree.name("state");
        let open = self.tree.let_stmt(whole, None, state_name, None);
        let start = self.start_pattern(params);
        let none = self.tree.ctor("None");
        let mut branches = vec![(start, self.tree.block(&[], Some(none)))];
        for at in 0..self.numbers.len() {
            let ctor = format!("Await{}", at + 1);
            let stop = stops
                .iter()
                .find(|(number, _)| *number == at)
                .map(|(_, stop)| stop.clone());
            let Some(stop) = stop else {
                // A state no path reaches waits on nothing.
                let pat = self.tree.pat_ctor(&ctor, &[]);
                let none = self.tree.ctor("None");
                branches.push((pat, self.tree.block(&[], Some(none))));
                continue;
            };
            let mut fields: Vec<(Symbol, PatId)> = stop
                .fields
                .iter()
                .map(|field| (field.field, self.tree.pat_name(field.field)))
                .collect();
            if stop.child.is_some() {
                // What the child waits on, as the state keeps it.
                let field = self.tree.sym(&format!("fw#{at}"));
                let asked = self.tree.sym(&format!("w#{at}"));
                fields.push((field, self.tree.pat_name(asked)));
                let pat =
                    self.tree
                        .pat_ctor_with(&ctor, &fields, &erased_fields(self.tree, at, &stop));
                let asked = self.tree.name(&format!("w#{at}"));
                let some = self.tree.ctor("Some");
                let arg = self.tree.arg(Some("value"), asked);
                let value = self.tree.call(some, &[arg]);
                branches.push((pat, self.tree.block(&[], Some(value))));
                continue;
            }
            if stop.unseen {
                // The request by its kind, in the mail of that kind.
                fields.extend(self.kinded_pats(at, &["fk", "fo", "fb"]));
                let pat =
                    self.tree
                        .pat_ctor_with(&ctor, &fields, &erased_fields(self.tree, at, &stop));
                let mut arms = Vec::new();
                for (kind, _) in self.ops.clone() {
                    let mail = {
                        let slots = self.tree.name(SLOTS);
                        let mail = self.tree.field(slots, &mail_field(&kind));
                        self.tree.expr(Expr::AddressOf(mail))
                    };
                    let kind_value = self.tree.ctor(&kind);
                    let op = self.tree.name(&format!("fo#{at}"));
                    let bound = self.tree.name(&format!("fb#{at}"));
                    let list = [
                        self.tree.arg(None, kind_value),
                        self.tree.arg(None, op),
                        self.tree.arg(None, bound),
                        self.tree.arg(None, mail),
                    ];
                    let asking = self.tree.ctor("Asking");
                    let asked = self.tree.call(asking, &list);
                    let some = self.tree.ctor("Some");
                    let arg = self.tree.arg(Some("value"), asked);
                    let value = self.tree.call(some, &[arg]);
                    let pat = self.tree.pat_ctor(&kind, &[]);
                    arms.push((pat, self.tree.block(&[], Some(value))));
                }
                let kind = self.tree.name(&format!("fk#{at}"));
                let value = self.tree.matching(kind, &arms);
                branches.push((pat, self.tree.block(&[], Some(value))));
                continue;
            }
            let kind = self.kind_at(at)?;
            let pat = self
                .tree
                .pat_ctor_with(&ctor, &fields, &erased_fields(self.tree, at, &stop));
            let reach = self.field_reach(&stop)?;
            let want = stop.want.ok_or(ElabError::Core(CoreError::BadId))?;
            let want = self.core_of(want, stop.want_level, reach);
            // `std.driver.asking(<request>, at#.m#K.pointer)`: the request, in
            // the mail of its kind; or `fr#.state.frame.fm#.pointer`, the mail of
            // the stop, the field of the constructor of this branch
            // (`lang.md` 2.10).
            let mail = match self.in_state.contains(&at) {
                true => {
                    let base = self.tree.name(FRAME_AT);
                    let state = self.tree.field(base, "state");
                    let frame = self.tree.field(state, "frame");
                    let mail = self.tree.field(frame, STOP_MAIL);
                    self.tree.expr(Expr::AddressOf(mail))
                }
                false => {
                    let slots = self.tree.name(SLOTS);
                    let mail = self.tree.field(slots, &mail_field(&kind));
                    self.tree.expr(Expr::AddressOf(mail))
                }
            };
            let asking = self.tree.path(&["std", "driver", "asking"]);
            let list = [self.tree.arg(None, want), self.tree.arg(None, mail)];
            let asked = self.tree.call(asking, &list);
            let some = self.tree.ctor("Some");
            let arg = self.tree.arg(Some("value"), asked);
            let value = self.tree.call(some, &[arg]);
            branches.push((pat, self.tree.block(&[], Some(value))));
        }
        let frame = self.tree.name("frame#");
        let matched = self.tree.matching(frame, &branches);
        let slots = self.slots_of_frame();
        let body = self.tree.block(&[slots, open], Some(matched));
        // Its result is erased, so the function is with no mark (`lang.md`
        // 1.2).
        Ok(self.tree.function(&binders, Some(result), Some(body)))
    }

    /// `at# = fr#.slots.pointer;`: the record of slots of the frame a family
    /// is given, by the name the tokens of the slots are written with.
    fn slots_of_frame(&mut self) -> StmtId {
        let frame = self.tree.name(FRAME_AT);
        let slots = self.tree.field(frame, "slots");
        let address = self.tree.expr(Expr::AddressOf(slots));
        let pat = self.tree.pat_named(SLOTS);
        self.tree.let_stmt(pat, None, address, None)
    }

    /// `name#start`: the first state, built where the task starts from the
    /// arguments it holds and written into the frame, with the equation that
    /// it waits on nothing yet, and what the task holds of its frame there:
    /// the cell of the state cut, and the empty record of slots (`lang.md`
    /// 4.11).
    ///
    /// ```text
    /// function (args#: name#Arguments, fr#: Pointer(Frame(name#State(args#), name#Children(args#))),
    ///     cell: Access(fr#.state.pointer, .Uninitialized), empty: Access(fr#.slots.pointer, .Uninitialized))
    ///     -> (state: ghost name#State(args#), filled: Filled(state),
    ///         fresh: Eq(name#Asks(fr#, state, args# = args#), .None),
    ///         slots: name#Kids(fr#, state, args# = args#))
    /// {
    ///     first#: name#State(args#) = ...;
    ///     mut fr#.state = first#;
    ///     std.driver.stated(at = fr#.state.frame.pointer);
    ///     (fresh = .Reflexivity, state = first#)
    /// }
    /// ```
    ///
    /// The state is built of the arguments, a value in hand, so the checker
    /// decides that it is full (`lang.md` 3.1).
    fn start_def(&mut self, names: &PartNames) -> Elab<'r, ExprId> {
        let args = self.args_binder(names, false);
        let frame_ty = self.frame_ref(names);
        let token_at = |this: &mut Self, former: &str, field: &str, content: ExprId| -> ExprId {
            let head = this.tree.path(&["std", "memory", former]);
            let frame = this.tree.name(FRAME_AT);
            let place = this.tree.field(frame, field);
            let place = this.tree.expr(Expr::AddressOf(place));
            let list = [this.tree.arg(None, place), this.tree.arg(None, content)];
            this.tree.call(head, &list)
        };
        let uninit = self.tree.ctor("Uninitialized");
        let cell_ty = token_at(self, "Access", "state", uninit);
        let uninit = self.tree.ctor("Uninitialized");
        let empty_ty = token_at(self, "Access", "slots", uninit);
        let mut binders = self.key_binders(false)?;
        binders.extend([
            args,
            self.tree.binder(FRAME_AT, frame_ty),
            self.tree.binder("cell", cell_ty),
            self.tree.binder("empty", empty_ty),
        ]);
        let state_ty = self.state_at(names);
        let state_ty = self.tree.marked(Mark::Zero, state_ty);
        let filled_ty = {
            let head = self.tree.name("Filled");
            let state = self.tree.name("state");
            let arg = self.tree.arg(None, state);
            self.tree.call(head, &[arg])
        };
        let fresh_ty = {
            let eq = self.tree.name("Equal");
            let frame = self.tree.name(FRAME_AT);
            let asked = self.asks_at(names, frame, "state");
            let none = self.tree.ctor("None");
            let list = [self.tree.arg(None, asked), self.tree.arg(None, none)];
            self.tree.call(eq, &list)
        };
        let slots_held = {
            let args = self.tree.name("args#");
            let at = self.tree.name(FRAME_AT);
            let state = self.tree.name("state");
            let list = vec![
                self.tree.arg(None, at),
                self.tree.arg(None, state),
                self.tree.arg(Some("args#"), args),
            ];
            self.keyed(names.kids, list, true)
        };
        let fields = [
            self.tree.binder("state", state_ty),
            self.tree.binder("filled", filled_ty),
            self.tree.binder("fresh", fresh_ty),
            self.tree.binder("slots", slots_held),
        ];
        let result = self.tree.tuple_type(&fields);
        let mut stmts = Vec::new();
        let value = self.start_value();
        let ty = self.state_at(names);
        let pat = self.tree.pat_named(FIRST);
        stmts.push(self.tree.let_stmt(pat, Some(ty), value, None));
        let target = {
            let frame = self.tree.name(FRAME_AT);
            self.tree.field(frame, "state")
        };
        let first = self.tree.name(FIRST);
        stmts.push(self.tree.write(target, first));
        stmts.push(self.stated_at(FRAME_AT));
        let refl = self.tree.ctor("Reflexivity");
        let first = self.tree.name(FIRST);
        let entries = [
            self.tree.arg(Some("state"), first),
            self.tree.arg(Some("fresh"), refl),
        ];
        let tuple = self.tree.tuple(&entries);
        let body = self.tree.block(&stmts, Some(tuple));
        Ok(self.tree.function(&binders, Some(result), Some(body)))
    }

    /// The first state, read off `arguments#`: `.State(frame = .Start(p =
    /// args#.p, ...), held = (f#k = .Reflexivity))`. Each parameter, a token too,
    /// is read by its path: the type of one may name another, which a path
    /// names as the type of `arguments#` does. The value is one expression, with
    /// no block: a block states the facts of the accesses in scope in front
    /// of what it makes (`lang.md` 4.6), which gives a token back under a
    /// new name, and the state would then not be the term the types of the
    /// fields after it in `name#start` name.
    fn start_value(&mut self) -> ExprId {
        let params = self.params.clone();
        let mut fields = Vec::with_capacity(params.len());
        for (index, param) in params.iter().enumerate() {
            if self.param_defined(index) {
                continue;
            }
            let field = Ident::new(*param, self.tree.span);
            let base = self.tree.name("args#");
            let value = self.tree.expr(Expr::Path { base, field });
            let arg = Arg {
                name: Some(field),
                value,
            };
            fields.push((index, arg));
        }
        let mut fields = self.runs_first(fields);
        // No parameter runs here, so the byte the cut asks for comes first.
        if self.start_needs_no_byte() {
            let none = self.tree.number("0");
            fields.insert(0, self.tree.arg(Some(NO_BYTE), none));
        }
        let start = self.tree.ctor("Start");
        let frame = if fields.is_empty() {
            start
        } else {
            self.tree.call(start, &fields)
        };
        let all: Vec<Option<Symbol>> = self.params.iter().map(|param| Some(*param)).collect();
        let mut eqs = Vec::new();
        for name in self.held_names(&all) {
            let refl = self.tree.ctor("Reflexivity");
            eqs.push(self.tree.arg(Some(&name), refl));
        }
        let held = if eqs.is_empty() {
            self.tree.ctor("Unit")
        } else {
            self.tree.held_tuple(&eqs)
        };
        let args = [
            self.tree.arg(Some("frame"), frame),
            self.tree.arg(Some("held"), held),
        ];
        let state = self.tree.ctor("State");
        self.tree.call(state, &args)
    }

    /// `.Start(p, ...)`, each parameter bound by its name: the bare name
    /// where it is held in the program, `name = name` where it is a token or
    /// erased (`lang.md` 2.6).
    fn start_pattern(&mut self, params: &[Symbol]) -> PatId {
        self.start_pattern_with(params, &[])
    }

    /// The same, with `extra` bound before the parameters: fields that run.
    fn start_pattern_with(&mut self, params: &[Symbol], extra: &[(Symbol, PatId)]) -> PatId {
        let kept: Vec<(usize, Symbol)> = params
            .iter()
            .enumerate()
            .filter(|(index, _)| !self.param_defined(*index))
            .map(|(index, sym)| (index, *sym))
            .collect();
        let fields: Vec<(usize, (Symbol, PatId))> = kept
            .into_iter()
            .map(|(index, sym)| (index, (sym, self.tree.pat_name(sym))))
            .collect();
        let mut fields = self.runs_first(fields);
        for (at, field) in extra.iter().enumerate() {
            fields.insert(at, *field);
        }
        let labelled: BTreeSet<Symbol> = params
            .iter()
            .enumerate()
            .filter(|(index, _)| !self.param_runs(*index))
            .map(|(_, sym)| *sym)
            .collect();
        self.tree.pat_ctor_with("Start", &fields, &labelled)
    }

    /// The entries of the parameters, each with its number, those held in
    /// the program first and the rest after, each part in the order of the
    /// parameters: a token or an erased entry is written after the ones
    /// that run (`lang.md` 2.3).
    ///
    /// Cost: linear in the entries.
    /// Invariants: none.
    /// Mirrors: none.
    /// Called by: [`Lowering::args_value`], [`Lowering::start_pattern`],
    /// [`Lowering::start_value`].
    fn runs_first<T>(&self, entries: Vec<(usize, T)>) -> Vec<T> {
        let (runs, rest): (Vec<_>, Vec<_>) = entries
            .into_iter()
            .partition(|(index, _)| self.param_runs(*index));
        runs.into_iter()
            .chain(rest)
            .map(|(_, entry)| entry)
            .collect()
    }

    /// Whether the parameter numbered `index` is held in the program, as
    /// the plain function saw it at any `await`: a token or an erased one is
    /// not.
    fn param_runs(&self, index: usize) -> bool {
        let Some(level) = self.param_levels.get(index) else {
            return true;
        };
        // Where no `await` saw it, the class of its type says it.
        let erased = self.params_erased.get(index).copied().unwrap_or(false);
        self.seen
            .values()
            .find_map(|seen| seen.locals.get(level))
            .map_or(!erased, |local| {
                matches!(local.held, Held::Once | Held::Many)
            })
    }

    /// `name#step`: the step, of the type of the field `step` of
    /// `std.driver.Machine` at the parts (`lang.md` 4.11). It takes the
    /// state out of the frame, runs the turn the state names, and leaves
    /// what `AfterOf` asks.
    ///
    /// ```text
    /// function (args#: ghost name#Arguments, at#: Pointer(Frame(name#State(args#), name#Children(args#))),
    ///     out#: Pointer(name#Output(args#)), state: ghost name#State(args#),
    ///     own: OwnOf(..., args#, at#, out#, state),
    ///     got#: Wake(name#Asks(at#.slots.pointer, state, args# = args#)),
    ///     thread, done, host, root)
    ///     -> Result((host, next: Step, after, own: AfterOf(...), root), Exited)
    /// ```
    fn step_def(&mut self, names: &PartNames, branches: Vec<(PatId, ExprId)>) -> Elab<'r, ExprId> {
        let args = self.args_binder(names, true);
        let reference = |this: &mut Self, ty: ExprId| -> ExprId {
            let head = this.tree.path(&["std", "memory", "Pointer"]);
            let arg = this.tree.arg(None, ty);
            this.tree.call(head, &[arg])
        };
        let at_ty = self.frame_ref(names);
        let output = self.output_at(names);
        let out_ty = reference(self, output);
        let state = self.state_at(names);
        let state = self.tree.marked(Mark::Zero, state);
        let own_ty = {
            let head = self.tree.path(&["std", "driver", "OwnOf"]);
            let mut list = Vec::new();
            for family in [
                Family::State,
                Family::Output,
                Family::Slots,
                Family::SlotAccess,
            ] {
                let value = self.family(names, family);
                list.push(self.tree.arg(None, value));
            }
            for name in ["args#", "at#", "out#", STATE] {
                let value = self.tree.name(name);
                list.push(self.tree.arg(None, value));
            }
            self.tree.call(head, &list)
        };
        let got_ty = self.wake_type(names, STATE);
        let thread_ty = self.tree.path(&["std", "invariant", "ThreadId"]);
        let done_ty = {
            let list = self.tree.name("List");
            let event = self.tree.path(&["std", "effects", "Event"]);
            let arg = self.tree.arg(None, event);
            self.tree.call(list, &[arg])
        };
        let host_at = |this: &mut Self, done: ExprId| -> ExprId {
            let host = this.tree.path(&["std", "effects", "Host"]);
            let arg = this.tree.arg(None, done);
            this.tree.call(host, &[arg])
        };
        let done_name = self.tree.name("done");
        let host_ty = host_at(self, done_name);
        let mask = |this: &mut Self| -> ExprId {
            let head = this.tree.path(&["std", "invariant", "Mask"]);
            let thread = this.tree.name(THREAD);
            let top = this.tree.ctor("Top");
            let list = [this.tree.arg(None, thread), this.tree.arg(None, top)];
            this.tree.call(head, &list)
        };
        let root_ty = mask(self);
        let mut binders = self.key_binders(false)?;
        binders.extend([
            args,
            self.tree.binder("at#", at_ty),
            self.tree.binder("out#", out_ty),
            self.tree.binder(STATE, state),
            self.tree.binder("own#", own_ty),
            self.tree.binder(GOT, got_ty),
            self.tree.binder(THREAD, thread_ty),
            self.tree.binder("done", done_ty),
            self.tree.binder("host", host_ty),
            self.tree.binder(ROOT, root_ty),
        ]);
        let result = self.step_result(names);
        let mut stmts = Vec::new();
        let opened = {
            let frame_sym = self.tree.sym("frame");
            let held_sym = self.tree.sym("held");
            let frame = self.tree.pat_named("f0#");
            let held = self.tree.pat_named("h0#");
            self.tree
                .pat_ctor("State", &[(frame_sym, frame), (held_sym, held)])
        };
        // Where a stop holds its mail, the step reads the tag of the frame
        // through its shell: `.State(frame = f0#, held = h0#) = state#;` names
        // the frame the task is at, which the `match` on the frame's address
        // below refines, and what the task owns and what woke it are taken
        // at it (`lang.md` 2.6, 2.10). Elsewhere the task holds the cell of
        // its state whole, and the step reads the state whole and matches on
        // the value, which refines `state#` itself.
        let opens = !self.in_state.is_empty();
        let state_name = self.tree.name(STATE);
        if opens {
            stmts.push(self.tree.let_stmt(opened, None, state_name, None));
        }
        let state_at = |this: &mut Self| -> ExprId {
            if !opens {
                return this.tree.name(STATE);
            }
            let frame = this.tree.name("f0#");
            let held = this.tree.name("h0#");
            let list = [
                this.tree.arg(Some("frame"), frame),
                this.tree.arg(Some("held"), held),
            ];
            let ctor = this.tree.ctor("State");
            this.tree.call(ctor, &list)
        };
        let own_at = {
            let head = self.tree.path(&["std", "driver", "OwnOf"]);
            let mut list = Vec::new();
            for family in [
                Family::State,
                Family::Output,
                Family::Slots,
                Family::SlotAccess,
            ] {
                let value = self.family(names, family);
                list.push(self.tree.arg(None, value));
            }
            for name in ["args#", "at#", "out#"] {
                let value = self.tree.name(name);
                list.push(self.tree.arg(None, value));
            }
            let state = state_at(self);
            list.push(self.tree.arg(None, state));
            self.tree.call(head, &list)
        };
        let pat = self.tree.pat_named("own1#");
        let own = self.tree.name("own#");
        stmts.push(self.tree.let_stmt(pat, Some(own_at), own, None));
        let got_at = {
            let state = state_at(self);
            let asked = self.asks_of(names, state);
            let wake = self.tree.path(&["std", "driver", "Wake"]);
            let arg = self.tree.arg(None, asked);
            self.tree.call(wake, &[arg])
        };
        let pat = self.tree.pat_named("got#");
        let got = self.tree.name(GOT);
        stmts.push(self.tree.let_stmt(pat, Some(got_at), got, None));
        // `(filled = filled#, result = slot0#, slots = (cell = (frame =
        // frame0#, state = cell0#), slots = kids#)) = own1#;`: what the task
        // owns, each by its name.
        {
            // The tokens of the fields are bound by a name of their own: their
            // type is a record only in a branch of the frame (`lang.md` 2.6).
            let cell = match opens {
                false => self.tree.pat_named("cell0#"),
                true => {
                    let parts = [
                        ("fields", "fields0#"),
                        ("frame", "frame0#"),
                        ("state", "cell0#"),
                    ];
                    let parts: Vec<(Option<Symbol>, PatId)> = parts
                        .iter()
                        .map(|(field, name)| {
                            (Some(self.tree.sym(field)), self.tree.pat_named(name))
                        })
                        .collect();
                    self.tree.pat_tuple(&parts)
                }
            };
            let kids = self.tree.pat_named("kids#");
            let inner = [
                (Some(self.tree.sym("cell")), cell),
                (Some(self.tree.sym("slots")), kids),
            ];
            let inner = self.tree.pat_tuple(&inner);
            let mut fields: Vec<(Option<Symbol>, PatId)> =
                [("filled", "filled#"), ("result", "slot0#")]
                    .iter()
                    .map(|(field, name)| (Some(self.tree.sym(field)), self.tree.pat_named(name)))
                    .collect();
            fields.push((Some(self.tree.sym("slots")), inner));
            let pat = self.tree.pat_tuple(&fields);
            let own = self.tree.name("own1#");
            stmts.push(self.tree.let_stmt(pat, None, own, None));
        }
        // `match at#.state.frame.pointer { .C { ... } ... }`: the tag of the
        // frame, read through the access to it, or through its shell where
        // the frame is held cut; each branch reads the state whole, the
        // mend of what the task holds, and goes on as the branch of its
        // constructor (`lang.md` 2.10).
        if !opens {
            // `(got = whole#, same = read#) = move_out(at = at#.state.pointer);
            // match whole# { .State(frame = phase#, held = held#) { match
            // phase# { .C(..) { .Reflexivity = read#; ... } ... } } }`: the state is
            // read whole, and the equation refines `state#` to what each
            // branch binds (`lang.md` 2.6).
            stmts.push(self.read_state());
            let mut arms = Vec::with_capacity(branches.len());
            for (pat, body) in branches {
                let (at, _) = branch_number(self, (pat, body));
                let mut inner = match at {
                    0 => Vec::new(),
                    at => self.step_pre.remove(&(at - 1)).unwrap_or_default(),
                };
                inner.push(self.refl("read#"));
                arms.push((pat, self.tree.block(&inner, Some(body))));
            }
            let phase = self.tree.name("phase#");
            let matched = self.tree.matching(phase, &arms);
            let matched = self.tree.block(&[], Some(matched));
            let phase_pat = self.tree.pat_named("phase#");
            let held_pat = self.tree.pat_named("held#");
            let frame_sym = self.tree.sym("frame");
            let held_sym = self.tree.sym("held");
            let whole = self
                .tree
                .pat_ctor("State", &[(frame_sym, phase_pat), (held_sym, held_pat)]);
            let whole_name = self.tree.name("whole#");
            let read = self.tree.matching(whole_name, &[(whole, matched)]);
            let body = self.tree.block(&stmts, Some(read));
            return Ok(self.tree.function(&binders, Some(result), Some(body)));
        }
        let mut ctors: Vec<String> = vec!["Start".to_string()];
        ctors.extend((0..self.numbers.len()).map(|at| format!("Await{}", at + 1)));
        let mut outer = Vec::new();
        for (pat, body) in branches {
            let (at, _) = branch_number(self, (pat, body));
            let ctor = match at {
                0 => "Start".to_string(),
                at => format!("Await{at}"),
            };
            let mut inner = match at {
                0 => Vec::new(),
                at => self.step_pre.remove(&(at - 1)).unwrap_or_default(),
            };
            // A stop that holds its mail: the state read by its path is the
            // content of the cell, mended at the reply, so the `match` on it
            // has the stop's branch alone and binds the reply in the mail.
            if at > 0 && self.in_state.contains(&(at - 1)) {
                // `whole#`, erased: the state the step is at, of the frame
                // read and what the task holds of it.
                let whole_stmt = {
                    let ty = self.state_at(names);
                    let ty = self.tree.marked(Mark::Zero, ty);
                    let frame = self.tree.name("phase#");
                    let held = self.tree.name("h0#");
                    let list = [
                        self.tree.arg(Some("frame"), frame),
                        self.tree.arg(Some("held"), held),
                    ];
                    let ctor = self.tree.ctor("State");
                    let value = self.tree.call(ctor, &list);
                    let pat = self.tree.pat_named("whole#");
                    self.tree.let_stmt(pat, Some(ty), value, None)
                };
                let held_stmt = {
                    let pat = self.tree.pat_named("held#");
                    let held = self.tree.name("h0#");
                    self.tree.let_stmt(pat, None, held, None)
                };
                let mut arms = Vec::with_capacity(ctors.len());
                for other in &ctors {
                    if *other == ctor {
                        let refl = self.refl("read#");
                        let body = self.tree.block(&[refl, held_stmt, whole_stmt], Some(body));
                        arms.push((pat, body));
                        continue;
                    }
                    let pat = self.tree.pat_ctor(other, &[]);
                    let refuted = self.refuted("read#");
                    arms.push((pat, refuted));
                }
                let phase = self.tree.name("phase#");
                let matched = self.tree.matching(phase, &arms);
                let matched = self.tree.block(&[], Some(matched));
                // `match move_out(at = at#.state.frame.pointer) { (got = phase#,
                // same = read#) { match phase# { ... } } }`: the frame alone,
                // mended at the reply; the erased `held` stays in the shell.
                let read_pat = {
                    let got = self.tree.pat_named("phase#");
                    let same = self.tree.pat_named("read#");
                    let got_sym = self.tree.sym("got");
                    let same_sym = self.tree.sym("same");
                    self.tree
                        .pat_tuple(&[(Some(got_sym), got), (Some(same_sym), same)])
                };
                let call = {
                    let head = self.tree.path(&["std", "memory", "move_out"]);
                    let at_name = self.tree.name("at#");
                    let cell = self.tree.field(at_name, "state");
                    let frame = self.tree.field(cell, "frame");
                    let address = self.tree.expr(Expr::AddressOf(frame));
                    let arg = self.tree.arg(Some("at"), address);
                    self.tree.call(head, &[arg])
                };
                let read = self.tree.matching(call, &[(read_pat, matched)]);
                let tag = self.tree.pat_ctor(&ctor, &[]);
                outer.push((tag, self.tree.block(&inner, Some(read))));
                continue;
            }
            inner.push(self.read_state());
            // In the branch of its constructor, `.Reflexivity = read#;`: the state
            // read is the state of the cell, so what the branch binds is
            // what the families of the frame name. The equation refutes
            // every other constructor (`lang.md` 2.6).
            let mut arms = Vec::with_capacity(ctors.len());
            for other in &ctors {
                if *other == ctor {
                    let refl = self.refl("read#");
                    let body = self.tree.block(&[refl], Some(body));
                    arms.push((pat, body));
                    continue;
                }
                let pat = self.tree.pat_ctor(other, &[]);
                let refuted = self.refuted("read#");
                arms.push((pat, refuted));
            }
            // `match whole# { .State(frame = phase#, held = held#) { match phase# { ... } } }`
            let phase = self.tree.name("phase#");
            let matched = self.tree.matching(phase, &arms);
            let matched = self.tree.block(&[], Some(matched));
            let phase_pat = self.tree.pat_named("phase#");
            let held_pat = self.tree.pat_named("held#");
            let frame_sym = self.tree.sym("frame");
            let held_sym = self.tree.sym("held");
            let whole = self
                .tree
                .pat_ctor("State", &[(frame_sym, phase_pat), (held_sym, held_pat)]);
            let whole_name = self.tree.name("whole#");
            let read = self.tree.matching(whole_name, &[(whole, matched)]);
            let tag = self.tree.pat_ctor(&ctor, &[]);
            outer.push((tag, self.tree.block(&inner, Some(read))));
        }
        let frame = {
            let at = self.tree.name("at#");
            let state = self.tree.field(at, "state");
            let frame = self.tree.field(state, "frame");
            self.tree.expr(Expr::AddressOf(frame))
        };
        let matched = self.tree.matching(frame, &outer);
        let body = self.tree.block(&stmts, Some(matched));
        Ok(self.tree.function(&binders, Some(result), Some(body)))
    }

    /// `(got = whole#, same = read#) = std.memory.move_out(at = at#.state.pointer);`:
    /// the state, a value the frame owns, taken out whole; the access to its
    /// cell is the mend of what the task holds of it. A stop writes the next
    /// one back (`lang.md` 2.10, 4.11).
    fn read_state(&mut self) -> StmtId {
        let whole = self.tree.pat_named("whole#");
        let read_pat = self.tree.pat_named("read#");
        let got_sym = self.tree.sym("got");
        let same_sym = self.tree.sym("same");
        let pat = self
            .tree
            .pat_tuple(&[(Some(got_sym), whole), (Some(same_sym), read_pat)]);
        let read = self.tree.path(&["std", "memory", "move_out"]);
        let at = self.tree.name("at#");
        let cell = self.tree.field(at, "state");
        let address = self.tree.expr(Expr::AddressOf(cell));
        let arg = self.tree.arg(Some("at"), address);
        let call = self.tree.call(read, &[arg]);
        self.tree.let_stmt(pat, None, call, None)
    }

    /// The type of the result of the step, which each part after an `await`
    /// or of a loop gives too, as the step calls it in tail position:
    /// `Result((host: Host(append(_, done)), next: Step, after: 0
    /// name#State(args#), own: AfterOf(...), root: Mask(thread, .Top)),
    /// Exited)`.
    fn step_result(&mut self, names: &PartNames) -> ExprId {
        let host_at = |this: &mut Self, done: ExprId| -> ExprId {
            let host = this.tree.path(&["std", "effects", "Host"]);
            let arg = this.tree.arg(None, done);
            this.tree.call(host, &[arg])
        };
        let mask = |this: &mut Self| -> ExprId {
            let head = this.tree.path(&["std", "invariant", "Mask"]);
            let thread = this.tree.name(THREAD);
            let top = this.tree.ctor("Top");
            let list = [this.tree.arg(None, thread), this.tree.arg(None, top)];
            this.tree.call(head, &list)
        };
        let appended = {
            let append = self.tree.name("append");
            let hole = self.tree.expr(Expr::Hole);
            let done = self.tree.name("done");
            let list = [self.tree.arg(None, hole), self.tree.arg(None, done)];
            self.tree.call(append, &list)
        };
        let host = host_at(self, appended);
        let next = self.tree.path(&["std", "driver", "Step"]);
        let after = self.state_at(names);
        let after = self.tree.marked(Mark::Zero, after);
        let own = {
            let head = self.tree.path(&["std", "driver", "AfterOf"]);
            let mut list = Vec::new();
            for family in [
                Family::State,
                Family::Output,
                Family::Slots,
                Family::Awaiting,
                Family::SlotAccess,
            ] {
                let value = self.family(names, family);
                list.push(self.tree.arg(None, value));
            }
            for name in ["args#", "at#", "out#", "next", "after"] {
                let value = self.tree.name(name);
                list.push(self.tree.arg(None, value));
            }
            self.tree.call(head, &list)
        };
        let root = mask(self);
        let fields = [
            self.tree.binder("host", host),
            self.tree.binder("next", next),
            self.tree.binder("after", after),
            self.tree.binder("own", own),
            self.tree.binder("root", root),
        ];
        let tuple = self.tree.tuple_type(&fields);
        let head = self.tree.name("Result");
        let exited = self.tree.path(&["std", "effects", "Exited"]);
        let list = [self.tree.arg(None, tuple), self.tree.arg(None, exited)];
        self.tree.call(head, &list)
    }

    /// `std.driver.Wake(name#Asks(at#, state, arguments# = arguments#))`:
    /// what wakes the task in the state of that name.
    fn wake_type(&mut self, names: &PartNames, state: &str) -> ExprId {
        let state = self.tree.name(state);
        let asked = self.asks_of(names, state);
        let wake = self.tree.path(&["std", "driver", "Wake"]);
        let arg = self.tree.arg(None, asked);
        self.tree.call(wake, &[arg])
    }

    /// `at#.slots.m#K.pointer`: the address of the mail of the kind `kind`.
    fn mail_address(&mut self, kind: &str) -> ExprId {
        let at = self.tree.name("at#");
        let slots = self.tree.field(at, "slots");
        let mail = self.tree.field(slots, &mail_field(kind));
        self.tree.expr(Expr::AddressOf(mail))
    }

    /// The kind of the request of the `await` numbered `at`.
    fn kind_at(&self, at: usize) -> Elab<'r, String> {
        self.kinds
            .get(&at)
            .cloned()
            .ok_or(ElabError::Core(CoreError::BadId))
    }

    /// `Pointer(Frame(name#State(arguments#), name#Children(arguments#)))`: the address
    /// of the frame of the task.
    fn frame_ref(&mut self, names: &PartNames) -> ExprId {
        let former = self.tree.path(&["std", "driver", "Frame"]);
        let state = self.state_at(names);
        let children = self.children_at(names, "args#");
        let list = [self.tree.arg(None, state), self.tree.arg(None, children)];
        let frame = self.tree.call(former, &list);
        let head = self.tree.path(&["std", "memory", "Pointer"]);
        let arg = self.tree.arg(None, frame);
        self.tree.call(head, &[arg])
    }

    /// A family of the machine as the record holds it, a function of the
    /// arguments that names the part (`lang.md` 4.11):
    ///
    /// ```text
    /// State = function (args) { name#State(args) }
    /// Awaiting = function (args, at, state) { name#Asks(at, state, args# = args) }
    /// SlotAccess = function (args, at, state) { name#Kids(at, state, args# = args) }
    /// ```
    fn family(&mut self, names: &PartNames, family: Family) -> ExprId {
        let (head, binders): (Symbol, &[&str]) = match family {
            Family::State => (names.state, &["arguments"]),
            Family::Output => (names.output, &["arguments"]),
            Family::Slots => (names.children, &["arguments"]),
            Family::Awaiting => (names.asks, &["arguments", "at", "state"]),
            Family::SlotAccess => (names.kids, &["arguments", "at", "state"]),
        };
        // The arguments are left out where a later binder names them, so
        // they are given by name, after the rest (`lang.md` 2.3).
        let mut list: Vec<Arg> = binders
            .iter()
            .skip(1)
            .map(|binder| {
                let value = self.tree.name(binder);
                self.tree.arg(None, value)
            })
            .collect();
        let args = self.tree.name("arguments");
        list.push(self.tree.arg((binders.len() > 1).then_some("args#"), args));
        let found = binders.len() > 1 || self.keys_in_args();
        let call = self.keyed(head, list, found);
        let body = self.tree.block(&[], Some(call));
        let params: Vec<(Option<&str>, PatId)> = binders
            .iter()
            .map(|binder| (None, self.tree.pat_named(binder)))
            .collect();
        self.tree.lambda(&params, body)
    }

    /// `F.Arguments`: the type of the arguments of the machine a future awaits.
    fn child_args_type(
        &mut self,
        machine: (TermId, u32),
        reach: &Rc<BTreeMap<u32, Reach>>,
    ) -> ExprId {
        let f = self.core_of(machine.0, machine.1, reach.clone());
        self.tree.field(f, "Arguments")
    }

    /// `F.<part>(arguments)`: a family of the machine of a child, at the
    /// arguments of that name.
    fn child_part(
        &mut self,
        machine: (TermId, u32),
        reach: &Rc<BTreeMap<u32, Reach>>,
        part: &str,
        args: &str,
    ) -> ExprId {
        let args = self.tree.name(args);
        self.child_part_at(machine, reach, part, args)
    }

    /// [`Lowering::child_part`] at the arguments `args` stands for.
    fn child_part_at(
        &mut self,
        machine: (TermId, u32),
        reach: &Rc<BTreeMap<u32, Reach>>,
        part: &str,
        args: ExprId,
    ) -> ExprId {
        let f = self.core_of(machine.0, machine.1, reach.clone());
        let family = self.tree.field(f, part);
        let arg = self.tree.arg(None, args);
        self.tree.call(family, &[arg])
    }

    /// `F.Awaiting(a#k, at#.c#j.frame.pointer, s#k)`: what the child waits on in
    /// the state its slot holds, and where, in its own frame.
    fn child_asks(
        &mut self,
        machine: (TermId, u32),
        reach: &Rc<BTreeMap<u32, Reach>>,
        at: usize,
    ) -> ExprId {
        let f = self.core_of(machine.0, machine.1, reach.clone());
        let asks = self.tree.field(f, "Awaiting");
        let args = self.tree.name(&format!("a#{at}"));
        let place = {
            let mut base = self.tree.name(SLOTS);
            for step in [format!("c#{}", self.slot_of(at)), "frame".into()] {
                base = self.tree.field(base, &step);
            }
            self.tree.expr(Expr::AddressOf(base))
        };
        let state = self.tree.name(&format!("s#{at}"));
        // An erased field takes its arguments by position.
        let list = [
            self.tree.arg(None, args),
            self.tree.arg(None, place),
            self.tree.arg(None, state),
        ];
        self.tree.call(asks, &list)
    }

    /// The name the arguments of the child of the `await` numbered `at` are
    /// read by where it is stepped (see [`Lowering::step_child`]), `a#k`
    /// elsewhere.
    fn args_name(&self, at: usize) -> String {
        match &self.child_args {
            Some((stepped, name)) if *stepped == at => name.clone(),
            _ => format!("a#{at}"),
        }
    }

    /// The slot of the `await` numbered `at`: the one of the first `await`
    /// on the same callee (see [`slots_by_callee`]).
    fn slot_of(&self, at: usize) -> usize {
        self.slots.get(&at).copied().unwrap_or(at)
    }

    /// `name#Children`: the record of the slots of the children the function
    /// awaits, one for each callee, of the cells of its locals in the frame,
    /// and of the mails no constructor of the frame holds, one for each kind
    /// (`lang.md` 2.5, 4.11). With none it is the empty record.
    ///
    /// ```text
    /// type (args#: ghost name#Arguments) {
    ///     Children(c#j: std.driver.Slot(F = F_j), ..., l#k: T_k, ..., m#K: std.driver.MailOf(.K), ...)
    /// }
    /// ```
    fn children_def(&mut self, names: &PartNames, stops: &[(usize, Stop)]) -> Elab<'r, ExprId> {
        let mut params = self.key_binders(true)?;
        if self.keys_in_args() {
            self.found_by_checker(&mut params);
        }
        params.push(self.args_binder(names, true));
        let mut fields = Vec::new();
        for (at, stop) in stops {
            let Some(machine) = stop.child else {
                continue;
            };
            if self.slot_of(*at) != *at {
                continue;
            }
            let reach = self.field_reach(stop)?;
            let f = self.core_of(machine.0, machine.1, reach);
            let slot = self.tree.path(&["std", "driver", "Slot"]);
            let arg = self.tree.arg(Some("F"), f);
            let ty = self.tree.call(slot, &[arg]);
            fields.push(self.tree.binder(&format!("c#{at}"), ty));
        }
        // The cells of the locals with an address whose scope holds an
        // `await`, each at one offset in every state (`lang.md` 2.10, 4.11).
        for (k, cell) in self.frame_cells.clone().iter().enumerate() {
            let reach = self.params_reach();
            let ty = self.core_of(cell.ty, cell.depth, reach);
            fields.push(self.tree.binder(&format!("l#{k}"), ty));
        }
        // The mail of each kind the function awaits a request of,
        // `std.driver.MailOf(.K)`, sized by that operation and its reply
        // (`lang.md` 4.11).
        for kind in self.mails.clone() {
            let mail_of = self.tree.path(&["std", "driver", "MailOf"]);
            let ctor = self.tree.ctor(&kind);
            let arg = self.tree.arg(None, ctor);
            let ty = self.tree.call(mail_of, &[arg]);
            fields.push(self.tree.binder(&mail_field(&kind), ty));
        }
        // An empty record is copied as its no bytes are.
        let mark = fields.is_empty().then_some(Mark::Many);
        let name = self.tree.sym("Children");
        Ok(self.tree.type_def(mark, &params, &[(name, fields)]))
    }

    /// `name#Kids`: what the task holds of its slots in each state. At the
    /// state of an `await` on a future, what the cut of its slot leaves, at
    /// the child's arguments and state; the other slots empty. At the state
    /// of an `await` on a request, every slot and mail empty but the mail of
    /// the request's kind, which the driver holds. Before the first stop,
    /// the empty access to the record (`lang.md` 2.5, 2.10, 4.11).
    fn kids_def(
        &mut self,
        names: &PartNames,
        params: &[Symbol],
        stops: &[(usize, Stop)],
    ) -> Elab<'r, ExprId> {
        let frame_ty = self.frame_ref(names);
        let state = self.state_at(names);
        // Only read in types (`lang.md` 4.11).
        let state_erased = self.tree.marked(Mark::Zero, state);
        // The keys and the arguments are written by name.
        let mut binders = self.key_binders(true)?;
        binders.push(self.args_binder(names, true));
        self.found_by_checker(&mut binders);
        binders.extend([
            self.tree.binder(FRAME_AT, frame_ty),
            self.tree.binder("state", state_erased),
        ]);
        let sort = self.tree.expr(Expr::Type);
        let result = self.tree.marked(Mark::Tracked, sort);
        let frame_sym = self.tree.sym("frame");
        let held_sym = self.tree.sym("held");
        let mut slots: Vec<usize> = stops
            .iter()
            .filter(|(_, stop)| stop.child.is_some())
            .map(|(at, _)| self.slot_of(*at))
            .collect();
        slots.sort_unstable();
        slots.dedup();
        let cut = !self.in_state.is_empty();
        // Of a frame held cut, the tokens of the fields of each constructor.
        let mut cuts: Vec<(PatId, ExprId)> = Vec::new();
        let start = self.start_pattern(params);
        let empty = self.empty_kids();
        let mut branches = vec![(start, empty)];
        if cut {
            let extra = match self.start_needs_no_byte() {
                true => vec![self.no_byte_pat()],
                false => Vec::new(),
            };
            let start = self.start_pattern_with(params, &extra);
            let held = self.start_field_tokens()?;
            cuts.push((start, held));
        }
        for at in 0..self.numbers.len() {
            let ctor = format!("Await{}", at + 1);
            let stop = stops
                .iter()
                .find(|(number, _)| *number == at)
                .map(|(_, stop)| stop.clone());
            let Some(stop) = stop else {
                let pat = self.tree.pat_ctor(&ctor, &[]);
                let empty = self.empty_kids();
                branches.push((pat, empty));
                if cut {
                    let fields = [self.no_byte_pat()];
                    let pat = self.tree.pat_ctor(&ctor, &fields);
                    let mut binders = Vec::new();
                    self.no_byte_tokens(&mut binders);
                    let held = self.tree.tuple_type(&binders);
                    cuts.push((pat, self.tree.block(&[], Some(held))));
                }
                continue;
            };
            let mut fields: Vec<(Symbol, PatId)> = stop
                .fields
                .iter()
                .map(|field| (field.field, self.tree.pat_name(field.field)))
                .collect();
            if cut {
                let mut all: Vec<(Symbol, PatId)> = stop
                    .fields
                    .iter()
                    .map(|field| (field.field, self.tree.pat_name(field.field)))
                    .collect();
                if stop.unseen && stop.child.is_none() {
                    all.extend(self.kinded_pats(at, &["fk"]));
                }
                if self.needs_no_byte(&stop) {
                    all.insert(0, self.no_byte_pat());
                }
                let pat =
                    self.tree
                        .pat_ctor_with(&ctor, &all, &erased_fields(self.tree, at, &stop));
                let held = self.stop_field_tokens(at, &stop)?;
                cuts.push((pat, held));
            }
            let Some(machine) = stop.child else {
                if stop.unseen {
                    fields.extend(self.kinded_pats(at, &["fk"]));
                }
                let pat =
                    self.tree
                        .pat_ctor_with(&ctor, &fields, &erased_fields(self.tree, at, &stop));
                // The mail of the stop's kind is the driver's: it holds the
                // request (`lang.md` 4.11). Where the code does not show the
                // kind, it is the one the state keeps.
                let held = match stop.unseen {
                    true => {
                        let mut arms = Vec::new();
                        for (kind, _) in self.ops.clone() {
                            let held = self.frame_tokens(&stop, &slots, Some(&kind))?;
                            let pat = self.tree.pat_ctor(&kind, &[]);
                            arms.push((pat, self.tree.block(&[], Some(held))));
                        }
                        let kind = self.tree.name(&format!("fk#{at}"));
                        self.tree.matching(kind, &arms)
                    }
                    false => {
                        // A stop that holds its mail lends no mail of the
                        // slots: each is empty there, its kind's too.
                        let kind = self.kind_at(at)?;
                        let lent = (!self.in_state.contains(&at)).then_some(kind.as_str());
                        self.frame_tokens(&stop, &slots, lent)?
                    }
                };
                let stmts = self.frame_addresses_in_kids();
                branches.push((pat, self.tree.block(&stmts, Some(held))));
                continue;
            };
            if !stop.args_defined {
                let field = self.tree.sym(&format!("fa#{at}"));
                let args = self.tree.sym(&format!("a#{at}"));
                fields.push((field, self.tree.pat_name(args)));
            }
            let field = self.tree.sym(&format!("fs#{at}"));
            let state = self.tree.sym(&format!("s#{at}"));
            fields.push((field, self.tree.pat_name(state)));
            let field = self.tree.sym(&format!("fw#{at}"));
            let asked = self.tree.sym(&format!("w#{at}"));
            fields.push((field, self.tree.pat_name(asked)));
            let pat = self
                .tree
                .pat_ctor_with(&ctor, &fields, &erased_fields(self.tree, at, &stop));
            let reach = self.field_reach(&stop)?;
            let mut stmts = self.frame_addresses_in_kids();
            // The child's arguments that no field keeps are their term.
            if stop.args_defined
                && let Some(term) = self.child_args_term(&stop, &reach)
            {
                let ty = self.child_args_type(machine, &reach);
                let ty = self.tree.marked(Mark::Zero, ty);
                let pat = self.tree.pat_named(&format!("a#{at}"));
                stmts.push(self.tree.let_stmt(pat, Some(ty), term, None));
            }
            let held = self.slot_tokens(machine, &reach, at, &slots, &stop)?;
            branches.push((pat, self.tree.block(&stmts, Some(held))));
        }
        // The state taken apart by a `match`, as each branch of the frame is:
        // a fact of all of them is read branch by branch (`lang.md` 4.8).
        let frame = self.tree.name("frame#");
        let matched = self.tree.matching(frame, &branches);
        // What it holds of the cell of its state: the access to the frame
        // whole, or, where a stop's mail lies in its constructor, the frame
        // cut, each field but that mail and the shell, which keeps the tag
        // the step reads (`lang.md` 2.10). The tokens of the fields come
        // first, so that the cut that leaves the shell is found.
        let held = match cut {
            true => {
                let frame = self.tree.name("frame#");
                let fields = self.tree.matching(frame, &cuts);
                let place = self.state_frame_place();
                let frame = self.tree.name("frame#");
                let content = self.init_of(frame);
                let shell = self.tree.path(&["std", "memory", "Shell"]);
                let list = [self.tree.arg(None, place), self.tree.arg(None, content)];
                let shell = self.tree.call(shell, &list);
                [
                    self.tree.binder("fields", fields),
                    self.tree.binder("frame", shell),
                ]
                .to_vec()
            }
            false => {
                let place = self.state_frame_place();
                let frame = self.tree.name("frame#");
                let content = self.init_of(frame);
                let access = self.tree.path(&["std", "memory", "Access"]);
                let list = [self.tree.arg(None, place), self.tree.arg(None, content)];
                let access = self.tree.call(access, &list);
                vec![self.tree.binder("frame", access)]
            }
        };
        // The shell of the cell of the state, which the cut of the record
        // `State(frame, held)` leaves: its only field in the program is the
        // frame.
        let held = {
            let mut held = held;
            let base = self.tree.name(FRAME_AT);
            let state = self.tree.field(base, "state");
            let place = self.tree.expr(Expr::AddressOf(state));
            let whole = self.tree.name("state");
            let content = self.init_of(whole);
            let shell = self.tree.path(&["std", "memory", "Shell"]);
            let list = [self.tree.arg(None, place), self.tree.arg(None, content)];
            let shell = self.tree.call(shell, &list);
            held.push(self.tree.binder("state", shell));
            held
        };
        let state_name = self.tree.name("state");
        let frame_pat = self.tree.pat_named("frame#");
        let held_pat = self.tree.pat_named("held#");
        let whole = self
            .tree
            .pat_ctor("State", &[(frame_sym, frame_pat), (held_sym, held_pat)]);
        if !cut {
            // Where no stop holds its mail, the cell of the state whole,
            // outside the `match` on the state: the step finds it before it
            // knows the state, and reads the state whole (`lang.md` 2.10).
            let cell = {
                let base = self.tree.name(FRAME_AT);
                let state = self.tree.field(base, "state");
                let place = self.tree.expr(Expr::AddressOf(state));
                let value = self.tree.name("state");
                let content = self.init_of(value);
                let access = self.tree.path(&["std", "memory", "Access"]);
                let list = [self.tree.arg(None, place), self.tree.arg(None, content)];
                self.tree.call(access, &list)
            };
            let slots = self.slots_of_frame();
            let kids = self.tree.block(&[slots], Some(matched));
            let kids = self.tree.matching(state_name, &[(whole, kids)]);
            let whole = [
                self.tree.binder("cell", cell),
                self.tree.binder("slots", kids),
            ];
            let tuple = self.tree.tuple_type(&whole);
            let body = self.tree.block(&[], Some(tuple));
            return Ok(self.tree.function(&binders, Some(result), Some(body)));
        }
        let cell = self.tree.tuple_type(&held);
        let whole_ty = [
            self.tree.binder("cell", cell),
            self.tree.binder("slots", matched),
        ];
        let tuple = self.tree.tuple_type(&whole_ty);
        let slots = self.slots_of_frame();
        let inner = self.tree.block(&[slots], Some(tuple));
        let outer = self.tree.matching(state_name, &[(whole, inner)]);
        let body = self.tree.block(&[], Some(outer));
        Ok(self.tree.function(&binders, Some(result), Some(body)))
    }

    /// `fr#.state.frame.pointer`: the cell of the frame of the state.
    fn state_frame_place(&mut self) -> ExprId {
        let base = self.tree.name(FRAME_AT);
        let state = self.tree.field(base, "state");
        let frame = self.tree.field(state, "frame");
        self.tree.expr(Expr::AddressOf(frame))
    }

    /// `.Initialized(value)`.
    fn init_of(&mut self, value: ExprId) -> ExprId {
        let init = self.tree.ctor("Initialized");
        let arg = self.tree.arg(None, value);
        self.tree.call(init, &[arg])
    }

    /// `std.memory.Access(fr#.state.frame.<field>.pointer, .Initialized(<field>))`:
    /// the access to a field of the constructor of the frame a branch
    /// names, at the value the branch binds it to (`lang.md` 2.10).
    fn frame_field_access(&mut self, field: Symbol) -> ExprId {
        self.frame_field_access_at(field, None)
    }

    /// The same, at the type `ty` of the field, written `T = ty`: a field
    /// whose type names another is at the values the branch binds there,
    /// not at the some-type of its cell (`lang.md` 2.10).
    fn frame_field_access_at(&mut self, field: Symbol, ty: Option<ExprId>) -> ExprId {
        let base = self.tree.name(FRAME_AT);
        let state = self.tree.field(base, "state");
        let frame = self.tree.field(state, "frame");
        let ident = Ident::new(field, self.tree.span);
        let place = self.tree.expr(Expr::Path {
            base: frame,
            field: ident,
        });
        let address = self.tree.expr(Expr::AddressOf(place));
        let value = self.tree.name_of(field);
        let content = self.init_of(value);
        let access = self.tree.path(&["std", "memory", "Access"]);
        let mut list = vec![self.tree.arg(None, address), self.tree.arg(None, content)];
        if let Some(ty) = ty {
            list.push(self.tree.arg(Some("T"), ty));
        }
        self.tree.call(access, &list)
    }

    /// Whether a type, under `depth` binders, names other locals and each
    /// of them erased: none of `held`, the levels held in the program or as
    /// tokens. A field of that type is at the values the branch binds; one
    /// that names a value held in the program is at the some-type of its
    /// cell, and its read packs what it names (`lang.md` 2.10).
    fn names_erased_only(&self, ty: TermId, depth: u32, held: &BTreeSet<u32>) -> Elab<'r, bool> {
        let named = free_levels(self.ctx.cx(), ty, depth)?;
        Ok(!named.is_empty() && named.is_disjoint(held))
    }

    /// The label of the token numbered `at` of the fields of a frame held
    /// cut, `k#0`, ...: a name of its own, so that it hides no field a later
    /// type of the tuple names.
    fn cut_label(&self, at: usize) -> Symbol {
        self.tree.sym(&format!("k#{at}"))
    }

    /// `(z# = z#)`, the byte the cut asks for, bound by its name.
    fn no_byte_pat(&mut self) -> (Symbol, PatId) {
        let name = self.tree.sym(NO_BYTE);
        (name, self.tree.pat_name(name))
    }

    /// The access to the byte [`NO_BYTE`].
    fn no_byte_tokens(&mut self, binders: &mut Vec<Binder>) {
        let name = self.tree.sym(NO_BYTE);
        let access = self.frame_field_access(name);
        let label = self.cut_label(binders.len());
        binders.push(self.tree.binder_of(label, access));
    }

    /// The tokens of the fields of the constructor of a stop where the
    /// frame is held cut: the access to each field in the program, at what
    /// the state keeps there, then each token the state keeps, which comes
    /// out at the cut as itself (`lang.md` 2.10). The mail of the stop is
    /// not among them: the driver holds it.
    fn stop_field_tokens(&mut self, at: usize, stop: &Stop) -> Elab<'r, ExprId> {
        let mut binders = Vec::new();
        if self.needs_no_byte(stop) {
            self.no_byte_tokens(&mut binders);
        }
        let typed = self.field_binders(Some(at), stop, false)?;
        let held: BTreeSet<u32> = stop
            .fields
            .iter()
            .filter(|field| matches!(field.how, How::Kept(Held::Once | Held::Many | Held::Token)))
            .map(|field| field.level)
            .collect();
        for field in &stop.fields {
            if let How::Kept(Held::Once | Held::Many) = field.how {
                let ty = match self.names_erased_only(field.ty, field.level, &held)? {
                    true => typed
                        .iter()
                        .find(|binder| binder.name.sym == field.field)
                        .map(|binder| binder.ty),
                    false => None,
                };
                let access = self.frame_field_access_at(field.field, ty);
                binders.push(self.tree.binder_of(self.cut_label(binders.len()), access));
            }
        }
        if stop.unseen && stop.child.is_none() {
            let name = self.tree.sym(&format!("fk#{at}"));
            let access = self.frame_field_access(name);
            binders.push(self.tree.binder_of(self.cut_label(binders.len()), access));
        }
        for field in &stop.fields {
            if field.how != How::Kept(Held::Token) {
                continue;
            }
            let Some(binder) = typed.iter().find(|binder| binder.name.sym == field.field) else {
                return Err(ElabError::Core(CoreError::BadId));
            };
            binders.push(
                self.tree
                    .binder_of(self.cut_label(binders.len()), binder.ty),
            );
        }
        let tuple = self.tree.tuple_type(&binders);
        Ok(self.tree.block(&[], Some(tuple)))
    }

    /// The same of `.Start`: the access to each parameter held in the
    /// program, then each parameter that is a token.
    fn start_field_tokens(&mut self) -> Elab<'r, ExprId> {
        let mut binders = Vec::new();
        if self.start_needs_no_byte() {
            self.no_byte_tokens(&mut binders);
        }
        let params = self.params.clone();
        let typed = self.start_binders()?;
        let held: BTreeSet<u32> = (0..params.len())
            .filter(|index| self.param_runs(*index) || self.param_is_token(*index))
            .filter_map(|index| self.param_levels.get(index).copied())
            .collect();
        for (index, param) in params.iter().enumerate() {
            if self.param_runs(index) {
                let level = self.param_levels.get(index).copied();
                let local = level.and_then(|level| {
                    self.seen
                        .values()
                        .find_map(|seen| seen.locals.get(&level))
                        .map(|local| (level, local.ty))
                });
                let erased_only = match local {
                    Some((level, ty)) => self.names_erased_only(ty, level, &held)?,
                    None => false,
                };
                let ty = match erased_only {
                    true => typed
                        .iter()
                        .find(|binder| binder.name.sym == *param)
                        .map(|binder| binder.ty),
                    false => None,
                };
                let access = self.frame_field_access_at(*param, ty);
                binders.push(self.tree.binder_of(self.cut_label(binders.len()), access));
            }
        }
        for (index, param) in params.iter().enumerate() {
            if self.param_runs(index) || !self.param_is_token(index) {
                continue;
            }
            let Some(binder) = typed.iter().find(|binder| binder.name.sym == *param) else {
                return Err(ElabError::Core(CoreError::BadId));
            };
            binders.push(
                self.tree
                    .binder_of(self.cut_label(binders.len()), binder.ty),
            );
        }
        let tuple = self.tree.tuple_type(&binders);
        Ok(self.tree.block(&[], Some(tuple)))
    }

    /// Whether the parameter numbered `index` is held as a token, as the
    /// plain function saw it at any `await`.
    fn param_is_token(&self, index: usize) -> bool {
        let Some(level) = self.param_levels.get(index) else {
            return false;
        };
        self.seen
            .values()
            .find_map(|seen| seen.locals.get(level))
            .is_some_and(|local| local.held == Held::Token)
    }

    /// The tuple type of the tokens the task holds of its slots while the
    /// child of the `await` numbered `at` runs: the shell of the record, the
    /// empty access to each other slot, the shells of the slot and of the
    /// child's frame at their full types, the access to the child's result,
    /// and what the child holds of its frame, its state among it.
    fn slot_tokens(
        &mut self,
        machine: (TermId, u32),
        reach: &Rc<BTreeMap<u32, Reach>>,
        at: usize,
        slots: &[usize],
        stop: &Stop,
    ) -> Elab<'r, ExprId> {
        let address = |tree: &mut Gen, path: &[&str]| -> ExprId {
            let mut base = tree.name(SLOTS);
            for step in path {
                base = tree.field(base, step);
            }
            tree.expr(Expr::AddressOf(base))
        };
        // `former(address, content, T = ty)`, the type given where it is.
        let token =
            |tree: &mut Gen, former: &str, address: ExprId, content: ExprId, ty: Option<ExprId>| {
                let head = tree.path(&["std", "memory", former]);
                let mut list = vec![tree.arg(None, address), tree.arg(None, content)];
                if let Some(ty) = ty {
                    list.push(tree.arg(Some("T"), ty));
                }
                tree.call(head, &list)
            };
        let own = self.slot_of(at);
        let slot = format!("c#{own}");
        let mut binders = Vec::new();
        // The shell of the record of slots.
        let at_name = self.tree.name(SLOTS);
        let uninit = self.tree.ctor("Uninitialized");
        let ty = token(self.tree, "Shell", at_name, uninit, None);
        binders.push(self.tree.binder("record", ty));
        // Each other slot, empty.
        for other in slots {
            if *other == own {
                continue;
            }
            let name = format!("c#{other}");
            let place = address(self.tree, &[&name]);
            let uninit = self.tree.ctor("Uninitialized");
            let ty = token(self.tree, "Access", place, uninit, None);
            binders.push(self.tree.binder(&name, ty));
        }
        // The shell of the slot, at the child's arguments.
        let slot_ty = {
            let f = self.core_of(machine.0, machine.1, reach.clone());
            let former = self.tree.path(&["std", "driver", "Slot"]);
            let args = self.tree.name(&format!("a#{at}"));
            let list = [self.tree.arg(None, f), self.tree.arg(None, args)];
            self.tree.call(former, &list)
        };
        let place = address(self.tree, &[&slot]);
        let uninit = self.tree.ctor("Uninitialized");
        let ty = token(self.tree, "Shell", place, uninit, Some(slot_ty));
        binders.push(self.tree.binder("slot", ty));
        // The shell of the child's frame.
        let frame_ty = {
            let state = self.child_part(machine, reach, "State", &format!("a#{at}"));
            let slots = self.child_part(machine, reach, "Slots", &format!("a#{at}"));
            let former = self.tree.path(&["std", "driver", "Frame"]);
            let list = [self.tree.arg(None, state), self.tree.arg(None, slots)];
            self.tree.call(former, &list)
        };
        let place = address(self.tree, &[&slot, "frame"]);
        let uninit = self.tree.ctor("Uninitialized");
        let ty = token(self.tree, "Shell", place, uninit, Some(frame_ty));
        binders.push(self.tree.binder("frame", ty));
        // Its result, empty.
        let output = self.child_part(machine, reach, "Output", &format!("a#{at}"));
        let place = address(self.tree, &[&slot, "result"]);
        let uninit = self.tree.ctor("Uninitialized");
        let ty = token(self.tree, "Access", place, uninit, Some(output));
        binders.push(self.tree.binder("result", ty));
        // What the child holds of its own frame, its state among it, as
        // `std.driver.Own` states it (`lang.md` 4.11).
        let kids = {
            let f = self.core_of(machine.0, machine.1, reach.clone());
            let kids = self.tree.field(f, "SlotAccess");
            let args = self.tree.name(&format!("a#{at}"));
            let place = address(self.tree, &[&slot, "frame"]);
            let state = self.tree.name(&format!("s#{at}"));
            let list = [
                self.tree.arg(None, args),
                self.tree.arg(None, place),
                self.tree.arg(None, state),
            ];
            self.tree.call(kids, &list)
        };
        binders.push(self.tree.binder("kids", kids));
        // `ka#k: Equal(F.Awaiting(a#k, at#.c#j.frame.pointer, s#k), .Some(value = w#k))`:
        // what the child waits on in its slot is what the state keeps.
        let asks = {
            let asks = self.child_asks(machine, reach, at);
            let asked = self.tree.name(&format!("w#{at}"));
            let some = self.tree.ctor("Some");
            let arg = self.tree.arg(Some("value"), asked);
            let some = self.tree.call(some, &[arg]);
            let eq = self.tree.name("Equal");
            let list = [self.tree.arg(None, asks), self.tree.arg(None, some)];
            self.tree.call(eq, &list)
        };
        binders.push(self.tree.binder(&format!("ka#{at}"), asks));
        binders.extend(self.frame_binders(stop)?);
        binders.extend(self.mail_binders(None));
        Ok(self.tree.tuple_type(&binders))
    }

    /// The access to each mail of the record of slots, empty: no request of
    /// the task lies there, but in the mail `asking`, which the driver
    /// holds, where the task waits on a request of that kind.
    fn mail_binders(&mut self, asking: Option<&str>) -> Vec<Binder> {
        let mut binders = Vec::new();
        for kind in self.mails.clone() {
            if asking == Some(kind.as_str()) {
                continue;
            }
            let name = mail_field(&kind);
            let ty = self.cell_access(&name, None);
            binders.push(self.tree.binder(&name, ty));
        }
        binders
    }

    /// The tuple type of the tokens the task holds of its slots at a stop
    /// that awaits no future, or where a part runs: the shell of the record,
    /// each slot empty, the access to each cell of the frame, and each mail
    /// empty but the one of the kind `asking`.
    fn frame_tokens(
        &mut self,
        stop: &Stop,
        slots: &[usize],
        asking: Option<&str>,
    ) -> Elab<'r, ExprId> {
        let mut binders = Vec::new();
        let at_name = self.tree.name(self.slots_name);
        let uninit = self.tree.ctor("Uninitialized");
        let shell = self.tree.path(&["std", "memory", "Shell"]);
        let list = [self.tree.arg(None, at_name), self.tree.arg(None, uninit)];
        let ty = self.tree.call(shell, &list);
        binders.push(self.tree.binder("record", ty));
        for slot in slots {
            let name = format!("c#{slot}");
            let ty = self.cell_access(&name, None);
            binders.push(self.tree.binder(&name, ty));
        }
        binders.extend(self.frame_binders(stop)?);
        binders.extend(self.mail_binders(asking));
        // A record of slots with no field is held whole, as before the first
        // stop: nothing cuts it. One whose mail the driver holds is cut.
        let lent = asking.is_some_and(|kind| self.mails.contains(kind));
        if binders.len() == 1 && !lent {
            let at_name = self.tree.name(self.slots_name);
            return Ok(self.empty_access(at_name));
        }
        Ok(self.tree.tuple_type(&binders))
    }

    /// `std.memory.Access(at, .Uninitialized)`.
    fn empty_access(&mut self, at: ExprId) -> ExprId {
        let access = self.tree.path(&["std", "memory", "Access"]);
        let uninit = self.tree.ctor("Uninitialized");
        let list = [self.tree.arg(None, at), self.tree.arg(None, uninit)];
        self.tree.call(access, &list)
    }

    /// `std.driver.stated(at = at#.slots.<field>.pointer);` for the first field
    /// of the record of slots whose access the stop holds, where it has one:
    /// a stop that writes no mail there cuts the record so, as `name#Kids`
    /// holds it cut.
    fn slots_stated(&mut self, stop: &Stop) -> Option<StmtId> {
        let mut slots: Vec<usize> = self.slots.values().copied().collect();
        slots.sort_unstable();
        let held = (0..self.frame_cells.len()).find(|k| !self.frame_cell_given(stop, *k));
        let field = match (slots.first(), self.mails.first(), held) {
            (Some(slot), _, _) => format!("c#{slot}"),
            (None, Some(kind), _) => mail_field(kind),
            (None, None, Some(k)) => format!("l#{k}"),
            (None, None, None) => return None,
        };
        let stated = self.tree.path(&["std", "driver", "stated"]);
        let base = self.tree.name("at#");
        let slots = self.tree.field(base, "slots");
        let place = self.tree.field(slots, &field);
        let address = self.tree.expr(Expr::AddressOf(place));
        let arg = self.tree.arg(Some("at"), address);
        let call = self.tree.call(stated, &[arg]);
        Some(self.tree.expr_stmt(call))
    }

    /// `la#k = at#.l#k.pointer;` for each cell of the frame: the name a fact
    /// `SlotAccess` keeps reads its address by.
    fn frame_addresses_in_kids(&mut self) -> Vec<StmtId> {
        let mut stmts = Vec::new();
        for k in 0..self.frame_cells.len() {
            let at = self.tree.name(self.slots_name);
            let place = self.tree.field(at, &format!("l#{k}"));
            let address = self.tree.expr(Expr::AddressOf(place));
            let pat = self.tree.pat_named(&format!("la#{k}"));
            stmts.push(self.tree.let_stmt(pat, None, address, None));
        }
        stmts
    }

    /// The access to each cell of the frame at a stop: at what the state
    /// keeps of it, or empty where the stop keeps none, and the facts the
    /// stop keeps of the cells (`lang.md` 4.11).
    fn frame_binders(&mut self, stop: &Stop) -> Elab<'r, Vec<Binder>> {
        let mut binders = Vec::new();
        for k in 0..self.frame_cells.len() {
            let kept = stop.fields.iter().find(|field| field.how == How::Frame(k));
            if self.frame_cell_given(stop, k) {
                continue;
            }
            let name = format!("l#{k}");
            let ty = self.cell_access(&name, kept.map(|field| field.field));
            binders.push(self.tree.binder(&name, ty));
        }
        if !stop.kids_facts.is_empty() {
            let reach = self.kids_reach(stop)?;
            for fact in &stop.kids_facts {
                let ty = self.core_of(fact.ty, fact.level, reach.clone());
                binders.push(self.tree.binder_of(fact.field, ty));
            }
        }
        Ok(binders)
    }

    /// Whether the access to the cell `k` of the frame is not held at the
    /// stop, as one given to a task it spawned: the stop keeps nothing of the
    /// cell, and the cell is none of the tokens the stop holds.
    fn frame_cell_given(&self, stop: &Stop, k: usize) -> bool {
        let kept = stop.fields.iter().any(|field| field.how == How::Frame(k));
        let elsewhere = stop.seen.frames.iter().any(|(level, place)| {
            place.held == CellHeld::Other && self.frame_of(&stop.seen, *level) == Some(k)
        });
        !kept && elsewhere
    }

    /// `std.memory.Access(at#.name.pointer, .Initialized(value))`, or `.Uninitialized` with no
    /// value.
    fn cell_access(&mut self, name: &str, value: Option<Symbol>) -> ExprId {
        let at_name = self.tree.name(self.slots_name);
        let place = self.tree.field(at_name, name);
        let place = self.tree.expr(Expr::AddressOf(place));
        let content = match value {
            Some(value) => {
                let init = self.tree.ctor("Initialized");
                let value = self.tree.name_of(value);
                let arg = self.tree.arg(None, value);
                self.tree.call(init, &[arg])
            }
            None => self.tree.ctor("Uninitialized"),
        };
        let access = self.tree.path(&["std", "memory", "Access"]);
        let list = [self.tree.arg(None, place), self.tree.arg(None, content)];
        self.tree.call(access, &list)
    }

    /// `name#Frame(arguments#)`, or `name#Frame` where the frame is not typed
    /// by the arguments.
    fn frame_at(&mut self, names: &PartNames) -> ExprId {
        if !self.by_args {
            return self.keyed(names.frame, Vec::new(), false);
        }
        let args = self.tree.name("args#");
        let arg = self.tree.arg(None, args);
        let found = self.keys_in_args();
        self.keyed(names.frame, vec![arg], found)
    }

    /// `name#Children(arguments)`: the record of the slots, at those arguments.
    fn children_at(&mut self, names: &PartNames, args: &str) -> ExprId {
        let args = self.tree.name(args);
        let arg = self.tree.arg(None, args);
        let found = self.keys_in_args();
        self.keyed(names.children, vec![arg], found)
    }

    /// `{ std.memory.Access(at#, .Uninitialized) }`: what a task holds of slots that
    /// no child is in, the access to the empty record.
    fn empty_kids(&mut self) -> ExprId {
        let access = self.tree.path(&["std", "memory", "Access"]);
        let at = self.tree.name(SLOTS);
        let uninit = self.tree.ctor("Uninitialized");
        let list = [self.tree.arg(None, at), self.tree.arg(None, uninit)];
        let call = self.tree.call(access, &list);
        self.tree.block(&[], Some(call))
    }

    /// The program's definition: `std.driver.Machine` and the record of the
    /// parts.
    fn record(&mut self, names: &PartNames) -> Elab<'r, (ExprId, ExprId)> {
        let ty = self.tree.path(&["std", "driver", "Machine"]);
        let (start, step) = match self.keys.is_empty() {
            true => (
                self.tree.name_of(names.start),
                self.tree.name_of(names.step),
            ),
            false => (self.keyed_start(names), self.keyed_step(names)),
        };
        let args_ty = self.args_at(names);
        let state = self.family(names, Family::State);
        let output = self.family(names, Family::Output);
        let slots = self.family(names, Family::Slots);
        let access = self.family(names, Family::SlotAccess);
        let awaiting = self.family(names, Family::Awaiting);
        let ctor = self.tree.ctor("Machine");
        let args = [
            // The fields that run first, then the rest in the order of the
            // type (`lang.md` 2.3).
            self.tree.arg(Some("start"), start),
            self.tree.arg(Some("step"), step),
            self.tree.arg(Some("Arguments"), args_ty),
            self.tree.arg(Some("Output"), output),
            self.tree.arg(Some("State"), state),
            self.tree.arg(Some("Slots"), slots),
            self.tree.arg(Some("Awaiting"), awaiting),
            self.tree.arg(Some("SlotAccess"), access),
        ];
        let value = self.tree.call(ctor, &args);
        if self.keys.is_empty() {
            return Ok((ty, value));
        }
        // A function of the keys that the checker runs, as a generic type
        // is a function of its parameters: each instance is a machine, a
        // record of lambdas over keys only, so a value form, and a call of it
        // stands for that value form, in a type too (`lang.md` 1.3, 2.5,
        // 2.15).
        let keys = self.key_binders(false)?;
        let computed = self.tree.expr(Expr::Const(ty));
        let function_ty = self.tree.function(&keys, Some(computed), None);
        let keys = self.key_binders(false)?;
        let ty = self.tree.path(&["std", "driver", "Machine"]);
        let ty = self.tree.expr(Expr::Const(ty));
        let body = self.tree.block(&[], Some(value));
        let function = self.tree.function(&keys, Some(ty), Some(body));
        Ok((function_ty, function))
    }

    /// The field `start` of the record at the keys: `function (arguments, at,
    /// cell, empty) { name#start(args# = args, fr# = at, K = K, cell = cell,
    /// empty = empty) }`.
    fn keyed_start(&mut self, names: &PartNames) -> ExprId {
        let args = self.tree.name("arguments");
        let at = self.tree.name("at");
        let cell = self.tree.name("cell");
        let empty = self.tree.name("empty");
        let mut list = vec![
            self.tree.arg(Some("args#"), args),
            self.tree.arg(Some(FRAME_AT), at),
            self.tree.arg(Some("cell"), cell),
            self.tree.arg(Some("empty"), empty),
        ];
        // The keys come first of the entries a call may leave out.
        list.splice(2..2, self.key_entries());
        let head = self.tree.name_of(names.start);
        let call = self.tree.call(head, &list);
        self.keyed_lambda(&["arguments", "at"], &["cell", "empty"], call)
    }

    /// The record at the keys: each `constant` key by its bare name, then each
    /// type and each `constant` key of a type of class `ghost` `K = K`.
    fn record_at(&mut self, record: Symbol) -> ExprId {
        let src = self.tree.src;
        let keys = self.keys.clone();
        let mut named: Vec<&Binder> = Vec::new();
        let mut erased: Vec<&Binder> = Vec::new();
        for (key, zero) in keys.iter().zip(&self.keys_erased) {
            match crate::function::read_prefix(src, key.ty).key.is_some() && !zero {
                true => named.push(key),
                false => erased.push(key),
            }
        }
        let mut list = Vec::with_capacity(keys.len());
        for key in named {
            let value = self.tree.name_of(key.name.sym);
            list.push(Arg { name: None, value });
        }
        for key in erased {
            let value = self.tree.name_of(key.name.sym);
            list.push(Arg {
                name: Some(key.name),
                value,
            });
        }
        let head = self.tree.name_of(record);
        match list.is_empty() {
            true => head,
            false => self.tree.call(head, &list),
        }
    }

    /// `K = K` for each key.
    fn key_entries(&mut self) -> Vec<Arg> {
        self.keys
            .clone()
            .iter()
            .map(|key| Arg {
                name: Some(key.name),
                value: self.tree.name_of(key.name.sym),
            })
            .collect()
    }

    /// The field `step` of the record at the keys: a function of the
    /// binders of the field that calls `name#step` at the keys. The thread,
    /// the trace and the tokens are found.
    fn keyed_step(&mut self, names: &PartNames) -> ExprId {
        let mut list = Vec::new();
        for (binder, value) in [("at#", "at"), ("out#", "out"), (GOT, "got")] {
            let value = self.tree.name(value);
            list.push(self.tree.arg(Some(binder), value));
        }
        for (binder, value) in [("args#", "arguments"), (STATE, "state"), ("own#", "own")] {
            let value = self.tree.name(value);
            list.push(self.tree.arg(Some(binder), value));
        }
        // The keys come first of the entries a call may leave out, before
        // `arguments#`.
        list.splice(3..3, self.key_entries());
        let head = self.tree.name_of(names.step);
        let call = self.tree.call(head, &list);
        let named = [
            "arguments",
            "state",
            "own",
            "thread",
            "done",
            "host",
            "root",
        ];
        self.keyed_lambda(&["at", "out", "got"], &named, call)
    }

    /// `function (params, name = name, ...) { body }`: the binders a call
    /// gives in the program by position, then the ones it leaves out, which
    /// a lambda binds by name (`lang.md` 2.5).
    fn keyed_lambda(&mut self, params: &[&str], named: &[&str], body: ExprId) -> ExprId {
        let mut list: Vec<(Option<&str>, PatId)> = Vec::new();
        for param in params {
            list.push((None, self.tree.pat_named(param)));
        }
        for param in named {
            list.push((Some(*param), self.tree.pat_named(param)));
        }
        let params = list;
        let body = self.tree.block(&[], Some(body));
        self.tree.lambda(&params, body)
    }
}

/// The type of a term an `Expr::Core` stands for, where it stands, as the
/// passes over the core type it (`lang.md` 1.3). The kernel types it again.
///
/// # Cost
///
/// One [`lus_core::check::typing::type_of`] of the term.
///
/// # Called by
///
/// `crate::expr::infer`.
pub fn type_of_core<'r>(
    ctx: &mut Ctx<'_, 'r>,
    term: TermId,
    value: &Value<'r>,
) -> Elab<'r, Value<'r>> {
    let _ = value;
    let mut locals = ctx.scope_locals();
    let (cx, levels) = ctx.core_mut();
    Ok(lus_core::check::typing::type_of(
        cx,
        levels,
        &mut locals,
        term,
    )?)
}
