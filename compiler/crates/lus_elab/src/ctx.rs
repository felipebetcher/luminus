//! The context of the elaborator: the session, the core, the
//! locals, the metavariables and the side tables the core does not have.
//!
//! Everything the elaborator needs goes through [`Ctx`]. It owns the `Cx` of
//! `lus_core`, so evaluation, quoting and conversion all read one store, and
//! it keeps the map from an `Origin` back to the place in the source that an
//! error points at.

use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use lus_core::check::typing::Locals;
use lus_core::class::{Class4, Locals as ClassLocals};
use lus_core::eval::{Cx, SavedDefs, close_body, eval, force};
use lus_core::level::{LevelGraph, LevelMark};
use lus_core::meta::{MetaMark, MetaMode, MetaScope, ScopeId};
use lus_core::print::PrintScope;
use lus_core::quote::{QuoteMode, quote, quote_onto};
use lus_core::region::Region;
use lus_core::value::{Closure, Elim, Env, Lazy, Spine, UnfoldHead, Value};
use lus_diag::span::{Loc, Span};
use lus_syntax::ast::{Arg, Ast, Binder as AstBinder, Expr, ExprId, FunctionData, FunctionId};
use lus_syntax::ast::{Pat, PatId, Range, Stmt, StmtId, TypeDefId};
use lus_syntax::intern::Symbol;
use lus_term::error::CoreError;
use lus_term::ids::{CtorId, GlobalId, Lvl, Mark, Origin, TypeConId};
use lus_term::ids::{IdMap, LevelId, MetaId, Name, TelescopeId, TermId};
use lus_term::library::Known;
use lus_term::signature::{GlobalDecl, GlobalKind, SignatureMark};
use lus_term::store::StoreMark;
use lus_term::term::{Binder, FixKind, PiClass, SortClass, Term, Unfold, Written};

use crate::equal_types::Settle;
use crate::error::{CastFailure, Elab, ElabError};
use crate::holes::{Asked, AskedBy, Binders, Decide, FoundHole, Stages};
use crate::hypotheses::{Anonymous, Hypothesis, ScopeRead};
use crate::items::ItemRef;
use crate::measure_search::Search;
use crate::session::{ModuleId, Session};
use crate::unify::{EndError, HoleSolver, Mismatch, Unifier, UnifyAt, UnifyError};

/// What the end of a definition failed with, as the elaborator reports it.
fn end_error<'r>(ended: Result<(), EndError<'r>>) -> Elab<'r, ()> {
    match ended {
        Ok(()) => Ok(()),
        Err(EndError::Mismatch(mismatch)) => Err(ElabError::Mismatch(mismatch)),
        Err(EndError::Unsolved(meta)) => Err(ElabError::Unsolved(meta)),
        Err(EndError::Core(error)) => Err(ElabError::Core(error)),
    }
}

/// Whether a hole failed at a limit of the compiler, which is reported as it
/// is and not as the mismatch of the cast that asked for it.
fn hole_is_a_limit(hole: &FoundHole) -> bool {
    hole.error
        .as_ref()
        .is_some_and(|error| crate::holes::is_a_limit(error.code))
}

/// A level no context holds. A value that is moved onto the binders of a
/// metavariable and mentions a local that is no argument of it lands here, and
/// quoting it says `BadId`. Only a `Defined` local is no argument, and the
/// environment already holds its value, so nothing reaches this.
const OUT_OF_SCOPE: Lvl = Lvl(u32::MAX);

/// How many calls the checking of one definition applies before it is cut
/// short (LUS9002): a limit of the compiler, not of the language.
const WORK_OF_A_DEFINITION: u64 = 10_000_000;

/// How many holes deep a hole is decided for the hole that needs its fact,
/// before the rest is left for the end of the definition.
const HOLES_IN_A_ROW: u32 = 64;

/// How many contexts the printer of errors keeps written: the one a
/// statement stands in, and the few that a name hidden or a binder more
/// makes of it.
const PRINT_SCOPES: usize = 8;

/// Where a term stands: inside a type, or where the program runs.
/// The mode is recorded for metavariables and later resource checking.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Position {
    /// The value is there when the program runs.
    Runtime,
    /// Inside a type, inside the argument of an erased binder, or inside the
    /// measure of a fuel.
    Erased,
}

/// Why a term stands in an erased position, as an error about a call that
/// stands in code only says it (rule 6 of `lang.md` 1.3).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ErasedAs {
    /// Inside a type.
    Type,
    /// The value of a binding written `ghost`.
    Binding,
    /// An argument for a binder held at `ghost`.
    Argument,
    /// An argument for a key, which the checker computes (`lang.md` 2.15).
    Key,
}

impl ErasedAs {
    /// Where the term stands, as a message writes it.
    ///
    /// # Cost
    ///
    /// Constant: it picks one of four fixed strings.
    pub fn text(self) -> &'static str {
        match self {
            ErasedAs::Type => "a type",
            ErasedAs::Binding => "a binding written `ghost`",
            ErasedAs::Argument => "an argument for a binder held at `ghost`",
            ErasedAs::Key => "the argument of a key",
        }
    }
}

impl Position {
    /// The mode a metavariable made in this position takes.
    ///
    /// # Cost
    ///
    /// Constant: it maps one variant to another.
    pub fn mode(self) -> MetaMode {
        match self {
            Position::Runtime => MetaMode::Runtime,
            Position::Erased => MetaMode::Erased,
        }
    }
}

/// What the self name of a function stands for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum SelfFunction {
    /// The top-level definition being defined: the name is that global
    /// for a top-level definition.
    Definition(GlobalId),
    /// A local function: the name is the variable at the local's own level,
    /// which is what a `Fix` binds (`fix.rs`).
    Local,
    /// The `type` being defined, which `Self` and its label stand for: the
    /// name is that global, as for a top-level definition. A `type` that
    /// takes names of its scope as parameters gives them first, from the
    /// level of the first, how many there are, so the name is the global
    /// applied to those parameters (`lang.md` 2.4).
    Type(GlobalId, Lvl, u32),
}

/// What a name in scope is bound to.
#[derive(Clone, Debug)]
pub enum LocalKind<'r> {
    /// A parameter or a pattern variable: a rigid variable.
    Bound,
    /// `x = e;`: a transparent binding, whose value the environment holds.
    Defined(Value<'r>),
    /// The self name of the enclosing function.
    SelfFunction(SelfFunction),
    /// The name of the enclosing `loop`, which is only legal as the callee of
    /// a call (`lang.md` 2.14). Loop elaboration creates one. Its data is
    /// the largest of any kind and few locals have it, so it is shared: it
    /// takes eight bytes in every local, and a copy of a scope copies a
    /// count.
    SelfLoop(Rc<SelfLoopData<'r>>),
    /// A name a block binds to a module, or to a name of a module, which the
    /// resolver reads and no term holds (`lang.md` 2.9).
    FromModule(FromModule),
}

/// What a name a block binds from a module stands for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FromModule {
    /// A module, `array_list = std.array_list;`.
    Module(ModuleId),
    /// A global of a module, `(push) = std.array_list;`.
    Global(GlobalId),
}

/// What a call of the name of a `loop` needs to know about that loop
/// (`lang.md` 2.14): the state it gives new values to, and how the next turn
/// gets its fuel.
#[derive(Clone, Debug)]
pub struct SelfLoopData<'r> {
    /// Whether a `loop` made it, or a `function` with the fuel the checker
    /// makes. The marks of loop state are placeholders, so an argument of such a call stands
    /// where the program runs (`lang.md` 1.2).
    pub kind: FixKind,
    /// The state binders, which a call gives new values for.
    pub state: TelescopeId,
    /// `below` of `Accessible(below) = fuel;`, which a call applies to get the fuel
    /// of the next turn. A recursion with no fuel has none, and owes nothing.
    pub below: Option<Lvl>,
    /// The search for the measure of the fuel, by its place among the
    /// searches of the definition, when the checker was asked for the
    /// measure (`lang.md` 2.14). Every call owes a decrease of it.
    pub search: Option<u32>,
    /// The type of the fuel binder, under the binders of the `Fix`, as the
    /// telescope holds it. It is an `Accessible`, whose third parameter is the
    /// measure the next turn has to go below.
    pub fuel: Option<TermId>,
    /// The state as the turn found it, a variable for each state binder.
    pub entry: Vec<Value<'r>>,
    /// The name a forward declaration gave a labelled function, which
    /// stands for it inside its own cycle as the label does (`lang.md` 2.2).
    pub forward: Option<Symbol>,
}

impl<'r> LocalKind<'r> {
    /// True when the local is a binder of the term being built, so that it
    /// takes a de Bruijn level and a place in the environment.
    ///
    /// # Cost
    ///
    /// Constant: it looks at the kind of the local and at most compares one
    /// [`SelfFunction`].
    pub fn binds(&self) -> bool {
        match self {
            LocalKind::Bound | LocalKind::Defined(_) => true,
            LocalKind::SelfFunction(what) => *what == SelfFunction::Local,
            // The name of a loop is the `Fix` itself, which its body stands
            // under, as the self name of a local function is.
            LocalKind::SelfLoop(_) => true,
            LocalKind::FromModule(_) => false,
        }
    }
}

/// Where the value of one field of an opened record is (`lang.md` 2.10).
#[derive(Clone, Debug)]
pub enum OpenedField {
    /// Nothing of this field was rebound: its value is `Proj(v, i)`.
    Original,
    /// A rebind put the value of this field in that local.
    Rebound(Lvl),
    /// Something inside this field was rebound.
    Nested(Opened),
}

/// A local of record or tuple type whose fields were taken apart by a rebind
/// (`lang.md` 2.10). It is scoped like the locals: what a branch or a loop
/// body rebinds is gone at its end.
#[derive(Clone, Debug)]
pub struct Opened {
    /// The local whose fields these are.
    pub local: Lvl,
    /// What each field holds now, in field order.
    pub fields: Vec<OpenedField>,
}

/// A local that a change made, where its new value is not bound yet
/// (`lang.md` 2.7).
#[derive(Clone, Debug)]
pub struct Stale {
    /// The local that changed, by its level.
    pub local: Lvl,
    /// How long the new value stays unbound.
    pub kind: StaleKind,
    /// What the refusal of a read of it says is not built.
    pub why: &'static str,
}

/// How long the new value of a change stays unbound.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StaleKind {
    /// Until the end of the statement: a block inside an expression changed
    /// it, and the statement binds the change after it.
    Statement,
    /// Until the end of the `match`: a branch changed it, and the branches
    /// after it do not run on the same path.
    Branch,
    /// Until the end of that block: a branch changed it, and the source
    /// names it by no name the block can look for.
    Block(ExprId),
}

/// An expression bound in front of its statement, and how a use of it
/// reads the local that holds it (`lang.md` 2.7 and 2.12).
#[derive(Clone, Debug)]
pub enum InFront<'r> {
    /// A hoisted operator: its value is the local, and whether the statement
    /// it was bound in front of is erased.
    Operator(Lvl, bool),
    /// A block, a `match` or a `loop` elaborated in front of its statement:
    /// its value is the first field of the local, of this type.
    Block(Lvl, Value<'r>),
    /// Any other part of a statement: a call that is no term, a read
    /// through an address, a part read before a block that changes it, an
    /// `_` of a written type. Its value is the local, of this type.
    Part(Lvl, Value<'r>),
    /// A `match` or a `loop` elaborated in front of its statement as it is
    /// where it stands: the elaboration is kept, and this is its term, of
    /// this type (`lang.md` 2.7).
    Made(TermId, Value<'r>),
}

/// How much of each kind of work a run did: counts, so that one program
/// gives one answer on every machine, and a change to the checker is read
/// as fewer of something.
#[derive(Clone, Copy, Debug, Default)]
pub struct Counts {
    /// Statements elaborated, each time one is.
    pub statements: u64,
    /// Moves written in front of a statement (`lang.md` 4.6).
    pub moves: u64,
    /// Walks of a `match` in front of its statement (`lang.md` 2.7).
    pub walks: u64,
    /// Of those, the ones kept as the elaboration of the `match`.
    pub walks_kept: u64,
    /// Requests for a token asked of the tokens in scope (`lang.md` 4.6).
    pub requests: u64,
    /// Candidates a request was compared with.
    pub candidates: u64,
    /// Goals asked where a statement stands (`lang.md` 3.1).
    pub asks: u64,
    /// Of those, the ones answered from an earlier ask of the same goal in
    /// the same scope.
    pub asks_remembered: u64,
    /// Scopes read for a hole or a goal: the hypotheses gathered.
    pub sites: u64,
}

/// The decision of the holes left at the end of a definition, each try
/// counted.
struct AtEnd<'a, 'b, 'r>(&'a mut Decide<'b, 'r>);

impl<'r> HoleSolver<'r> for AtEnd<'_, '_, 'r> {
    fn solve(
        &mut self,
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        meta: MetaId,
    ) -> Result<bool, lus_term::error::CoreError> {
        lus_core::eval::Decisions::one(&cx.decisions().holes_at_end);
        self.0.solve(cx, levels, meta)
    }
}

/// One name in scope.
///
/// # Invariants
///
/// `pushed` is the number of the push of the local in the run and no two locals
/// have the same: [`Ctx`] counts pushes and a copy of a scope keeps the
/// numbers, so a cache keyed by it names one local. `env_before` is the
/// environment as it was before this local, which is what leaving the scope
/// puts back. `level` is the level the local binds when [`LocalKind::binds`] is
/// The copies of the shared bodies of rows of `match`es: for each row, the
/// outermost `Let` of each copy and how many `Let`s are its names
/// (`lang.md` 2.6).
pub(crate) type Joins = Vec<(Vec<TermId>, u32)>;

/// true, and the depth it was pushed at otherwise.
#[derive(Clone, Debug)]
pub struct Local<'r> {
    /// The name as the source wrote it, or `None` for a binding the checker
    /// made, which no name reaches.
    pub sym: Option<Symbol>,
    /// The name, for printing.
    pub name: Name,
    /// Its de Bruijn level. A local that binds nothing carries the depth it
    /// was pushed at, which nothing reads.
    pub level: Lvl,
    /// Its type.
    pub ty: Value<'r>,
    /// Its mark as the source wrote it, or `None` when inference supplies it.
    pub mark: Option<Mark>,
    /// What it is bound to.
    pub kind: LocalKind<'r>,
    /// Where a local with no name comes from, when it holds a fact a hole
    /// reads (`lang.md` 3.1). A binding the checker made for itself has none.
    pub anonymous: Option<Anonymous>,
    /// True for a parameter that is a key (`lang.md` 2.15): closed, though
    /// it is a variable.
    pub key: bool,
    /// A binder its function's type calls through, held at `linear` or
    /// `free`: a function value whose calls are terms, which every call of
    /// the function gives what may stand in a type (rule 6 of `lang.md`
    /// 1.3). Evaluation reads it as it reads a key.
    pub known: bool,
    /// For a local of type `constant T` (`lang.md` 2.15), a constant, which a
    /// write gives a new value in the checker: its value as written, before
    /// a literal where a type names it is the list of its full cells
    /// (2.10). `.pointer` of it is the address of that value. Few locals are
    /// constants, so the value sits in the region and the local holds a
    /// reference to it.
    pub constant: Option<lus_core::region::Ref<'r, Value<'r>>>,
    /// True for a variable of the program: a binder held at `linear` or `free` and
    /// no key (`lang.md` 2.15). Evaluation is told of each, since a function
    /// value stuck on one is not closed (rule 6 of `lang.md` 1.3).
    pub in_program: bool,
    /// True for a name the program has in hand (`lang.md` 2.10): a
    /// variable of the program, or a key held at `linear` or `free`, which is held
    /// in the program though it is closed.
    pub in_hand: bool,
    /// True for a value held `tracked`: a token, which the search of
    /// `lang.md` 4.6 finds by its type. One with no name says where it came
    /// from by its `anonymous` origin, or by its name, which is then the
    /// call that gave it.
    pub tracked: bool,
    /// True for a value held at `linear`, or at a class that is not known: when
    /// it is a record, a `tracked` field of it is a token (`lang.md` 2.10).
    pub once: bool,
    /// The environment as it was before this local. Leaving a scope puts it
    /// back, which costs one pointer copy.
    env_before: Env<'r>,
    /// Which local of the run this is: each one that comes into scope takes
    /// the next number, and a copy of a scope keeps the numbers.
    pushed: u64,
    /// Its node in the tree of scopes, when it binds: a meta made after it
    /// refers to the scope through the node of the innermost binder.
    scope: Option<ScopeId>,
    /// The tokens the search of `lang.md` 4.6 found under this local, once
    /// it read them. It goes where the local goes: a copy of the scope made
    /// before the read does not have it, so going back to that copy forgets
    /// it.
    kept: crate::tokens::Kept<'r>,
    /// Where the source wrote the type of a parameter of the function whose
    /// body this is. A token the checker takes and gives back under the
    /// same name stands there still.
    pub written_at: Option<Origin>,
    /// True for a local bound in an erased position: one a write there may
    /// change (`lang.md` 2.7). It is read where the local is pushed.
    pub bound_erased: bool,
    /// True for a binding of the source or of the checker that the core
    /// binds too. Its value moved into it, even where the value is a path,
    /// so a token of that value is found under this name and not under the
    /// path (`lang.md` 2.7 and 4.6).
    pub moved_in: bool,
    /// True for a token the checker took and gave back under the name the
    /// source wrote for it (`lang.md` 4.6): the name reaches it, and no write
    /// of the program made it, so a block does not carry it out as a local
    /// it changed (2.7).
    pub given_back: bool,
}

impl<'r> Local<'r> {
    /// Which local of the run this is: no two have the same number.
    pub fn pushed(&self) -> u64 {
        self.pushed
    }
}

/// How a binder holds its value where it comes into scope.
#[derive(Clone, Copy, Default)]
struct Holding {
    /// It is a variable of the program.
    in_program: bool,
    /// It is a token.
    tracked: bool,
    /// It is used once and is no token.
    once: bool,
}

/// Everything about where a term stands: the names in scope, the environment
/// their values are read in, the depth, what a `match` branch taught, and
/// whether the program runs there.
///
/// It is what a value the checker comes back to needs, because by then the
/// scope it was written in is gone.
///
/// # Invariants
///
/// The fields are one moment of [`Ctx`] taken together: `env` holds one value
/// for each local of `locals` that binds, so `env.len()` is `depth`, and `defs`
/// is the stack of local definitions in force then. `opened` positions are
/// counts of `locals` and never pass `locals.len()`. Putting it back
/// ([`Ctx::enter_scope`]) restores all of them or none.
#[derive(Clone)]
pub struct Scope<'r> {
    locals: Vec<Local<'r>>,
    opened: Vec<(usize, Opened)>,
    env: Env<'r>,
    depth: Lvl,
    defs: SavedDefs<'r>,
    position: Position,
    erased_as: ErasedAs,
    /// Where each token of the scope that was used went (`lang.md` 4.6).
    uses: Vec<TokenUse>,
}

/// One use of a token in scope, or of a value that holds tokens: the path
/// that was used and where it went (`lang.md` 4.6). The search offers no
/// path that one of these covers, and LUS4018 says where the token went.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TokenUse {
    /// The local the path starts at.
    pub root: Lvl,
    /// The fields of the path, by number, from the local inwards.
    pub fields: Vec<u32>,
    /// Where the use stands.
    pub at: Loc,
    /// What took it, when a call or a constructor did.
    pub by: Option<By>,
}

/// What took a token: the name a message gives it, and whether the use
/// gives the token back at its address, as a read, a write and a move of
/// the checker do (`lang.md` 2.10 and 4.6). Such a use is not where the
/// token went.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct By {
    /// The name a message gives what took the token.
    pub text: String,
    /// Whether the token comes back at its address.
    pub back: bool,
}

impl std::fmt::Display for By {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.text)
    }
}

impl TokenUse {
    /// Whether this use leaves nothing of that path: it used the path, a
    /// value that holds it, or a part of it.
    ///
    /// # Cost
    ///
    /// Linear in the shorter of the two paths: one comparison per field.
    pub fn covers(&self, root: Lvl, fields: &[u32]) -> bool {
        self.root == root
            && self
                .fields
                .iter()
                .zip(fields)
                .all(|(used, asked)| used == asked)
    }
}

/// A `constant e` of the definition being elaborated (`lang.md` 2.15). The
/// checker runs `e` once the holes of the definition are decided, and the
/// unknown that stands for it meanwhile is solved with the value form.
#[derive(Clone)]
pub struct ConstSite<'r> {
    /// The scope `e` stands in.
    pub scope: Scope<'r>,
    /// Where the `constant` is written.
    pub loc: Loc,
    /// The origin of `e`, which the rule of closed computations skips.
    pub inner: Origin,
    /// The term of `e`.
    pub term: TermId,
    /// The unknown that stands for the value, applied to the binders in
    /// scope.
    pub stands_for: Value<'r>,
    /// The node of the core that stands for the value until the checker has
    /// run the term: it is then written as `Const(e, v)`, or as `e` when the
    /// term is stuck at a key.
    pub node: TermId,
    /// The type of `e`.
    pub ty: Value<'r>,
    /// What wrote the computation.
    pub kind: ConstKind,
}

/// What asks the checker to compute a term (`lang.md` 2.15).
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum ConstKind {
    /// `constant e`.
    Written,
    /// A call of a function the checker runs, which writes no `constant`.
    Call,
    /// The value of a binding of type `constant T`, named so, that is no value
    /// form as it is written: the checker computes it as it computes a
    /// `constant`, and it is closed or LUS2030.
    Binding(String),
}

/// An argument given to a key at a call (`lang.md` 2.15): it has to be
/// closed.
#[derive(Clone)]
pub struct KeySite<'r> {
    /// The scope of the call.
    pub scope: Scope<'r>,
    /// Where the call is written.
    pub loc: Loc,
    /// The name of the key.
    pub name: String,
    /// The value given, as an unknown the call solved.
    pub value: Value<'r>,
    /// The node of the core that stands where the argument goes: `Const(e,
    /// e)` until the checker has run the argument, and then `Const(e, v)`,
    /// or `e` alone when `e` is a key form or stuck at a key. `None` where
    /// the argument is erased or is a value form as written.
    pub node: Option<TermId>,
    /// The type of the key at the call.
    pub ty: Value<'r>,
}

/// A problem that waits on unknowns (`compiler.md` 3.3). It is tried again
/// at the first point the checker settles what waits after one of
/// `blockers` is solved, and it may wait again then on what is still open.
/// Where the statement it waits on ends, or the definition, it takes its
/// default. One mechanism for every such problem, as Agda wakes a
/// constraint on the solution of a meta and Lean runs its postponed problems
/// at `synthesizeSyntheticMVars`.
#[derive(Clone)]
pub struct Waiting<'r> {
    /// The unknowns, as values, whose solution wakes the problem.
    pub blockers: Vec<Value<'r>>,
    /// The block whose statement the problem waits on, and how many of its
    /// statements were left from that one, that one included: its default
    /// is taken where the next statement of that block starts, or the block
    /// ends. `None` waits until the definition ends.
    pub statement: Option<(ExprId, usize)>,
    /// Where the problem stands, for its error.
    pub origin: Origin,
    /// The problem.
    pub problem: Waiter<'r>,
}

/// What a problem that waits does when it is woken, and its default.
#[derive(Clone)]
pub enum Waiter<'r> {
    /// An erased field of a record mended whole that the shell would keep,
    /// where the content asked held an unknown (`lang.md` 2.10): the
    /// statement after the mend may fix it. Woken, it is what was fixed;
    /// where nothing fixed it, it is `kept`, the field of the shell.
    Kept {
        /// The unknown that stands for the field.
        field: Value<'r>,
        /// The field of the content of the shell.
        kept: Value<'r>,
    },
    /// A lambda checked while the type of its binders was not known, asked
    /// of LUS2046 again once that type is solved (`lang.md` 2.12). Where
    /// nothing solves it, it says nothing.
    Spelling(crate::numbers::WaitingLambda<'r>),
}

/// What a point that settles the problems that wait ends ([`Ctx::settle_waiting`]).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Ending {
    /// Nothing: only a problem one of whose blockers is solved is tried.
    Nothing,
    /// The statements of the block that stand before the point where that
    /// many of them are left.
    Statement(ExprId, usize),
    /// The block.
    Block(ExprId),
    /// The definition: every problem left takes its default.
    Definition,
    /// A question that an unknown left open: every problem takes its
    /// default, as Lean takes its default instances where elaboration is
    /// stuck, and the question is asked again.
    Stuck,
}

/// The tokens of the scope below `start` that a body took, by their root
/// and their steps, in the order it first took them ([`Ctx::collect_kept`]).
#[derive(Clone)]
pub struct KeptTaken {
    pub start: Lvl,
    pub taken: Vec<(Lvl, Vec<u32>)>,
}

/// A cast of `lang.md` 3.4 that waits for an unknown to be solved.
///
/// The two types are the same former at arguments that differ, and one of them
/// is not fixed yet. The other arguments of the call may still fix it, so the
/// value is an unknown from here on and the checker looks again once they are
/// checked. Solving that unknown puts the value, or the cast around it, into
/// every place the value went, so nothing has to be found in a term again.
#[derive(Clone)]
pub struct DeferredCast<'r> {
    /// The scope the value stands in. The cast is worked out at the end of the
    /// definition too, where that scope is gone, so it is kept here: the term
    /// a cast wraps, the family it builds and the equation it owes all stand
    /// under those binders and under what a `match` branch taught there.
    pub scope: Scope<'r>,
    /// Where the value stands, which is where its error points.
    pub origin: Origin,
    /// The term as it was inferred, which is the one a cast would wrap.
    pub term: TermId,
    /// The unknown that stands for the value meanwhile, applied to the binders
    /// in scope. Only the value or its cast solves it
    /// ([`Ctx::fresh_put_off_meta`]).
    pub stands_for: Value<'r>,
    /// The type the value has.
    pub found: Value<'r>,
    /// The type its place asks for.
    pub expected: Value<'r>,
    /// The mismatch it reports when no cast can be made, which is also the
    /// one an equation the checker cannot prove reports.
    pub mismatch: Box<Mismatch<'r>>,
    /// The equation that waits on the two types, when unification left one.
    /// A cast takes it back, and the two are one answer and not two.
    pub waiting: Option<u32>,
    /// The metavariables of the binders the value was given to, made equal
    /// to it once it is in, as the types after each binder name it.
    pub named: Vec<NamedBy<'r>>,
}

/// The metavariable of a binder given an array whose cast is put off
/// (`lang.md` 3.4). The types after the binder read the array as the list
/// of the contents of its cells (2.10), and the term holds the array as it
/// is written, so the two are made equal only once the value is in.
#[derive(Clone)]
pub struct NamedBy<'r> {
    /// The metavariable of the binder.
    pub meta: Value<'r>,
    /// The type of the binder at the call.
    pub ty: Value<'r>,
    /// Where the argument is written.
    pub origin: Origin,
}

/// A decimal literal whose integer type is an unknown where it stands: an
/// unknown stands for it until the end of the definition, where the type
/// the rest of the definition fixed types it (`lang.md` 2.3, 2.11).
#[derive(Clone)]
pub struct DeferredLiteral<'r> {
    /// The scope the literal stands in.
    pub scope: Scope<'r>,
    /// The literal.
    pub expr: lus_syntax::ast::ExprId,
    /// Its digits.
    pub digits: lus_syntax::intern::Symbol,
    /// Whether `-` is written before them.
    pub negative: bool,
    /// The type its place asks for.
    pub expected: Value<'r>,
    /// The unknown that stands for it meanwhile, applied to the binders in
    /// scope. Only the literal solves it ([`Ctx::fresh_put_off_meta`]).
    pub stands_for: Value<'r>,
    /// Whether it stands where nothing runs: there a type that nothing
    /// fixed is `Natural`, or `Integer` for a negative literal, at the end
    /// of the definition (`lang.md` 2.11).
    pub erased: bool,
}

/// An argument given to a binder of type `c Type`, whose class is checked
/// once the holes of the definition are decided (`lang.md` 1.3).
#[derive(Clone)]
pub struct ClassCheck<'r> {
    /// Where the argument stands.
    pub loc: Loc,
    /// The argument, under the variables of `types`. It may still hold an
    /// unknown when it is noted.
    pub arg: TermId,
    /// The class the binder asks for.
    pub sort: SortClass,
    /// The types of the variables in scope there, by level.
    pub types: Vec<Value<'r>>,
    /// Their names, for the message.
    pub names: Vec<Name>,
    /// The binder written `linear` whose type at a call this is, when the check
    /// is of that type and not of an argument (`lang.md` 1.2).
    pub marked: Option<String>,
}

/// Where a `_` of the source was written and what was in scope there.
///
/// # Invariants
///
/// `locals`, `defs`, `depth` and `env` are the scope of the `_` as it stood
/// there, and `env` holds one value for each of the `depth` binders in scope.
/// `binders` lists the levels the metavariable is a function of, so
/// `binders.len()` is `arity`. A site is read once and is not changed after:
/// the decision runs at the end of the definition, when the scope is gone.
pub struct HoleSite<'r> {
    /// The metavariable the hole made. A goal asked where its statement
    /// stands made none (`lang.md` 3.1, "When").
    pub meta: Option<MetaId>,
    /// The place the hole is written at.
    pub origin: Origin,
    /// Every local in scope there, the outermost first.
    pub locals: Vec<Local<'r>>,
    /// The local definitions that were in force.
    pub defs: SavedDefs<'r>,
    /// How many binders were in scope there.
    pub depth: Lvl,
    /// How many binders the metavariable is a function of, which is the depth
    /// its goal and its hypotheses stand at.
    pub arity: Lvl,
    /// One value for each binder in scope: the binder of the metavariable it
    /// became, and a variable no index reaches for one it did not.
    pub env: Env<'r>,
    /// The level of each binder of the metavariable, in order.
    pub binders: Vec<Lvl>,
    /// What a `match` branch says a binder of the metavariable is
    /// (`lang.md` 2.6), by the level that binder takes in the goal. The goal
    /// stands under the binders of the metavariable, so the refinements have
    /// to be read there and not where they were made.
    pub defs_at: Vec<(Lvl, Value<'r>)>,
    /// What a hole of a goal form may read (`lang.md` 3.1). It is gathered
    /// here, because this is the one place where the scope of the `_` stands:
    /// the decision runs at the end of the definition, when it is gone.
    pub hypotheses: Vec<Hypothesis<'r>>,
    /// What asked for the hole, when the program did not write the `_`
    /// itself (`lang.md` section 8).
    pub asked_by: Option<AskedBy>,
    /// One sentence for each limit that kept the scope from being read
    /// whole, which the error of an undecided hole carries.
    pub limits: Vec<String>,
    /// Where each token of the scope that was used went by then
    /// (`lang.md` 4.6).
    pub uses: Vec<TokenUse>,
    /// Which read of the scope the hypotheses come from, and which of the
    /// facts the checker states of a token the goal read. Two sites with
    /// the same one hold the same hypotheses, term for term.
    pub read: Option<(u64, [bool; 2])>,
    /// Whether that read stands whatever is solved later: no local it
    /// read, no definition in force and no name in force holds an unknown.
    pub settled: bool,
}

/// The type of a local written as the binder at one place, with the counts
/// of changed solutions and of rewrites when it holds an unknown (see
/// `Ctx::binder_types`).
type BinderType = (usize, TermId, Option<(u64, u64)>);

/// What deciding a hole reads besides its site (see [`Ctx::hole_stamp`]).
type HoleStamp = (usize, u64, u64, u32);

/// Everything the read of a scope is read from (see [`Ctx::site_here`]),
/// but the store and the solutions, which [`KeptRead`] stamps apart. Two
/// reads at one stamp, with the store standing as it was and the solutions
/// the read could see as they were, read the same scope.
#[derive(Clone, PartialEq, Eq)]
struct ReadStamp {
    /// The place of the site, which the terms of the read carry.
    origin: Origin,
    /// The levels the metavariable of the site is a function of.
    binders: Vec<Lvl>,
    depth: Lvl,
    /// How many locals are in scope, and the push of the innermost one,
    /// which says which locals they are.
    locals: usize,
    last: Option<u64>,
    /// How many times a local or an opened record was changed in place.
    edits: u64,
    uses: Vec<TokenUse>,
    stood_for: Vec<Lvl>,
    /// The innermost local definition in force.
    def: Option<lus_core::eval::DefStamp>,
}

/// The last read of a scope, with what it was read from.
struct KeptRead<'r> {
    stamp: ReadStamp,
    /// The store once the read was made: a rewind or an overwrite that
    /// leaves it standing changed no node the read holds or read.
    store: lus_term::store::StoreStamp,
    /// How many times a solution had changed when it was read, where what
    /// it read holds an unknown; `None` where it holds none, and no later
    /// solution changes what it read.
    changes: Option<u64>,
    /// The number of the read.
    id: u64,
    read: Rc<ScopeRead<'r>>,
    /// What the branches of a `match` define each binder of the site to be.
    defs_at: Vec<(Lvl, Value<'r>)>,
}

/// What `lus_elab` knows about one constructor that the core does not
/// (`lang.md` 2.9).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CtorInfo {
    /// Its name, as a name of the source.
    pub sym: Symbol,
    /// The constructor.
    pub ctor: CtorId,
    /// True when the constructor is exported.
    pub is_pub: bool,
}

/// What `lus_elab` knows about one inductive type that the core does not: who
/// defines it, whether it is exported, and its constructors by name.
#[derive(Clone, Debug)]
pub struct TypeInfo {
    /// The module that defines the type.
    pub module: ModuleId,
    /// True when the item of the type is `public`.
    pub is_pub: bool,
    /// Its constructors, in declaration order.
    pub ctors: Vec<CtorInfo>,
}

/// The top-level definition being elaborated.
#[derive(Clone, Copy, Debug)]
pub struct Definition {
    /// The item it defines.
    pub item: ItemRef,
    /// Its name as the source wrote it.
    pub sym: Symbol,
    /// Its name, for printing.
    pub name: Name,
    /// Where the name is written, which is where an error of the definition
    /// that has no place of its own points.
    pub loc: Loc,
    /// The global it defines, once there is one. A definition with no declared
    /// type has none until its value gives it one.
    pub global: Option<GlobalId>,
}

/// The kind of a node of a tree. Each kind numbers its nodes apart, so each
/// has its own table of origins.
#[derive(Clone, Copy, Debug)]
enum NodeKind {
    Expr,
    Pat,
    Stmt,
}

/// The tables of origins of one tree, one for each kind of node.
type NodeTables = [Vec<Origin>; 3];

impl NodeKind {
    /// The table of this kind among those of a tree.
    fn table(self, tables: &NodeTables) -> &Vec<Origin> {
        let [exprs, pats, stmts] = tables;
        match self {
            NodeKind::Expr => exprs,
            NodeKind::Pat => pats,
            NodeKind::Stmt => stmts,
        }
    }

    /// [`NodeKind::table`], to write.
    fn table_mut(self, tables: &mut NodeTables) -> &mut Vec<Origin> {
        let [exprs, pats, stmts] = tables;
        match self {
            NodeKind::Expr => exprs,
            NodeKind::Pat => pats,
            NodeKind::Stmt => stmts,
        }
    }
}

/// The key of a node of a tree: the tree ([`Ctx::tree_key`]), the kind of
/// node and its index.
type NodeKey = (u32, NodeKind, u32);

/// The origin made for each node, one table for each tree and kind of node,
/// at the index of the node. The indexes of a tree are dense, so a lookup is
/// one hash of the tree and one index. [`Origin::CHECKER`], which no place in
/// the source has, stands for a node given none yet.
#[derive(Default)]
struct NodeOrigins(IdMap<u32, NodeTables>);

impl NodeOrigins {
    fn get(&self, (tree, kind, index): NodeKey) -> Option<Origin> {
        let tables = self.0.get(&tree)?;
        let found = *kind.table(tables).get(index as usize)?;
        (!found.is_checker()).then_some(found)
    }

    fn insert(&mut self, (tree, kind, index): NodeKey, origin: Origin) {
        let table = kind.table_mut(self.0.entry(tree).or_default());
        let at = index as usize;
        if table.len() <= at {
            table.resize(at + 1, Origin::CHECKER);
        }
        if let Some(slot) = table.get_mut(at) {
            *slot = origin;
        }
    }

    fn remove(&mut self, (tree, kind, index): NodeKey) {
        let slot = self
            .0
            .get_mut(&tree)
            .and_then(|tables| kind.table_mut(tables).get_mut(index as usize));
        if let Some(slot) = slot {
            *slot = Origin::CHECKER;
        }
    }
}

/// Where one `Origin` points: the place in the source, and the definition that
/// was being elaborated, which is what a universe cycle names (LUS2006). A
/// site made for a node of a tree holds the node's key, which a rewind that
/// drops the site drops from `origin_of` too.
#[derive(Clone, Copy, Debug)]
struct OriginSite {
    loc: Loc,
    definition: Option<u32>,
    key: Option<NodeKey>,
}

/// The sites of the holes a decision may still read: those of the statement
/// being elaborated. A site is numbered in the whole run, and every method
/// takes and gives that number. The sites of the statements before were
/// decided with them and are gone with their regions; `before` counts them,
/// and no number below it is ever asked for.
#[derive(Clone, Copy)]
pub struct HoleSites<'a, 'r> {
    before: usize,
    live: &'a [HoleSite<'r>],
}

impl<'a, 'r> HoleSites<'a, 'r> {
    /// The sites `live`, the first of them numbered `before`.
    pub(crate) fn new(before: usize, live: &'a [HoleSite<'r>]) -> HoleSites<'a, 'r> {
        HoleSites { before, live }
    }

    /// No site, for a decision that reads none.
    pub(crate) fn none() -> HoleSites<'a, 'r> {
        HoleSites::new(0, &[])
    }

    /// How many sites the run has made.
    pub fn len(&self) -> usize {
        self.before + self.live.len()
    }

    /// True when the run has made no site.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The site numbered `at`, while its statement is elaborated.
    pub fn get(&self, at: usize) -> Option<&'a HoleSite<'r>> {
        debug_assert!(at >= self.before, "site {at} is of a statement before");
        self.live.get(at - self.before)
    }

    /// The sites from the one numbered `first` on, each with its number.
    ///
    /// # Cost
    ///
    /// Constant to make; each site is one step of the iterator.
    pub fn since(self, first: usize) -> impl DoubleEndedIterator<Item = (usize, &'a HoleSite<'r>)> {
        debug_assert!(
            first >= self.before,
            "site {first} is of a statement before"
        );
        let live = self.live.get(first - self.before..).unwrap_or(&[]);
        HoleSites::new(first, live).iter()
    }

    /// The sites of the statement, each with its number, in the order they
    /// were made.
    ///
    /// # Cost
    ///
    /// Constant to make; each site is one step of the iterator.
    pub fn iter(self) -> impl DoubleEndedIterator<Item = (usize, &'a HoleSite<'r>)> {
        let before = self.before;
        self.live
            .iter()
            .enumerate()
            .map(move |(at, site)| (before + at, site))
    }
}

/// A renaming from the context into the binders of a metavariable: which
/// levels it keeps, and an environment that moves a value onto them.
pub(crate) struct Abstraction<'r> {
    /// The levels the metavariable is a function of, in order.
    pub(crate) levels: Vec<Lvl>,
    /// One value for each binder of the context: the new variable for a level
    /// that is kept, and [`OUT_OF_SCOPE`] for one that is not.
    pub(crate) env: Env<'r>,
}

impl<'r> HoleSite<'r> {
    /// Lets go of what the site copied of its scope, once the hole is
    /// decided for good: the locals, the definitions, the environment, the
    /// hypotheses and the uses. What says where the hole is and which
    /// unknown it is stays.
    ///
    /// # Cost
    ///
    /// Drops what the site holds; nothing is copied.
    ///
    /// # Called by
    ///
    /// [`Ctx::begin_definition`], [`Ctx::decide_in_place`].
    fn forget_scope(&mut self) {
        self.locals = Vec::new();
        self.defs = SavedDefs::default();
        self.env = Env::empty();
        self.defs_at = Vec::new();
        self.hypotheses = Vec::new();
        self.limits = Vec::new();
        self.uses = Vec::new();
    }
}

/// One change of the locals, kept so that a checkpoint is taken back by
/// undoing the changes made since it, and not by a copy of every local:
/// a statement takes a checkpoint, and a copy would cost the whole scope
/// at each one.
enum LocalsUndo<'r> {
    /// A local was pushed.
    Pushed,
    /// The locals from `at` on were dropped, and are these.
    Removed { at: usize, locals: Vec<Local<'r>> },
    /// The local at `at` was changed in place, and was this.
    Changed { at: usize, local: Box<Local<'r>> },
    /// Every local was replaced, and these were the locals.
    Replaced(Vec<Local<'r>>),
}

/// The names of locals moved under the binders of a hole, by the local, its
/// place among the binders and the binders before it, in the order they
/// were moved, so that going back drops those moved since.
#[derive(Default)]
pub(crate) struct MovedNames<'r> {
    list: Vec<((Lvl, u64, usize, u64), Value<'r>)>,
    index: IdMap<(Lvl, u64, usize, u64), usize>,
}

impl<'r> MovedNames<'r> {
    /// How many are kept.
    pub(crate) fn len(&self) -> usize {
        self.list.len()
    }

    /// The name moved with this key, when it was.
    pub(crate) fn get(&self, key: &(Lvl, u64, usize, u64)) -> Option<&Value<'r>> {
        let at = *self.index.get(key)?;
        self.list.get(at).map(|(_, value)| value)
    }

    /// Keeps a name moved with this key.
    pub(crate) fn insert(&mut self, key: (Lvl, u64, usize, u64), value: Value<'r>) {
        self.index.insert(key, self.list.len());
        self.list.push((key, value));
    }

    /// Drops those moved after the first `count`.
    fn truncate(&mut self, len: usize) {
        for (key, _) in self.list.drain(len.min(self.list.len())..) {
            self.index.remove(&key);
        }
    }
}

/// A point in the elaboration that the context can be taken back to with
/// [`Ctx::rewind`], so that a definition can be elaborated again from there
/// as if the first attempt had not happened.
///
/// Every store a definition writes into is here: what only grows as a length
/// to cut back to, and what a definition also changes in place as a copy or
/// as a log of the old values. Every id made after the checkpoint (a term, a
/// metavariable, a level, an origin, a hole, a global) is gone after the
/// rewind and is handed out again, so nothing made after it may be kept past
/// the rewind.
///
/// # Invariants
///
/// A field that is a count is the length of an append-only table of [`Ctx`] at
/// the checkpoint, and the rewind cuts the table back to it; a field that is a
/// copy holds a table that a definition also changes in place. The locals are
/// neither: `locals_log` is the length of the log of their changes, and the
/// rewind undoes the changes past it ([`LocalsUndo`]). Every id made after the
/// checkpoint (a term, a metavariable, a level, an origin, a hole, a global)
/// is handed out again after the rewind, so nothing made after it may be kept
/// past it. The count of local definitions and the names the run made are not
/// part of it and stay.
pub struct Checkpoint<'r> {
    /// How many names were moved under the binders of a hole: one moved
    /// later may name a term made later.
    moved_names: usize,
    module: ModuleId,
    statement: u32,
    store: StoreMark,
    signature: SignatureMark,
    metas: MetaMark,
    levels: LevelMark,
    /// How many values of types of binders the decision of holes had kept.
    binder_types: u64,
    /// The equations that wait are dropped when they are solved and changed
    /// when a cast holds them, so they are kept whole. A definition starts
    /// with none, so the copy is of one definition's equations at most.
    unifier: Unifier<'r>,
    /// What a rebind opened, the environment, the local definitions and
    /// the position. The locals are not in it: `locals_log` takes them back.
    scope: Scope<'r>,
    /// How many changes of the locals were logged.
    locals_log: usize,
    rebinds: usize,
    stale: usize,
    /// How many copies of shared bodies were noted: those of an
    /// elaboration undone are no terms any more.
    joins: usize,
    /// How many values were kept past a rewind: one kept since stands on
    /// the terms made since, which then stay.
    kept_terms: u64,
    /// The count of the uses of what is kept that were tried.
    tries: u32,
    origins: usize,
    definitions: usize,
    definition: Option<u32>,
    /// The definition being elaborated as it stood, because it is given its
    /// global in place once there is one.
    current: Option<Definition>,
    meta_base: u32,
    hole_sites: usize,
    asked_in_place: usize,
    first_hole_site: usize,
    found_holes: usize,
    holes_decided: bool,
    asked_memo: usize,
    casts: usize,
    /// A call drains the casts its arguments made, so they are kept whole.
    deferred: Rc<Vec<DeferredCast<'r>>>,
    literals: usize,
    /// A spelling an attempt noted is undone with it, and one it dropped
    /// comes back, so they are kept whole.
    spellings: Vec<lus_diag::diagnostic::Diagnostic>,
    /// A statement puts in the defaults of its calls, so they are kept whole.
    defaults: Vec<crate::call::DeferredDefault<'r>>,
    /// The binders of the table that wait are filled where the definition
    /// ends, so they are kept whole.
    instances: Vec<crate::table::DeferredInstance<'r>>,
    /// The problems that wait on unknowns, kept whole as the instances are.
    waiting: Vec<Waiting<'r>>,
    /// A search gains the sites of its loop's calls, so they are kept whole.
    searches: Vec<Search<'r>>,
    class_checks: usize,
    const_sites: usize,
    key_sites: usize,
    /// A slot a call left out is named by its metavariable, which is made
    /// with it: the rewind drops the slots of the metavariables made since,
    /// the ones past this count.
    left_out: u32,
    /// Shared with the context until either changes, as are `pending_units`,
    /// `deferred` and the unifier's announced metas.
    in_front: Rc<BTreeMap<ExprId, InFront<'r>>>,
    absent: BTreeMap<ItemRef, ()>,
    replaced: usize,
    /// The requests that wait are taken out when they are answered, so they
    /// are kept whole.
    requests: Vec<crate::tokens::Request<'r>>,
    /// The calls whose proof of `Full` or unit binder waits are taken out
    /// when they are decided, so they are kept whole too.
    pending_full: Vec<(crate::call::Applied<'r>, Origin)>,
    pending_units: Rc<Vec<(Value<'r>, Value<'r>, Origin)>>,
    /// The locals with an address go with the locals.
    memory: crate::memory::State<'r>,
    /// Whether a request of the end being made was answered by an `Exited`:
    /// one answered since is undone with the request.
    stopped: bool,
}

/// An expression of the source, by its module and its place in the tree,
/// which stays the same when a rewind hands the origins out again. A tree
/// the checker wrote in the module's place is a tree of its own, as the key
/// of an origin says (`Ctx::tree_key`).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct SourceExpr {
    module: u32,
    expr: u32,
}

impl SourceExpr {
    /// The tree and the place in it.
    pub(crate) fn parts(self) -> (u32, u32) {
        (self.module, self.expr)
    }

    /// The expression at `expr` of the tree `module`.
    pub(crate) fn from_parts(module: u32, expr: u32) -> SourceExpr {
        SourceExpr { module, expr }
    }
}

/// A binder a call left out, by the metavariable that stands for it: what
/// "cannot infer" names and what it says to write (`lang.md` 2.3).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LeftOut {
    /// The name of the binder.
    pub name: String,
    /// What the message says to write: `name = ...`, or the piece of a fuel.
    pub write: String,
}

/// An entry of a side table that a later declaration put another value in
/// place of, which a rewind to before that declaration puts back.
enum Replaced {
    Global(ItemRef, GlobalId),
    TypeItem(ItemRef, TypeConId),
    Type(TypeConId, TypeInfo),
}

/// The scope [`Ctx::put_aside`] put away while a hole is decided.
struct Aside<'r> {
    locals: Vec<Local<'r>>,
    opened: Vec<(usize, Opened)>,
    env: Env<'r>,
    depth: Lvl,
    uses: Vec<TokenUse>,
    defs: SavedDefs<'r>,
    program: Vec<Lvl>,
    names: Option<Rc<[Name]>>,
    types: ScopeTypes<'r>,
}

/// The types of the binders among the first `locals` locals, the outermost
/// first, as [`Ctx::types_in_scope`] gives them.
#[derive(Default)]
struct ScopeTypes<'r> {
    types: Rc<Vec<Value<'r>>>,
    locals: usize,
}

impl<'r> ScopeTypes<'r> {
    /// The locals are cut at `count`, which leaves `depth` binders.
    fn cut(&mut self, len: usize, depth: Lvl) {
        if self.locals > len {
            self.locals = len;
            Rc::make_mut(&mut self.types).truncate(depth.0 as usize);
        }
    }
}

/// Everything the elaborator carries while it works on one definition.
///
/// # Invariants
///
/// The locals are a stack. `env` holds one value for each local that binds
/// ([`LocalKind::binds`]) and `depth` is its length. `names` is a cache of
/// the locals and is emptied by every change to them; `scope_types` holds the
/// types of the binders among the first locals it read, is cut where the
/// locals are, and is emptied by every other change to them. `pushes`
/// only grows, so each [`Local::pushed`] is unique, and the tables keyed by it
/// (`binder_types`) stay right while a local stays at its place.
/// `asked_memo` and `asked_memo_index` hold the same entries, one by position
/// and one by key. Everything a definition writes into a table that is not a
/// count is in [`Checkpoint`], so [`Ctx::rewind`] puts it back. The module
/// tables `globals`, `items`, `types` and `ctors_by_name` follow the
/// signature: a rewind drops what names a global or a type it no longer holds.
pub struct Ctx<'s, 'r> {
    session: &'s Session,
    module: ModuleId,
    statement: u32,
    cx: Cx<'r>,
    levels: LevelGraph,
    /// The levels of the contexts of the signature, read so far, with how
    /// many contexts were read: the levels of the blocks that ended.
    closed_levels: RefCell<(u32, std::collections::BTreeSet<LevelId>)>,
    unifier: Unifier<'r>,
    locals: Vec<Local<'r>>,
    env: Env<'r>,
    depth: Lvl,
    names: Option<Rc<[Name]>>,
    /// The type of every binder in scope, the outermost first, read once
    /// for each local.
    scope_types: RefCell<ScopeTypes<'r>>,
    /// The contexts printed last, with the texts of their names, the one
    /// printed most recently first. A text is read off the names alone, and
    /// a name keeps its text, so an entry never goes stale.
    print_scopes: RefCell<Vec<(Vec<Name>, Rc<PrintScope>)>>,
    position: Position,
    origins: Vec<OriginSite>,
    origin_of: NodeOrigins,
    definitions: Vec<Definition>,
    definition: Option<u32>,
    /// The first metavariable of the definition being elaborated. Every
    /// unknown an error or a dump of it shows is numbered from this one.
    meta_base: u32,
    /// The sites of the holes of the statement being elaborated, numbered
    /// from `sites_before` ([`HoleSites`]).
    hole_sites: Vec<HoleSite<'r>>,
    /// How many sites the statements before made.
    sites_before: usize,
    /// True when the goal of every hole the checker decides is asked where
    /// the hole is made too. Only a test sets it.
    asks_holes_in_place: bool,
    /// What each of those goals answered there.
    asked_in_place: Vec<(Origin, Asked)>,
    /// Whether each definition, once done, has the store cut back to where
    /// it began and what its signature reaches written again there
    /// ([`Ctx::compact_definition`]).
    compacts: bool,
    /// The holes decided where they were made, by their origin, in the order
    /// they were made (`lang.md` 3.1, "When").
    decided_in_place: Vec<Origin>,
    /// The work the search of one goal of 3.1 may do, where a test lowers
    /// it: a goal that passes it is LUS9003 (`lang.md` 3.1).
    hole_budget: Option<u64>,
    /// Whether a report of every hole is asked: then each hole is written
    /// out as it is decided, and otherwise only one that is not decided.
    reports_holes: bool,
    /// What the decisions of the holes read of their scopes
    /// (`lang.md` 3.1).
    hole_reads: crate::reads::Reads<'r>,
    /// The last scope read for a hole or a goal, with what it was read
    /// from. A hole or a goal in the same scope reads it again from here.
    scope_read: Option<KeptRead<'r>>,
    /// The name of a local moved under the binders of a hole, by the local,
    /// its place among the binders and the binders before it: a scope with
    /// a name for each statement moves each name once, not once for each
    /// hole after it (`lang.md` 3.1, 4.2). Going back drops those moved since.
    pub(crate) moved_names: MovedNames<'r>,
    /// How many scopes were read in the run: the number of the next read.
    scope_reads: u64,
    /// The uses of what is kept that are tried against a new read. A
    /// checkpoint saves the count and going back restores it.
    tries: crate::tokens::Tries,
    /// How many times a local in scope, or a record a rebind opened, was
    /// changed where it stands. What was read of the scope before is not
    /// read again after.
    scope_edits: u64,
    /// Each hole tried before its definition ends and not decided, with
    /// what it read then and how many turns deep it was tried.
    holes_tried: BTreeMap<MetaId, (HoleStamp, u32)>,
    /// The most calls the checking of one definition applied so far.
    most_work: Cell<u64>,
    /// Goals asked where a statement stands, each with its answer, by the
    /// scope and the goal, in the order they were asked. A rewind drops the
    /// ones asked after its checkpoint, since the term of a proof is gone
    /// with the store. The index finds an entry by its key.
    asked_memo: Vec<(String, Asked)>,
    asked_memo_index: BTreeMap<String, usize>,
    /// How much of each kind of work the run did so far.
    counts: Counts,
    /// Whether an error says all it can. Where it is false, the error of a
    /// request that no token answers is built short, with none of the
    /// questions its message asks of the decider: most such errors ride on
    /// a move that succeeds and are never shown. A definition that fails
    /// after one was built is elaborated again in full, so the error it
    /// reports is the full one.
    errors_in_full: bool,
    /// How many errors were built short so far.
    errors_short: u64,
    /// The functions and claims an operator writes that the definition
    /// wrote by name (`lang.md` 2.12). Each is an error that leaves the
    /// definition checked, so one run reports all of them.
    spellings: Vec<lus_diag::diagnostic::Diagnostic>,
    /// The binders of the source by the place of their types, and the calls
    /// through a binder declared `= _` read so far (`crate::edits`).
    sites: crate::edits::Sites,
    /// True while a call is elaborated again with an entry left out, to see
    /// whether the checker finds what it writes (`lang.md` 2.3): a call
    /// inside it asks nothing of the kind again.
    probing: bool,
    /// True while the value at the end of a path is made, and its requests
    /// asked: where it gives an `Exited`, one that no token answers is the
    /// `match` with no branch on it (`lang.md` 2.6).
    stopping: bool,
    /// The error of the first request answered so, for an end that turns
    /// out to give no `Exited`.
    stopped: Option<ElabError<'r>>,
    /// How many locals came into scope in the run.
    pushes: u64,
    /// The type of a local as a binder of a metavariable, by the number of
    /// the local: the place it took among the binders, and the type written
    /// there. The locals are a stack, so one local at one place stands under
    /// the same binders every time, and a type that holds no unknown is
    /// written the same way every time. One that holds an unknown is
    /// written the same way while no solution changes and the store is not
    /// written over: it comes with the counts of both when it was written.
    binder_types: BTreeMap<u64, BinderType>,
    /// The first hole site of the definition being elaborated. The sites are
    /// those of the whole run, and only its own are a definition's business.
    first_hole_site: usize,
    found_holes: Vec<FoundHole>,
    /// True once the holes of the definition being elaborated were decided,
    /// which is what says whether an error still has one to wait for.
    holes_decided: bool,
    /// The mismatch each cast of `lang.md` 3.4 stands at, by the number its
    /// hole carries. An equation the checker cannot prove is that mismatch
    /// again, with the equation as a note.
    casts: Vec<Option<Mismatch<'r>>>,
    /// The casts of `lang.md` 3.4 that wait for an unknown to be solved,
    /// oldest first. A call drains the ones its arguments made; one that no
    /// call drains is settled at the end of the definition.
    deferred: Rc<Vec<DeferredCast<'r>>>,
    /// The literals whose integer type waits for an unknown, oldest first,
    /// settled at the end of the definition (`lang.md` 2.3, 2.11).
    literals: Vec<DeferredLiteral<'r>>,
    /// The defaults of erased binders that calls left out and that nothing
    /// fixed yet, oldest first, put in where the statement of each call ends
    /// (`lang.md` 2.3).
    defaults: Vec<crate::call::DeferredDefault<'r>>,
    /// The binders of a trait of the table that calls left out while the
    /// number of the trait was an unknown, oldest first, filled at the end
    /// of the definition (`lang.md` 4.7).
    instances: Vec<crate::table::DeferredInstance<'r>>,
    /// The problems that wait on unknowns of the definition being
    /// elaborated, oldest first ([`Ctx::wait_on`]).
    waiting: Vec<Waiting<'r>>,
    /// The searches for the measure of a recursion of the definition being
    /// elaborated, in the order their `loop`s and functions were met
    /// (`lang.md` 2.14).
    searches: Vec<Search<'r>>,
    /// The `loop`s and functions of the definition being elaborated that the
    /// structural check refused, by the module and the expression that writes
    /// each: they are elaborated with a fuel the checker makes
    /// (`lang.md` 2.14).
    fuelled: BTreeMap<SourceExpr, ()>,
    /// The order of measures the search found for a recursion of the
    /// statement that no one measure proves, by the expression that writes
    /// it: the places of its candidates, the first counting most
    /// (`lang.md` 2.14). It holds for every attempt at the statement.
    orders: BTreeMap<SourceExpr, Vec<u32>>,
    /// Whether the last attempt found an order no attempt before it had.
    new_order: bool,
    /// What the runs learned of the cycles of forward declarations that no
    /// parameter proves (`lang.md` 2.14). It holds for the whole run.
    cycles: crate::cycle_order::Cycles,
    /// The member of such a cycle the statement being elaborated defines.
    member: Option<crate::cycle_order::Member>,
    /// What the run adds to the statement being elaborated: 0 for one that
    /// is no member of a cycle being ordered ([`Ctx::statement_mode`]).
    statement_mode: u64,
    /// The arguments given to a binder of type `c Type` in the definition
    /// being elaborated, checked by class once its holes are decided
    /// (`lang.md` 1.3).
    class_checks: Vec<ClassCheck<'r>>,
    /// The `constant` expressions of the definition being elaborated, run by the
    /// checker once its holes are decided (`lang.md` 2.15).
    const_sites: Vec<ConstSite<'r>>,
    /// The arguments given to keys in the definition being elaborated,
    /// checked to be closed once its holes are decided (`lang.md` 2.15).
    key_sites: Vec<KeySite<'r>>,
    /// How many `constant` the expression being elaborated stands inside.
    inside_const: u32,
    /// True in the body of a function the checker runs (`lang.md` 2.15).
    checker_body: bool,
    /// The functions the item writes its own type or its value with: the
    /// only ones whose result may be written `constant U` (`lang.md` 2.15).
    own_functions: Vec<FunctionId>,
    /// The local functions made definitions at the top level that take
    /// locals of their scope as their first binders, by their global: a call
    /// gives those first (`lang.md` 2.15).
    lifted: BTreeMap<GlobalId, crate::function::Lifted>,
    /// How many values made in a walk that is then undone were kept past
    /// it: each stands on terms of the store made in the walk. It is no part
    /// of a checkpoint.
    kept_terms: u64,
    /// How many branches of a `match` on a value of the program the
    /// expression being elaborated stands in (`lang.md` 2.15).
    branches_on_input: u32,
    /// The value of the top-level definition being elaborated, while a call
    /// of `memory.static` may still stand there (`lang.md` 2.2).
    static_site: Option<ExprId>,
    /// Why the position is erased, where it is.
    erased_as: ErasedAs,
    /// Whether the body being elaborated is the body of a function that
    /// runs: a tracked function and an erased one hold no binder in the
    /// program (`lang.md` 1.2).
    body_runs: bool,
    /// Whether the body being elaborated is the body of a tracked function,
    /// which holds every binder declared `linear` as a token (`lang.md` 1.2).
    body_tracked: bool,
    /// How many locals were in scope where the innermost function body
    /// starts: a function captures no token, so the search looks at the
    /// locals after these (`lang.md` 2.5).
    body_first: usize,
    /// The tokens of the scope around a lambda whose kept part is left out
    /// that its body took, while the checker reads which they are
    /// (`lang.md` 4.8, [`Ctx::collect_kept`]). Undo leaves it alone: it is
    /// read past the undo.
    kept_taken: Option<KeptTaken>,
    /// Whether the next body to start sees the tokens of the scope around
    /// it, as the first reading of such a lambda does.
    sees_outside: bool,
    /// How many locals were in scope where the trace of the `Host` was last
    /// looked for: a token before them was named already, or needs no name
    /// (`lang.md` 4.2).
    trace_seen: usize,
    /// The changes of the locals since the definition started, undone back
    /// to where a checkpoint was taken.
    locals_log: Vec<LocalsUndo<'r>>,
    /// True inside the body of a function, a loop or a lambda. Outside every
    /// one the term is the value of a top-level definition, which is the
    /// checker's: nothing runs there (`lang.md` 2.2).
    in_body: bool,
    /// The name of the binding of a block whose value is a `type`, by that
    /// `type`: its former is named after it (`lang.md` 2.4).
    type_names: BTreeMap<TypeDefId, Symbol>,
    /// Where each token in scope that was used went (`lang.md` 4.6).
    token_uses: Vec<TokenUse>,
    /// The tokens of the scope by the former of their type, and the uses by
    /// their local, which a request reads (`lang.md` 4.6).
    token_index: crate::tokens::scope::Index,
    /// The requests for a token that wait for the end of their statement
    /// (`lang.md` 4.6).
    requests: Vec<crate::tokens::Request<'r>>,
    /// How many builds the request being answered is nested in
    /// (`lang.md` 4.6).
    builds: u32,
    /// The requests being built, outermost first, as an error about one of
    /// their fields names them.
    building: Vec<String>,
    /// Where the requests of the block being elaborated start: the ones
    /// before it belong to the statement around the block.
    request_floor: usize,
    /// The uses each branch of the `match`es being elaborated made of the
    /// tokens around it, innermost last (`lang.md` 2.6).
    branch_uses: Vec<Vec<TokenUse>>,
    /// The declared facts that the search reads (`lang.md` 4.6).
    read_facts: Vec<GlobalId>,
    /// The rows of `match`es reached on two paths: the copies of each body,
    /// the outermost `Let` of each in the order of the tree, and how many
    /// `Let`s are its names (`lang.md` 2.6).
    joins: Vec<(Vec<TermId>, u32)>,
    /// The same of each definition once its body is set, by its global.
    joins_of: Vec<(GlobalId, Joins)>,
    /// The declared functions that state what holds of the tokens in scope
    /// (`lang.md` 4.6).
    token_facts: crate::facts::Declared<'r>,
    /// Where the parameters of the signature whose result is being read
    /// stand among the locals (`lang.md` 2.5).
    parameters: Option<(usize, usize)>,
    /// The binders calls left out, by the metavariable that stands for each.
    left_out: BTreeMap<MetaId, LeftOut>,
    /// The expressions bound in front of the statement being elaborated,
    /// each with the local that holds it.
    in_front: Rc<BTreeMap<ExprId, InFront<'r>>>,
    /// Blocks deeper in a statement whose type a caller waits to hear: the
    /// type each was last checked against.
    wanted: BTreeMap<ExprId, Option<Value<'r>>>,
    /// The calls of the statement being elaborated that stand in code: the
    /// value a binding or a statement binds itself, and each call bound in
    /// front of the statement (`lang.md` 2.7). A call that is no term stands
    /// nowhere else (rule 6 of `lang.md` 1.3).
    in_code: BTreeSet<ExprId>,
    /// The calls of the definition being elaborated that were found to be
    /// no term where they stood inside an expression: each is bound in front
    /// of its statement when the statement is elaborated again (`lang.md`
    /// 2.7).
    bind_first: BTreeSet<ExprId>,
    /// The operators of the definition being elaborated that a point bound
    /// in front and that stand where a number or a type is expected: each
    /// stands where it is written when its point is elaborated again
    /// (`lang.md` 2.12).
    left_operators: BTreeSet<ExprId>,
    /// What the machine's reading of such an operator said, for where it
    /// stands in a position that runs and is the machine's after all.
    left_errors: BTreeMap<ExprId, lus_diag::diagnostic::Diagnostic>,
    /// The locals the parameters of a `type` in a block stand for, while the
    /// `type` is read over its parameters. Inside its constructors only the
    /// parameters are names (`lang.md` 2.4), so a hole there reads no fact
    /// of these locals.
    stood_for: Vec<Lvl>,
    /// The block in front of its statement whose body is a branch of its own
    /// (`lang.md` 2.7), until its elaboration starts.
    own_path: Option<ExprId>,
    /// The type each construct found to be bound in front is checked
    /// against there, as it stood where it was found (`lang.md` 2.7).
    bind_types: BTreeMap<ExprId, Value<'r>>,
    /// The calls of the source whose `Full` proof is left out, decided once
    /// the tokens the call asks are found (`lang.md` 3.1).
    pending_full: Vec<(crate::call::Applied<'r>, Origin)>,
    /// The binders a call leaves out whose type is not known where the call
    /// stands, each with that type: one that is `Unit` once the definition
    /// fixed it is `.Unit` (`lang.md` 2.3).
    pending_units: Rc<Vec<(Value<'r>, Value<'r>, Origin)>>,
    /// The hoist points being elaborated, innermost last: the calls each
    /// one can bind in front of it.
    points: Vec<Vec<ExprId>>,
    /// The expressions each point of `points` is made of.
    point_roots: Vec<Vec<ExprId>>,
    /// The blocks being elaborated whose changes leave them in a tuple
    /// beside their value, innermost last.
    tuple_frames: Vec<crate::block::TupleFrame<'r>>,
    /// The blocks being elaborated, each with what it wrote to the locals
    /// from outside it, read where it ends.
    block_ends: Vec<crate::block::BlockEnd<'r>>,
    /// The loops being elaborated that carry changes to locals from outside
    /// them as hidden states, innermost last.
    exit_frames: Vec<crate::loops::ExitFrame<'r>>,
    /// The loops being elaborated whose type an exit makes, innermost last.
    loop_types: Vec<crate::loops::LoopType<'r>>,
    /// The places being elaborated where paths of control meet, innermost
    /// last: what each path has to leave there (`lang.md` 4.6).
    meets: Vec<crate::meets::Meet<'r>>,
    /// How many tokens came into scope so far: a `match` that brings none
    /// in, with none around it, has none to leave.
    tokens_made: u32,
    /// The locals with an address in scope (`lang.md` 2.10).
    memory: crate::memory::State<'r>,
    /// Each opened record with the number of locals there were when it was
    /// opened, so that `truncate_locals` drops the ones a scope made.
    opened: Vec<(usize, Opened)>,
    /// The local at the root of every record a rebind opened, in order and
    /// never dropped: a loop reads which locals from outside it its body
    /// rebinds a field of (`lang.md` 2.14 "Writes").
    opened_roots: Vec<Lvl>,
    /// What the statement being elaborated rebinds, bound after it by the
    /// block (`lang.md` 2.7).
    rebinds: Vec<crate::changes::Rebind<'r>>,
    /// The locals a change made earlier than where the checker stands, whose
    /// new value is not bound yet: a read of one here would see the old
    /// value, so it is refused (`lang.md` 2.7).
    stale: Vec<Stale>,
    types: BTreeMap<TypeConId, TypeInfo>,
    ctors_by_name: BTreeMap<Symbol, Vec<(TypeConId, CtorId)>>,
    globals: BTreeMap<ItemRef, GlobalId>,
    items: BTreeMap<GlobalId, ItemRef>,
    type_items: BTreeMap<ItemRef, TypeConId>,
    absent: BTreeMap<ItemRef, ()>,
    /// Every entry of the side tables that a declaration replaced, oldest
    /// first. A run declares an item once, so this stays empty unless a
    /// caller that filled the context first declares one again.
    replaced: Vec<Replaced>,
    texts: Vec<String>,
    by_text: BTreeMap<String, Name>,
    /// The tree the checker built for a part of an async function, read in
    /// place of the module's while that part is elaborated, with its number
    /// among such trees, which keeps its origins apart from the module's.
    lowered: Option<(&'s Ast, u32, ExprId)>,
    /// What the checker learned of each async function of the run, by its
    /// module and its `async` node (`lang.md` 2.5).
    machines: BTreeMap<(ModuleId, ExprId), crate::machine::Machine<'s>>,
    /// What the run knows of its statements for the entries of bodies, when
    /// the driver gave the run a cache ([`Ctx::use_cache`]).
    cache: Option<Box<crate::cache::State>>,
}

impl<'s, 'r> Ctx<'s, 'r> {
    /// A context over a session whose modules and items are built.
    ///
    /// # Cost
    ///
    /// Constant: it makes every table empty and then names `some_value` once
    /// ([`Ctx::made_name`]) and sets it in the signature of the core.
    pub fn new(session: &'s Session, region: &'r Region) -> Ctx<'s, 'r> {
        let mut ctx = Ctx {
            session,
            module: ModuleId::new(0),
            statement: 0,
            cx: Cx::empty(region),
            levels: LevelGraph::new(),
            closed_levels: RefCell::new((0, std::collections::BTreeSet::new())),
            unifier: Unifier::new(),
            locals: Vec::new(),
            env: Env::empty(),
            depth: Lvl(0),
            names: None,
            scope_types: RefCell::new(ScopeTypes::default()),
            print_scopes: RefCell::new(Vec::new()),
            position: Position::Runtime,
            origins: Vec::new(),
            origin_of: NodeOrigins::default(),
            definitions: Vec::new(),
            definition: None,
            meta_base: 0,
            hole_sites: Vec::new(),
            sites_before: 0,
            first_hole_site: 0,
            found_holes: Vec::new(),
            holes_decided: false,
            asks_holes_in_place: false,
            asked_in_place: Vec::new(),
            compacts: false,
            decided_in_place: Vec::new(),
            hole_budget: None,
            reports_holes: false,
            hole_reads: crate::reads::Reads::default(),
            scope_read: None,
            moved_names: MovedNames::default(),
            scope_reads: 0,
            tries: crate::tokens::Tries::default(),
            scope_edits: 0,
            holes_tried: BTreeMap::new(),
            most_work: Cell::new(0),
            asked_memo: Vec::new(),
            asked_memo_index: BTreeMap::new(),
            counts: Counts::default(),
            errors_in_full: true,
            errors_short: 0,
            spellings: Vec::new(),
            sites: crate::edits::Sites::default(),
            probing: false,
            stopping: false,
            stopped: None,
            pushes: 0,
            binder_types: BTreeMap::new(),
            casts: Vec::new(),
            deferred: Rc::default(),
            literals: Vec::new(),
            defaults: Vec::new(),
            instances: Vec::new(),
            waiting: Vec::new(),
            searches: Vec::new(),
            fuelled: BTreeMap::new(),
            orders: BTreeMap::new(),
            new_order: false,
            cycles: crate::cycle_order::Cycles::default(),
            member: None,
            statement_mode: 0,
            class_checks: Vec::new(),
            const_sites: Vec::new(),
            key_sites: Vec::new(),
            inside_const: 0,
            checker_body: false,
            own_functions: Vec::new(),
            lifted: BTreeMap::new(),
            kept_terms: 0,
            branches_on_input: 0,
            static_site: None,
            erased_as: ErasedAs::Type,
            body_runs: true,
            body_tracked: false,
            body_first: 0,
            kept_taken: None,
            sees_outside: false,
            trace_seen: 0,
            locals_log: Vec::new(),
            in_body: false,
            type_names: BTreeMap::new(),
            token_uses: Vec::new(),
            token_index: crate::tokens::scope::Index::default(),
            requests: Vec::new(),
            builds: 0,
            building: Vec::new(),
            request_floor: 0,
            branch_uses: Vec::new(),
            read_facts: Vec::new(),
            joins: Vec::new(),
            joins_of: Vec::new(),
            token_facts: crate::facts::Declared::default(),
            parameters: None,
            left_out: BTreeMap::new(),
            in_front: Rc::default(),
            wanted: BTreeMap::new(),
            in_code: BTreeSet::new(),
            bind_first: BTreeSet::new(),
            left_operators: BTreeSet::new(),
            left_errors: BTreeMap::new(),
            stood_for: Vec::new(),
            own_path: None,
            bind_types: BTreeMap::new(),
            pending_full: Vec::new(),
            pending_units: Rc::default(),
            points: Vec::new(),
            point_roots: Vec::new(),
            tuple_frames: Vec::new(),
            block_ends: Vec::new(),
            exit_frames: Vec::new(),
            loop_types: Vec::new(),
            meets: Vec::new(),
            tokens_made: 0,
            memory: crate::memory::State::default(),
            opened: Vec::new(),
            opened_roots: Vec::new(),
            rebinds: Vec::new(),
            stale: Vec::new(),
            types: BTreeMap::new(),
            ctors_by_name: BTreeMap::new(),
            globals: BTreeMap::new(),
            items: BTreeMap::new(),
            type_items: BTreeMap::new(),
            absent: BTreeMap::new(),
            replaced: Vec::new(),
            // The name zero is what a binding the checker made is written as.
            texts: vec!["_".to_string()],
            by_text: BTreeMap::new(),
            lowered: None,
            machines: BTreeMap::new(),
            cache: None,
        };
        // The core tells a some-type by the name of its value
        // (`lang.md` 2.13).
        let value = ctx.made_name(lus_term::term::SOME_VALUE);
        ctx.cx.signature_mut().set_some_value(value);
        ctx
    }

    /// This context over `region`: what outlasts a definition moves over,
    /// and every value of the old region is left behind with what holds one.
    /// A definition begins and ends with none of those in use: they are the
    /// state of one definition, which [`Ctx::begin_definition`] clears.
    ///
    /// # Cost
    ///
    /// One [`lus_core::eval::Cx::rebrand`]; the rest is moved or started
    /// empty.
    ///
    /// # Called by
    ///
    /// `crate::top::Elaboration::rebrand`.
    pub fn rebrand<'q>(self, region: &'q Region) -> Ctx<'s, 'q> {
        Ctx {
            session: self.session,
            module: self.module,
            statement: self.statement,
            cx: self.cx.rebrand(region),
            levels: self.levels,
            closed_levels: self.closed_levels,
            unifier: self.unifier.rebrand(),
            locals: Vec::new(),
            env: Env::empty(),
            depth: self.depth,
            names: self.names,
            scope_types: RefCell::new(ScopeTypes::default()),
            print_scopes: self.print_scopes,
            position: self.position,
            origins: self.origins,
            origin_of: self.origin_of,
            definitions: self.definitions,
            definition: self.definition,
            meta_base: self.meta_base,
            // A statement is elaborated in a region of its own, and its holes
            // are decided before it ends: their sites go with the region.
            hole_sites: Vec::new(),
            sites_before: self.sites_before + self.hole_sites.len(),
            first_hole_site: self.first_hole_site,
            found_holes: self.found_holes,
            holes_decided: self.holes_decided,
            asks_holes_in_place: self.asks_holes_in_place,
            asked_in_place: self.asked_in_place,
            compacts: self.compacts,
            decided_in_place: self.decided_in_place,
            hole_budget: self.hole_budget,
            reports_holes: self.reports_holes,
            hole_reads: crate::reads::Reads::default(),
            scope_read: None,
            moved_names: MovedNames::default(),
            scope_reads: self.scope_reads,
            tries: self.tries,
            scope_edits: self.scope_edits,
            holes_tried: self.holes_tried,
            most_work: self.most_work,
            asked_memo: self.asked_memo,
            asked_memo_index: self.asked_memo_index,
            counts: self.counts,
            errors_in_full: self.errors_in_full,
            errors_short: self.errors_short,
            spellings: self.spellings,
            sites: self.sites,
            probing: self.probing,
            stopping: self.stopping,
            stopped: None,
            pushes: self.pushes,
            binder_types: self.binder_types,
            casts: self.casts.iter().map(|_| None).collect(),
            deferred: Rc::default(),
            literals: Vec::new(),
            defaults: Vec::new(),
            instances: Vec::new(),
            waiting: Vec::new(),
            searches: Vec::new(),
            fuelled: self.fuelled,
            orders: self.orders,
            new_order: self.new_order,
            cycles: self.cycles,
            member: self.member,
            statement_mode: self.statement_mode,
            class_checks: Vec::new(),
            const_sites: Vec::new(),
            key_sites: Vec::new(),
            inside_const: self.inside_const,
            checker_body: self.checker_body,
            own_functions: self.own_functions,
            lifted: self.lifted,
            kept_terms: self.kept_terms,
            branches_on_input: self.branches_on_input,
            static_site: self.static_site,
            erased_as: self.erased_as,
            body_runs: self.body_runs,
            body_tracked: self.body_tracked,
            body_first: self.body_first,
            kept_taken: None,
            sees_outside: false,
            trace_seen: self.trace_seen,
            locals_log: Vec::new(),
            in_body: self.in_body,
            type_names: self.type_names,
            token_uses: self.token_uses,
            token_index: self.token_index,
            requests: Vec::new(),
            builds: self.builds,
            building: self.building,
            request_floor: self.request_floor,
            branch_uses: self.branch_uses,
            read_facts: self.read_facts,
            joins: self.joins,
            joins_of: self.joins_of,
            token_facts: self.token_facts.rebrand(),
            parameters: self.parameters,
            left_out: self.left_out,
            in_front: Rc::default(),
            wanted: BTreeMap::new(),
            in_code: self.in_code,
            bind_first: self.bind_first,
            left_operators: self.left_operators,
            left_errors: self.left_errors,
            stood_for: self.stood_for,
            own_path: self.own_path,
            bind_types: BTreeMap::new(),
            pending_full: Vec::new(),
            pending_units: Rc::default(),
            points: self.points,
            point_roots: self.point_roots,
            tuple_frames: Vec::new(),
            block_ends: Vec::new(),
            exit_frames: Vec::new(),
            loop_types: Vec::new(),
            meets: Vec::new(),
            tokens_made: self.tokens_made,
            memory: crate::memory::State::default(),
            opened: self.opened,
            opened_roots: self.opened_roots,
            rebinds: Vec::new(),
            stale: self.stale,
            types: self.types,
            ctors_by_name: self.ctors_by_name,
            globals: self.globals,
            items: self.items,
            type_items: self.type_items,
            absent: self.absent,
            replaced: self.replaced,
            texts: self.texts,
            by_text: self.by_text,
            lowered: self.lowered,
            machines: self.machines,
            cache: self.cache,
        }
    }

    /// Takes from and keeps into `cache` from here on: what the run knows
    /// of its statements starts empty.
    pub(crate) fn use_cache(&mut self, cache: std::rc::Rc<crate::cache::Cache>) {
        self.cache = crate::cache::State::new(cache);
    }

    /// What the run knows of its statements for the entries of bodies.
    pub(crate) fn cache(&self) -> Option<&crate::cache::State> {
        self.cache.as_deref()
    }

    /// The same, to change.
    pub(crate) fn cache_mut(&mut self) -> Option<&mut crate::cache::State> {
        self.cache.as_deref_mut()
    }

    // ---- the session -------------------------------------------------------

    /// The session of the run.
    pub fn session(&self) -> &'s Session {
        self.session
    }

    /// The module being elaborated.
    pub fn module(&self) -> ModuleId {
        self.module
    }

    /// The tree of the module being elaborated. A module the session has not
    /// got gives the tree of no file, whose every node is an error node.
    ///
    /// # Cost
    ///
    /// Constant: one lookup of the module in the session.
    pub fn ast(&self) -> Option<&'s Ast> {
        if let Some((tree, _, _)) = self.lowered {
            return Some(tree);
        }
        self.session.module(self.module).map(|module| &module.ast)
    }

    /// Reads `tree` in place of the module's tree, and the module's tree
    /// again with `None`: the tree of a part of an async function, its
    /// number, and the value of the definition there, while that part is
    /// elaborated (`lang.md` 2.5).
    pub fn set_lowered(&mut self, tree: Option<(&'s Ast, u32, ExprId)>) {
        self.lowered = tree;
    }

    /// The tree read in place of the module's, when one is, with its number.
    pub fn lowered(&self) -> Option<(&'s Ast, u32)> {
        self.lowered.map(|(tree, number, _)| (tree, number))
    }

    /// The value of the definition being elaborated from a tree read in
    /// place of the module's.
    pub fn lowered_value(&self) -> Option<ExprId> {
        self.lowered.map(|(_, _, value)| value)
    }

    /// The module's own tree, whatever tree is read in its place.
    pub fn module_ast(&self) -> Option<&'s Ast> {
        self.session.module(self.module).map(|module| &module.ast)
    }

    /// What the checker learned of each async function of the run.
    pub fn machines_mut(
        &mut self,
    ) -> &mut BTreeMap<(ModuleId, ExprId), crate::machine::Machine<'s>> {
        &mut self.machines
    }

    /// The same, to read.
    pub fn machines(&self) -> &BTreeMap<(ModuleId, ExprId), crate::machine::Machine<'s>> {
        &self.machines
    }

    /// Goes on with another module, with no local in scope.
    ///
    /// # Cost
    ///
    /// One [`Ctx::clear_locals`]: see there.
    pub fn set_module(&mut self, module: ModuleId) {
        self.module = module;
        self.statement = 0;
        self.clear_locals();
    }

    /// The expression a node stands for. A node of another tree, which only a
    /// file the run did not read has, is an error node.
    pub fn expr(&self, id: ExprId) -> Expr {
        self.ast().map_or(Expr::Error, |ast| *ast.expr(id))
    }

    /// Whether the checker wrote the expression, as between the parts of an
    /// async function (`lang.md` 2.5), and the program did not. It is read
    /// as the checker reads what it writes: no error of spelling is said of
    /// it, and no edit is made to its text, which is not its own.
    ///
    /// # Cost
    ///
    /// [`Ast::is_made_expr`].
    pub fn is_made(&self, id: ExprId) -> bool {
        self.ast().is_some_and(|ast| ast.is_made_expr(id))
    }

    /// Whether the checker wrote the pattern, as [`Ctx::is_made`].
    pub fn is_made_pat(&self, id: PatId) -> bool {
        self.ast().is_some_and(|ast| ast.is_made_pat(id))
    }

    /// The pattern a node stands for.
    pub fn pat(&self, id: PatId) -> Pat {
        self.ast().map_or(Pat::Error, |ast| *ast.pat(id))
    }

    /// The statement a node stands for.
    pub fn stmt(&self, id: StmtId) -> Stmt {
        self.ast().map_or(Stmt::Error, |ast| *ast.stmt(id))
    }

    /// The arguments of a call, or the elements of a tuple.
    ///
    /// # Cost
    ///
    /// Linear in the number of arguments: it copies them into a new vector.
    pub fn args(&self, range: Range<Arg>) -> Vec<Arg> {
        self.ast()
            .map_or(Vec::new(), |ast| ast.args(range).to_vec())
    }

    /// The binders of a function, a tuple type, a `type` or a constructor.
    ///
    /// # Cost
    ///
    /// Linear in the number of binders: it copies them into a new vector.
    pub fn binders(&self, range: Range<AstBinder>) -> Vec<AstBinder> {
        self.ast()
            .map_or(Vec::new(), |ast| ast.binders(range).to_vec())
    }

    /// The statements of a block, or of the file.
    ///
    /// # Cost
    ///
    /// Linear in the number of statements: it copies them into a new vector.
    pub fn stmt_list(&self, range: Range<StmtId>) -> Vec<StmtId> {
        self.ast()
            .map_or(Vec::new(), |ast| ast.stmt_list(range).to_vec())
    }

    /// The parts of a function or of a function type.
    pub fn function(&self, id: FunctionId) -> Option<FunctionData> {
        self.ast()?.function(id).copied()
    }

    /// The index of the top-level statement being elaborated, which is what a
    /// lookup of a name needs.
    pub fn statement(&self) -> u32 {
        self.statement
    }

    /// Goes on with another top-level statement.
    pub fn set_statement(&mut self, at: u32) {
        self.statement = at;
    }

    // ---- the core ----------------------------------------------------------

    /// The terms, the top level and the metavariables.
    pub fn cx(&self) -> &Cx<'r> {
        &self.cx
    }

    /// The same, to add to them.
    pub fn cx_mut(&mut self) -> &mut Cx<'r> {
        &mut self.cx
    }

    /// Writes `term` over the node `node` of the store, as
    /// [`lus_term::store::TermStore::overwrite`] does. What the decision of
    /// holes kept that may read the node no longer stands on the store
    /// ([`lus_term::store::TermStore::stands`]).
    ///
    /// # Cost
    ///
    /// One overwrite of the store.
    ///
    /// # Called by
    ///
    /// `crate::constant::put`, `crate::tokens::take`,
    /// `crate::tokens::stopped_answers`, `crate::tokens::take_cast`.
    pub fn overwrite(&mut self, node: TermId, term: Term, origin: Origin) -> bool {
        self.cx.store_mut().overwrite(node, term, origin)
    }

    /// True where `level` is a level of a block that ended: a level of its
    /// context, own or inner (`lang.md` 1.4).
    ///
    /// # Cost
    ///
    /// A lookup, after reading the levels of the contexts added since the
    /// last call; all of them again where contexts were taken back.
    pub fn closed_level(&self, level: LevelId) -> bool {
        let signature = self.cx.signature();
        let count = signature.context_count();
        let mut closed = self.closed_levels.borrow_mut();
        if count < closed.0 {
            *closed = (0, std::collections::BTreeSet::new());
        }
        for index in closed.0..count {
            if let Some(context) = signature.context(lus_term::ids::ContextId::new(index)) {
                closed
                    .1
                    .extend(context.levels.iter().chain(&context.inner).copied());
            }
        }
        closed.0 = count;
        closed.1.contains(&level)
    }

    /// The universe levels of the run.
    pub fn levels(&self) -> &LevelGraph {
        &self.levels
    }

    /// The same, to add an edge.
    pub fn levels_mut(&mut self) -> &mut LevelGraph {
        &mut self.levels
    }

    /// The core and the levels at once, for what needs both: conversion and
    /// index unification take the two.
    pub fn core_mut(&mut self) -> (&mut Cx<'r>, &mut LevelGraph) {
        (&mut self.cx, &mut self.levels)
    }

    /// The equations that wait.
    pub fn unifier(&self) -> &Unifier<'r> {
        &self.unifier
    }

    /// Adds a term to the store.
    pub fn add(&mut self, term: Term, origin: Origin) -> TermId {
        self.cx.store_mut().add(term, origin)
    }

    /// Adds a new mention of `head` at `origin`, at an instance of its own
    /// (`lang.md` 1.4).
    ///
    /// # Cost
    ///
    /// [`lus_core::make::add`].
    pub fn add_mention(&mut self, head: lus_core::make::Head, origin: Origin) -> TermId {
        lus_core::make::add(&mut self.cx, head, origin)
    }

    /// The value of a term in the environment of the locals in scope.
    ///
    /// # Cost
    ///
    /// One [`lus_core::eval::eval`] of the term in the environment of the
    /// locals in scope: it reads the term as a tree and runs what it applies,
    /// as that routine says, and writes nothing to the store. Called on almost
    /// every term the elaborator builds.
    pub fn eval(&mut self, term: TermId) -> Elab<'r, Value<'r>> {
        let value = eval(&self.cx, &self.env, term)?;
        Ok(value)
    }

    /// The value of a term in an environment of the caller's own.
    ///
    /// # Cost
    ///
    /// One [`lus_core::eval::eval`], as [`Ctx::eval`] but in the environment
    /// given.
    pub fn eval_in(&self, env: &Env<'r>, term: TermId) -> Elab<'r, Value<'r>> {
        Ok(eval(&self.cx, env, term)?)
    }

    /// The same, with each value a name in force stands for written as the
    /// name (`lang.md` 4.2).
    ///
    /// # Cost
    ///
    /// That of [`lus_core::quote::quote`], but a value a name stands for is
    /// one node, however long.
    pub fn quote_named(&mut self, value: &Value<'r>) -> Elab<'r, TermId> {
        let depth = self.depth;
        Ok(self
            .cx
            .with_names(|cx| quote(cx, depth, value, QuoteMode::Folded))?)
    }

    /// The term of a value, under the locals in scope, with every call kept as
    /// it was written.
    ///
    /// # Cost
    ///
    /// One [`lus_core::quote::quote`] in `Folded` mode at the depth of the
    /// scope: it writes the whole of the value as new nodes, as that routine
    /// says, except a value the table of terms kept already gives back from it.
    /// A caller that quotes the same value in a loop pays once for it and then
    /// a lookup, until a solution or a rewrite of the store drops the table.
    pub fn quote(&mut self, value: &Value<'r>) -> Elab<'r, TermId> {
        let depth = self.depth;
        Ok(quote(&mut self.cx, depth, value, QuoteMode::Folded)?)
    }

    /// The value in weak head normal form.
    ///
    /// # Cost
    ///
    /// One [`lus_core::eval::force`]: it steps the head of the value only; the
    /// arguments are not walked.
    pub fn force(&self, value: &Value<'r>) -> Elab<'r, Value<'r>> {
        Ok(force(&self.cx, *value)?)
    }

    /// A fresh universe level.
    pub fn fresh_level(&mut self) -> LevelId {
        self.levels.fresh()
    }

    /// The level of a function type or a tuple type whose parts were each put
    /// at most at `level`, by the constraints from `first_edge` on: the
    /// greatest of the levels of its parts (`lang.md` 1.4), with `level` at
    /// most it. Where a constraint puts anything else above or below `level`,
    /// `level` itself.
    ///
    /// # Cost
    ///
    /// A read of the constraints from `first_edge` on, and one
    /// [`LevelGraph::above`].
    pub fn greatest_below(
        &mut self,
        level: LevelId,
        first_edge: u32,
        origin: Origin,
    ) -> Elab<'r, LevelId> {
        let mut parts = Vec::new();
        for edge in self
            .levels
            .edges()
            .get(first_edge as usize..)
            .unwrap_or(&[])
        {
            match (edge.from == level, edge.to == level) {
                (false, true) if edge.steps == 0 => parts.push((edge.from, 0)),
                (false, false) => {}
                _ => return Ok(level),
            }
        }
        let greatest = self.levels.above(&parts, origin)?;
        if greatest != level {
            self.levels.add_le(level, greatest, origin)?;
        }
        Ok(greatest)
    }

    /// `a <= b`, which a type at level `a` used where one at level `b` is
    /// expected records (`lang.md` 1.4).
    ///
    /// # Cost
    ///
    /// One edge added to the level graph; the cycle is looked for at the end of
    /// the run ([`lus_core::level::LevelGraph::add_le`]).
    pub fn level_le(&mut self, a: LevelId, b: LevelId, origin: Origin) -> Elab<'r, ()> {
        let a = self.levels.resolve(&self.cx, a)?;
        let b = self.levels.resolve(&self.cx, b)?;
        self.levels.add_le(a, b, origin)?;
        Ok(())
    }

    /// `a < b`, which `Type` at level `a` as a value of `Type` at level `b`
    /// records.
    ///
    /// # Cost
    ///
    /// One edge added to the level graph; the cycle is looked for at the end of
    /// the run ([`lus_core::level::LevelGraph::add_lt`]).
    pub fn level_lt(&mut self, a: LevelId, b: LevelId, origin: Origin) -> Elab<'r, ()> {
        let a = self.levels.resolve(&self.cx, a)?;
        let b = self.levels.resolve(&self.cx, b)?;
        self.levels.add_lt(a, b, origin)?;
        Ok(())
    }

    // ---- names -------------------------------------------------------------

    /// The name of the core that stands for a name of the source.
    ///
    /// # Cost
    ///
    /// Copies the text of the symbol out of the interner and then one
    /// [`Ctx::made_name`].
    pub fn name(&mut self, sym: Symbol) -> Name {
        let text = self.session.interner.get(sym).to_string();
        self.made_name(&text)
    }

    /// The name of the core that stands for a text the checker made up.
    ///
    /// # Cost
    ///
    /// One lookup in a map by text: logarithmic in the number of names the run
    /// made, times the length of the text. A text not seen before is copied
    /// twice and pushed.
    pub fn made_name(&mut self, text: &str) -> Name {
        if let Some(found) = self.by_text.get(text) {
            return *found;
        }
        let number = u32::try_from(self.texts.len()).unwrap_or(u32::MAX);
        let name = Name(number);
        self.texts.push(text.to_string());
        self.by_text.insert(text.to_string(), name);
        name
    }

    /// How many async functions the run holds: a statement taken whole
    /// adds none. The other tables a statement adds to beside the
    /// signature are made again with what it made (the types, the facts
    /// read of tokens), or read only inside it (the names of the `type`s of
    /// its blocks).
    pub(crate) fn machine_count(&self) -> usize {
        self.machines.len()
    }

    /// The name a binding the checker made carries. It prints as `_`.
    pub fn no_name(&self) -> Name {
        Name(0)
    }

    /// Marks the innermost local as erased: a binding written `ghost` holds no
    /// value of the program, so it has no cell (`lang.md` 1.2 and 2.10).
    ///
    /// # Cost
    ///
    /// Constant: it changes the innermost local in place and counts one edit of
    /// the scope, so a read of the scope made before is not used again.
    pub fn mark_erased(&mut self) {
        self.scope_edits += 1;
        if let Some(local) = self.last_local_mut() {
            local.mark = Some(Mark::Erased);
            if let Some(node) = local.scope {
                self.cx
                    .metas_mut()
                    .amend_scope(node, Some(Mark::Erased), false);
            }
        }
    }

    /// Takes the innermost local out of the program and out of hand: a
    /// field of a value held at `ghost` (rule 5 of `lang.md` 1.3, and 2.10).
    ///
    /// # Cost
    ///
    /// Constant: it changes the innermost local in place and counts one edit of
    /// the scope. It does not tell evaluation, as [`Ctx::hold_out_of_program`]
    /// does.
    pub fn hold_out_of_hand(&mut self) {
        self.scope_edits += 1;
        if let Some(local) = self.last_local_mut() {
            local.in_program = false;
            local.in_hand = false;
        }
    }

    /// Says that the core binds the innermost local too, so its value moved
    /// into it (`lang.md` 4.6).
    ///
    /// # Cost
    ///
    /// Constant: it changes the innermost local in place and counts one edit of
    /// the scope.
    pub fn mark_moved_in(&mut self) {
        self.scope_edits += 1;
        if let Some(local) = self.locals.last_mut() {
            local.moved_in = true;
        }
    }

    /// Marks the innermost local as a constant of that value as written
    /// (`lang.md` 2.15).
    ///
    /// # Cost
    ///
    /// Constant: it changes the innermost local in place and counts one edit of
    /// the scope.
    pub fn mark_constant(&mut self, written: Value<'r>) {
        self.scope_edits += 1;
        let written = self.cx.region().alloc(written);
        if let Some(local) = self.last_local_mut() {
            local.constant = Some(written);
        }
    }

    /// The text of a name, or `_` for a name of another run.
    ///
    /// # Cost
    ///
    /// Copies the text of the name: linear in its length.
    pub fn text_of(&self, name: Name) -> String {
        self.texts
            .get(name.0 as usize)
            .cloned()
            .unwrap_or_else(|| "_".to_string())
    }

    /// The text of a name of the source.
    pub fn text(&self, sym: Symbol) -> &'s str {
        self.session.interner.get(sym)
    }

    /// Every name the run has made, by number. It is what the printer reads.
    pub fn name_texts(&self) -> &[String] {
        &self.texts
    }

    /// The context `names` as a printer writes it, with each name written
    /// by `text`, which reads [`Ctx::name_texts`]. Errors and names made of
    /// terms print many terms in one context, and some contexts in turn,
    /// so the last few are kept.
    ///
    /// # Cost
    ///
    /// Compares `names` with each kept context, at most the number the printer
    /// keeps, one comparison of the names each. On a miss it builds the context
    /// ([`lus_core::print::PrintScope::new`]), linear in the names, and drops
    /// the oldest.
    ///
    /// # Called by
    ///
    /// `crate::error::Ctx::print_hooked`.
    pub(crate) fn print_scope(
        &self,
        names: &[Name],
        text: &dyn Fn(Name) -> String,
    ) -> Rc<PrintScope> {
        let mut kept = self.print_scopes.borrow_mut();
        let found = kept.iter().position(|(held, _)| held.as_slice() == names);
        let entry = match found {
            Some(at) => kept.remove(at),
            None => (names.to_vec(), Rc::new(PrintScope::new(text, names))),
        };
        let scope = Rc::clone(&entry.1);
        kept.insert(0, entry);
        kept.truncate(PRINT_SCOPES);
        scope
    }

    // ---- origins -----------------------------------------------------------

    /// The origin of an expression, made once for each node.
    ///
    /// # Cost
    ///
    /// Constant: one lookup of the span of the node and one of its origin
    /// in the table of its tree. A node seen the first time makes one
    /// origin.
    pub fn origin_of_expr(&mut self, expr: ExprId) -> Origin {
        let span = self.ast().map_or(Span::empty(0), |ast| ast.expr_span(expr));
        let key = (self.tree_key(), NodeKind::Expr, index_of(expr.index()));
        self.origin(key, span)
    }

    /// The origin of a pattern, made once for each node.
    ///
    /// # Cost
    ///
    /// Constant: one lookup of the span of the node and one of its origin
    /// in the table of its tree. A node seen the first time makes one
    /// origin.
    pub fn origin_of_pat(&mut self, pat: PatId) -> Origin {
        let span = self.ast().map_or(Span::empty(0), |ast| ast.pat_span(pat));
        let key = (self.tree_key(), NodeKind::Pat, index_of(pat.index()));
        self.origin(key, span)
    }

    /// The origin of a statement, made once for each node.
    ///
    /// # Cost
    ///
    /// Constant: one lookup of the span of the node and one of its origin
    /// in the table of its tree. A node seen the first time makes one
    /// origin.
    pub fn origin_of_stmt(&mut self, stmt: StmtId) -> Origin {
        let span = self.ast().map_or(Span::empty(0), |ast| ast.stmt_span(stmt));
        let key = (self.tree_key(), NodeKind::Stmt, index_of(stmt.index()));
        self.origin(key, span)
    }

    /// An origin for a place of the source that is no node of its own, such as
    /// the name of a definition.
    ///
    /// # Cost
    ///
    /// Constant: it makes one new origin each time, never looked up.
    pub fn origin_of_span(&mut self, span: Span) -> Origin {
        self.new_origin(span)
    }

    /// Where an origin points. The origin of the checker, and one of another
    /// run, point at the definition being elaborated: the checker's names no
    /// place, so it must not be read as the first site of the table.
    ///
    /// # Cost
    ///
    /// Constant: one index into the table of origins.
    pub fn loc(&self, origin: Origin) -> Loc {
        if origin.is_checker() {
            return self.definition_loc();
        }
        match self.origins.get(origin_index(origin)) {
            Some(site) => site.loc,
            None => self.definition_loc(),
        }
    }

    /// The definition an origin was made in, when it was made in one. The
    /// checker's origin was made in none.
    ///
    /// # Cost
    ///
    /// Constant: two indexes.
    pub fn definition_of_origin(&self, origin: Origin) -> Option<&Definition> {
        if origin.is_checker() {
            return None;
        }
        let site = self.origins.get(origin_index(origin))?;
        let at = site.definition?;
        self.definitions.get(at as usize)
    }

    /// Where the definition being elaborated writes its name, which is where
    /// an error with no place of its own points.
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn definition_loc(&self) -> Loc {
        match self.definition() {
            Some(definition) => definition.loc,
            None => self.loc_of_span(Span::empty(0)),
        }
    }

    /// A place of the module being elaborated.
    ///
    /// # Cost
    ///
    /// Constant: one lookup of the module.
    pub fn loc_of_span(&self, span: Span) -> Loc {
        let file = self
            .session
            .module(self.module)
            .map_or(lus_diag::span::FileId::new(0), |module| module.file);
        Loc::new(file, span)
    }

    /// Where an expression is written.
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn expr_loc(&self, expr: ExprId) -> Loc {
        let span = self.ast().map_or(Span::empty(0), |ast| ast.expr_span(expr));
        self.loc_of_span(span)
    }

    /// The first part of the key of an origin: the module, and above it the
    /// number of the tree read in its place, so that a node of that tree and
    /// a node of the module's with the same index are two places.
    fn tree_key(&self) -> u32 {
        let tree = self.lowered.map_or(0, |(_, number, _)| number);
        self.module.index() | (tree << 16)
    }

    fn origin(&mut self, key: NodeKey, span: Span) -> Origin {
        if let Some(found) = self.origin_of.get(key) {
            return found;
        }
        let made = self.new_origin(span);
        if let Some(site) = self.origins.last_mut() {
            site.key = Some(key);
        }
        self.origin_of.insert(key, made);
        made
    }

    fn new_origin(&mut self, span: Span) -> Origin {
        let loc = self.loc_of_span(span);
        self.origins.push(OriginSite {
            loc,
            definition: self.definition,
            key: None,
        });
        // Zero is the origin of the checker, so the first site is number one.
        Origin(u32::try_from(self.origins.len()).unwrap_or(u32::MAX))
    }

    // ---- the locals --------------------------------------------------------

    /// How many binders are in scope.
    pub fn depth(&self) -> Lvl {
        self.depth
    }

    /// Every name in scope, the outermost first.
    pub fn locals(&self) -> &[Local<'r>] {
        &self.locals
    }

    /// The local at a place, to change in place, the change logged.
    fn local_mut(&mut self, at: usize) -> Option<&mut Local<'r>> {
        self.token_index.reread(at);
        self.kept_mut(at)
    }

    /// The same, for what a read of the local keeps with it, which says
    /// nothing new of the tokens it holds.
    fn kept_mut(&mut self, at: usize) -> Option<&mut Local<'r>> {
        let old = self.locals.get(at)?.clone();
        self.locals_log.push(LocalsUndo::Changed {
            at,
            local: Box::new(old),
        });
        self.locals.get_mut(at)
    }

    /// The innermost local, to change in place, the change logged.
    fn last_local_mut(&mut self) -> Option<&mut Local<'r>> {
        let at = self.locals.len().checked_sub(1)?;
        self.local_mut(at)
    }

    /// Takes the locals back to where `mark` changes had been logged.
    fn undo_locals(&mut self, mark: usize) {
        if self.locals_log.len() > mark {
            self.token_index.forget();
        }
        // The trace is looked for again from the lowest local that changed.
        let mut low = self.trace_seen;
        while self.locals_log.len() > mark {
            match self.locals_log.pop() {
                Some(LocalsUndo::Pushed) => {
                    self.locals.pop();
                    low = low.min(self.locals.len());
                }
                Some(LocalsUndo::Removed { at, locals }) => {
                    self.locals.truncate(at);
                    self.locals.extend(locals);
                    low = low.min(at);
                }
                Some(LocalsUndo::Changed { at, local }) => {
                    if let Some(slot) = self.locals.get_mut(at) {
                        *slot = *local;
                    }
                    low = low.min(at);
                }
                Some(LocalsUndo::Replaced(locals)) => {
                    self.locals = locals;
                    low = 0;
                }
                None => break,
            }
        }
        self.trace_seen = low;
    }

    /// The local at a place of the scope.
    pub fn local(&self, at: usize) -> Option<&Local<'r>> {
        self.locals.get(at)
    }

    /// How many names are in scope, which is what the caller gives back to
    /// [`Ctx::truncate_locals`].
    pub fn locals_len(&self) -> usize {
        self.locals.len()
    }

    /// The environment the locals in scope stand for.
    pub fn env(&self) -> &Env<'r> {
        &self.env
    }

    /// The names of the binders in scope, by level. It is made again only when
    /// the locals changed, because every equation keeps one.
    ///
    /// # Cost
    ///
    /// Constant when the locals have not changed since the last call: it shares
    /// the kept list. Otherwise linear in the locals in scope, once, and kept
    /// again. Every change to the locals empties the cache, so a loop that
    /// pushes a local and asks for the names each time pays the scope each
    /// time.
    ///
    /// # Called by
    ///
    /// [`Ctx::unify_at`].
    pub fn names(&mut self) -> Rc<[Name]> {
        if let Some(found) = &self.names {
            return Rc::clone(found);
        }
        let made: Rc<[Name]> = self
            .locals
            .iter()
            .filter(|local| local.kind.binds())
            .map(|local| local.name)
            .collect();
        self.names = Some(Rc::clone(&made));
        made
    }

    /// Brings a parameter or a pattern variable into scope and gives its
    /// level.
    ///
    /// # Cost
    ///
    /// One [`Ctx::holding`], which reads the class of the type of the binder
    /// ([`lus_core::class::class_of`]) under the types of the scope, and then
    /// the push of one local. The types of the scope are collected again after
    /// every push ([`Ctx::types_in_scope`]), so pushing `n` binders one after
    /// the other is a square of `n` in pointer copies. The push tells
    /// evaluation of a variable of the program
    /// ([`lus_core::eval::Cx::hold_in_program`]), linear in the variables of
    /// the program in scope.
    ///
    /// # Called by
    ///
    /// `crate::function::open_signature`, `crate::lambda::binders`,
    /// `crate::matching::walk`, `crate::inductive::parameters`,
    /// `crate::block::tupled`.
    pub fn push_bound(
        &mut self,
        sym: Option<Symbol>,
        name: Name,
        ty: Value<'r>,
        mark: Option<Mark>,
    ) -> Lvl {
        let level = self.depth;
        let Holding {
            in_program,
            tracked,
            once,
        } = self.holding(&ty, mark);
        self.push(Local {
            bound_erased: false,
            moved_in: false,
            given_back: false,
            sym,
            name,
            level,
            ty,
            mark,
            kind: LocalKind::Bound,
            anonymous: None,
            key: false,
            known: false,
            constant: None,
            in_program,
            in_hand: in_program,
            tracked,
            once,
            env_before: self.env,
            pushed: 0,
            scope: None,
            kept: crate::tokens::Kept::default(),
            written_at: None,
        });
        level
    }

    /// What a type that is an `Equal` computes to, by the table of `lang.md`
    /// 1.5, where a function, a tuple, a call or a field meets it; `None`
    /// for any other type, and for an `Equal` that does not compute.
    ///
    /// # Cost
    ///
    /// One force of the type, and where it is an `Equal` one
    /// [`lus_core::equality::unfold_eq`].
    pub fn unfold_equality(&mut self, ty: &Value<'r>) -> Elab<'r, Option<Value<'r>>> {
        let forced = self.force(ty)?;
        let Value::TypeCon(id, args, ..) = forced else {
            return Ok(None);
        };
        if self.cx.signature().builtins().type_con(Known::PreludeEqual) != Some(id) {
            return Ok(None);
        }
        let [ty, left, right] = args.as_slice() else {
            return Ok(None);
        };
        let (ty, left, right) = (*ty, *left, *right);
        let names = [
            self.made_name("to"),
            self.made_name("back"),
            self.made_name("p"),
            self.made_name("q"),
        ];
        let depth = self.depth();
        let types = Some(self.types_in_scope());
        let cx = self.cx_mut();
        Ok(cx.with_scope_types(types, depth, |cx| {
            lus_core::equality::unfold_eq(cx, depth, (&ty, &left, &right), names, 0)
        })?)
    }

    /// What a `match` the checker writes holds of its scrutinee: the type of
    /// the scrutinee where it is a claim, written where the `match` stands,
    /// and `None` where it is not (`lang.md` 1.5).
    ///
    /// # Cost
    ///
    /// One [`Ctx::is_claim`], and where it is one a quote of the type.
    pub fn of_proof(&mut self, ty: &Value<'r>) -> Elab<'r, Option<TermId>> {
        match self.is_claim(ty) {
            true => Ok(Some(self.quote(ty)?)),
            false => Ok(None),
        }
    }

    /// Whether a type in scope is a claim (rule 4 of `lang.md` 1.3). A type
    /// that cannot be read is no claim.
    ///
    /// # Cost
    ///
    /// The types of the scope read once, and one
    /// [`lus_core::class::is_claim`].
    pub fn is_claim(&self, ty: &Value<'r>) -> bool {
        let types = self.types_in_scope();
        lus_core::class::is_claim(&self.cx, ClassLocals::Types(&types), ty).unwrap_or(false)
    }

    /// How a binder that comes into scope here holds its value
    /// (`lang.md` 1.1 and 1.2).
    ///
    /// It is a variable of the program when it stands where the program
    /// runs, in a function that runs, and is held at `linear` or `free`
    /// (`lang.md` 2.15). It is a token when it is declared `tracked`, by its
    /// mark or by the class of its type, and a tracked function holds a
    /// binder declared `linear` so too. An erased position and an erased function
    /// hold every binder at `ghost`. A type whose class is not known yet counts
    /// as `linear`.
    fn holding(&self, ty: &Value<'r>, mark: Option<Mark>) -> Holding {
        let none = Holding::default();
        if self.position == Position::Erased || mark == Some(Mark::Erased) {
            return none;
        }
        let token = Holding {
            tracked: true,
            ..none
        };
        if mark == Some(Mark::Tracked) {
            return token;
        }
        if !self.body_runs && !self.body_tracked {
            return none;
        }
        let types = self.types_in_scope();
        match lus_core::class::class_of(&self.cx, ClassLocals::Types(&types), ty) {
            Ok(Class4::Zero) => none,
            Ok(Class4::Tracked) => token,
            Ok(Class4::One | Class4::Unknown) if self.body_tracked => token,
            Ok(Class4::One | Class4::Unknown) => Holding {
                in_program: self.body_runs,
                once: true,
                ..none
            },
            Ok(Class4::Many) | Err(_) => Holding {
                in_program: self.body_runs,
                ..none
            },
        }
    }

    /// Whether a term here is erased: it stands in an erased position, or in
    /// the body of an erased function, which is one (`lang.md` 1.1).
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn stands_erased(&self) -> bool {
        self.position == Position::Erased || (!self.body_runs && !self.body_tracked)
    }

    /// Whether the body being elaborated is one that runs and is no tracked
    /// function, at a position that runs.
    pub fn in_running_body(&self) -> bool {
        self.body_runs && !self.body_tracked && self.position == Position::Runtime
    }

    /// Says whether the body being elaborated is the body of a function
    /// that runs, and gives what was said before, which the caller puts
    /// back.
    pub fn set_body_runs(&mut self, runs: bool) -> bool {
        std::mem::replace(&mut self.body_runs, runs)
    }

    /// Says where the parameters of the signature whose result is being read
    /// stand among the locals, from the first to past the last, and gives
    /// what was said before, which the caller puts back. A bare entry of the
    /// tuple type of a result names one of them (`lang.md` 2.5).
    pub fn set_parameters(&mut self, range: Option<(usize, usize)>) -> Option<(usize, usize)> {
        std::mem::replace(&mut self.parameters, range)
    }

    /// Where the parameters of the signature whose result is being read
    /// stand among the locals, when a result is being read.
    pub fn parameters(&self) -> Option<(usize, usize)> {
        self.parameters
    }

    /// Tells evaluation again which variables in scope are variables of the
    /// program, after the scope changed as a whole.
    fn tell_program(&mut self) {
        self.cx.leave_program(Lvl(0));
        for local in &self.locals {
            if local.in_program && !local.known {
                self.cx.hold_in_program(local.level);
            }
        }
    }

    /// Brings a transparent binding into scope and gives its level. The
    /// environment holds its value, so every use of the name unfolds to it.
    ///
    /// # Cost
    ///
    /// As [`Ctx::push_bound`]: one [`lus_core::class::class_of`] of the type,
    /// and one push; the value goes into the environment as it is.
    ///
    /// # Called by
    ///
    /// `crate::block::bring`, `crate::call::type_of_default`,
    /// `crate::changes::bind_rebinds`, `crate::hoist::one_value`.
    pub fn push_defined(
        &mut self,
        sym: Option<Symbol>,
        name: Name,
        ty: Value<'r>,
        value: Value<'r>,
    ) -> Lvl {
        let level = self.depth;
        let Holding { tracked, once, .. } = self.holding(&ty, None);
        self.push(Local {
            bound_erased: false,
            moved_in: false,
            given_back: false,
            sym,
            name,
            level,
            ty,
            mark: None,
            kind: LocalKind::Defined(value),
            anonymous: None,
            key: false,
            known: false,
            constant: None,
            in_program: false,
            in_hand: false,
            tracked,
            once,
            env_before: self.env,
            pushed: 0,
            scope: None,
            kept: crate::tokens::Kept::default(),
            written_at: None,
        });
        level
    }

    /// Brings the self name of a function into scope.
    ///
    /// # Cost
    ///
    /// Constant, besides the push of one local ([`Ctx::push_bound`] says what
    /// the push costs).
    ///
    /// # Called by
    ///
    /// `crate::fix::infer_fix`, `crate::function::infer_function_of_class`,
    /// `crate::inductive::type_body`.
    pub fn push_self_function(
        &mut self,
        sym: Option<Symbol>,
        name: Name,
        ty: Value<'r>,
        what: SelfFunction,
    ) -> Lvl {
        let level = self.depth;
        self.push(Local {
            bound_erased: false,
            moved_in: false,
            given_back: false,
            sym,
            name,
            level,
            ty,
            mark: None,
            kind: LocalKind::SelfFunction(what),
            anonymous: None,
            key: false,
            known: false,
            constant: None,
            in_program: false,
            in_hand: false,
            tracked: false,
            once: false,
            env_before: self.env,
            pushed: 0,
            scope: None,
            kept: crate::tokens::Kept::default(),
            written_at: None,
        });
        level
    }

    /// Brings the name of a `loop` into scope and gives its level. The name is
    /// only legal as the callee of a call (`lang.md` 2.14); its type is the
    /// function type of the loop, so a call of it is checked as any call.
    ///
    /// # Cost
    ///
    /// Constant, besides the push of one local ([`Ctx::push_bound`] says what
    /// the push costs).
    ///
    /// # Called by
    ///
    /// `crate::loops::fix_term`.
    pub fn push_self_loop(
        &mut self,
        sym: Option<Symbol>,
        name: Name,
        ty: Value<'r>,
        data: SelfLoopData<'r>,
    ) -> Lvl {
        let level = self.depth;
        self.push(Local {
            bound_erased: false,
            moved_in: false,
            given_back: false,
            sym,
            name,
            level,
            ty,
            mark: None,
            kind: LocalKind::SelfLoop(Rc::new(data)),
            anonymous: None,
            key: false,
            known: false,
            constant: None,
            in_program: false,
            in_hand: false,
            tracked: false,
            once: false,
            env_before: self.env,
            pushed: 0,
            scope: None,
            kept: crate::tokens::Kept::default(),
            written_at: None,
        });
        level
    }

    /// Brings a name a block binds from a module into scope. It takes no
    /// level: the resolver reads it, and no term holds it.
    ///
    /// # Cost
    ///
    /// Constant: the local takes no level, so the environment and the depth do
    /// not change; the cached names and types of the scope are emptied.
    ///
    /// # Called by
    ///
    /// `crate::names::bind_module`.
    pub fn push_from_module(&mut self, sym: Symbol, name: Name, target: FromModule) {
        let level = self.depth;
        self.push(Local {
            bound_erased: false,
            moved_in: false,
            given_back: false,
            sym: Some(sym),
            name,
            level,
            ty: Value::Sort(LevelId::new(0), SortClass::Any),
            mark: None,
            kind: LocalKind::FromModule(target),
            anonymous: None,
            key: false,
            known: false,
            constant: None,
            in_program: false,
            in_hand: false,
            tracked: false,
            once: false,
            env_before: self.env,
            pushed: 0,
            scope: None,
            kept: crate::tokens::Kept::default(),
            written_at: None,
        });
    }

    /// Says where the innermost local comes from, when it has no name and
    /// holds a fact a hole may read (`lang.md` 3.1).
    ///
    /// # Cost
    ///
    /// Constant: one edit of the innermost local.
    pub fn set_anonymous(&mut self, origin: Anonymous) {
        self.scope_edits += 1;
        if let Some(local) = self.last_local_mut() {
            local.anonymous = Some(origin);
        }
    }

    /// Gives the local at a level the name the source wrote for the token it
    /// now holds: the source reaches it by that name from here on
    /// (`lang.md` 4.6). The local is marked given back, which no block reads
    /// as a write of that name.
    ///
    /// # Cost
    ///
    /// A scan of the locals from the innermost for the one that binds the
    /// level: linear in the locals above it.
    pub fn reached_by(&mut self, level: Lvl, sym: Symbol) {
        self.scope_edits += 1;
        if let Some(local) = self
            .locals
            .iter_mut()
            .rev()
            .find(|local| local.kind.binds() && local.level == level)
        {
            local.sym = Some(sym);
            local.given_back = true;
        }
    }

    /// Says where the local at a level comes from, as
    /// [`Ctx::set_anonymous`] says it of the innermost one.
    ///
    /// # Cost
    ///
    /// A scan of the locals from the innermost for the one that binds the
    /// level: linear in the locals above it.
    pub fn set_anonymous_at(&mut self, level: Lvl, origin: Anonymous) {
        self.scope_edits += 1;
        if let Some(local) = self
            .locals
            .iter_mut()
            .rev()
            .find(|local| local.kind.binds() && local.level == level)
        {
            local.anonymous = Some(origin);
        }
    }

    /// How many rebinds are noted, for [`Ctx::take_rebinds`].
    pub fn changes_mark(&self) -> usize {
        self.rebinds.len()
    }

    /// Notes what the statement being elaborated rebinds after it.
    pub fn note_rebind(&mut self, rebind: crate::changes::Rebind<'r>) {
        self.rebinds.push(rebind);
    }

    /// The rebinds noted since `from`, taken out.
    ///
    /// # Cost
    ///
    /// Constant besides moving the entries taken out: linear in them.
    pub fn take_rebinds(&mut self, from: usize) -> Vec<crate::changes::Rebind<'r>> {
        if from >= self.rebinds.len() {
            return Vec::new();
        }
        self.rebinds.split_off(from)
    }

    /// Notes a local whose new value is not bound where the checker goes
    /// on.
    pub fn note_stale(&mut self, stale: Stale) {
        self.stale.push(stale);
    }

    /// The stale entries of that kind, taken out.
    ///
    /// # Cost
    ///
    /// Linear in the stale entries: it sorts them into two lists by kind.
    ///
    /// # Called by
    ///
    /// `crate::block::check_block`, `crate::matching::body_of`,
    /// `crate::matching::branches_done`.
    pub fn take_stale(&mut self, kind: StaleKind) -> Vec<Stale> {
        let (taken, kept) = std::mem::take(&mut self.stale)
            .into_iter()
            .partition(|stale| stale.kind == kind);
        self.stale = kept;
        taken
    }

    /// Refuses a read of the local at that level when a change not bound
    /// here made it.
    ///
    /// # Cost
    ///
    /// Linear in the stale entries.
    ///
    /// # Called by
    ///
    /// [`Ctx::local_use`].
    pub fn read_of_local(&self, level: Lvl, origin: Origin) -> Elab<'r, ()> {
        // A branch's change is not on the path of the branches after it.
        let mut live = self
            .stale
            .iter()
            .filter(|stale| stale.kind != StaleKind::Branch);
        let found = live.find(|stale| stale.local == level);
        // No source reaches it: see `block::statements_in_scope`.
        match found {
            Some(stale) => Err(crate::block::unbound_change(self.loc(origin), stale.why)),
            None => Ok(()),
        }
    }

    /// The locals whose records a rebind opened after there were `count`
    /// locals in scope.
    ///
    /// # Cost
    ///
    /// Linear in the opened records, times the locals already found: the found
    /// list is searched for each.
    ///
    /// # Called by
    ///
    /// `crate::block::written_outside`.
    pub fn opened_since(&self, len: usize) -> Vec<Lvl> {
        let mut found: Vec<Lvl> = Vec::new();
        for (here, opened) in &self.opened {
            if *here > len && !found.contains(&opened.local) {
                found.push(opened.local);
            }
        }
        found
    }

    /// Every stale entry, for a caller that elaborates again from here.
    ///
    /// # Cost
    ///
    /// Linear in the stale entries: it copies the list.
    pub fn stale_now(&self) -> Vec<Stale> {
        self.stale.clone()
    }

    /// Puts back the stale entries a caller saved.
    pub fn set_stale(&mut self, stale: Vec<Stale>) {
        self.stale = stale;
    }

    /// Leaves a scope: every local past `count` goes away, and so does every
    /// record a rebind opened inside it (`lang.md` 2.10).
    ///
    /// # Cost
    ///
    /// Linear in what leaves: it filters the opened records and the uses of
    /// tokens (each a scan of the whole list, not only of what leaves), drops
    /// the locals past `count`, and tells evaluation which variables stay of the
    /// program ([`lus_core::eval::Cx::leave_program`], linear in the variables
    /// of the program). The environment and the depth come back with one copy
    /// of the environment kept in the first local to go.
    ///
    /// # Called by
    ///
    /// `crate::block::check_block`, `crate::block::in_front`,
    /// `crate::block::tupled`, `crate::cases::with_split_local`.
    pub fn truncate_locals(&mut self, len: usize) {
        // A record opened at a depth belongs to the scope that is at that
        // depth, and leaves with the local it follows: `<=` keeps the one a
        // rebind just before this scope opened.
        let opened = self.opened.len();
        self.opened.retain(|(outer, _)| *outer <= len);
        if self.opened.len() != opened {
            self.scope_edits += 1;
        }
        if self.locals.len() <= len {
            return;
        }
        // A local pushed at `count` from now on is one the trace has not seen:
        // the tuple a `match` leaves stands where its branches' locals stood.
        self.trace_seen = self.trace_seen.min(len);
        if let Some(local) = self.locals.get(len) {
            self.env = local.env_before;
            self.depth = Lvl(self.env.len());
        }
        let removed: Vec<Local> = self.locals.drain(len..).collect();
        self.locals_log.push(LocalsUndo::Removed {
            at: len,
            locals: removed,
        });
        self.token_index.cut_at(len);
        self.names = None;
        self.scope_types.borrow_mut().cut(len, self.depth);
        self.cx.leave_program(self.depth);
        self.cx.drop_names_from(self.depth);
        // A use of a local that is gone says nothing of the one that takes
        // its level next.
        let depth = self.depth;
        let uses = self.token_uses.len();
        self.token_uses.retain(|used| used.root < depth);
        if self.token_uses.len() != uses {
            self.token_index.forget();
        }
    }

    /// Whether this use of what is kept is one that is tried against a new
    /// read (see [`crate::tokens::Tries`]).
    pub(crate) fn tried(&self) -> bool {
        self.tries.tried()
    }

    /// What the search kept of the local at a place of the scope.
    pub(crate) fn kept(&self, at: usize) -> Option<&crate::tokens::Kept<'r>> {
        self.locals.get(at).map(|local| &local.kept)
    }

    /// Keeps what the search read under the local at a place of the scope,
    /// when that local is still the one that was read.
    ///
    /// # Cost
    ///
    /// Constant besides `keep`, which it runs once on the local when that local
    /// is still the one that was read.
    pub(crate) fn keep(
        &mut self,
        at: usize,
        pushed: u64,
        keep: impl FnOnce(&mut crate::tokens::Kept<'r>),
    ) {
        if self
            .locals
            .get(at)
            .is_some_and(|local| local.pushed == pushed)
            && let Some(local) = self.kept_mut(at)
        {
            keep(&mut local.kept);
        }
    }

    /// The type of every binder in scope, the outermost first: what the
    /// class of a type of this scope is read under.
    ///
    /// # Cost
    ///
    /// One pointer copy of the type of each local that binds pushed since the
    /// last call, kept until the locals are cut below them or change
    /// otherwise: constant per statement in a body that only grows. A caller
    /// that still holds the list when it grows makes it copied once.
    pub fn types_in_scope(&self) -> Rc<Vec<Value<'r>>> {
        let mut cache = self.scope_types.borrow_mut();
        if cache.locals > self.locals.len() {
            *cache = ScopeTypes::default();
        }
        if let Some(pushed) = self.locals.get(cache.locals..)
            && !pushed.is_empty()
        {
            let types = Rc::make_mut(&mut cache.types);
            types.extend(
                pushed
                    .iter()
                    .filter(|local| local.kind.binds())
                    .map(|local| local.ty),
            );
            cache.locals = self.locals.len();
        }
        Rc::clone(&cache.types)
    }

    /// A local that is a name for a value: erased, defined as the value, so
    /// that every view of the scope reads the value, and an argument of every
    /// meta made after it, so that a solution is written with the name
    /// (`lang.md` 4.2).
    ///
    /// # Cost
    ///
    /// That of [`Ctx::push_defined`] and [`lus_core::eval::Cx::set_name`].
    ///
    /// # Called by
    ///
    /// [`crate::indices::name_the_indices`].
    pub fn push_named(&mut self, name: Name, ty: Value<'r>, value: Value<'r>) -> Lvl {
        let level = self.push_defined(None, name, ty, value);
        self.mark_erased();
        self.cx.set_name(level, value);
        if let Some(node) = self.locals.last().and_then(|local| local.scope) {
            self.cx.metas_mut().amend_scope(node, None, true);
        }
        level
    }

    /// The node of the innermost binder in scope, `None` with none.
    ///
    /// # Cost
    ///
    /// A walk back over the locals that bind nothing at the end of the
    /// scope, which are names of modules: constant in practice.
    fn scope_node(&self) -> Option<ScopeId> {
        self.locals
            .iter()
            .rev()
            .find(|local| local.kind.binds())
            .and_then(|local| local.scope)
    }

    /// The scope as it stands here, but for the locals, which a checkpoint
    /// takes back by its log.
    fn scope_but_locals(&self) -> Scope<'r> {
        Scope {
            locals: Vec::new(),
            opened: self.opened.clone(),
            env: self.env,
            depth: self.depth,
            defs: self.cx.save_defs(),
            position: self.position,
            erased_as: self.erased_as,
            uses: self.token_uses.clone(),
        }
    }

    /// The scope as it stands here.
    ///
    /// # Cost
    ///
    /// Copies the whole scope: every local with its type and its kept tokens,
    /// every opened record, every use of a token, and the stack of local
    /// definitions ([`lus_core::eval::Cx::save_defs`]). Linear in all of them,
    /// each time.
    ///
    /// # Called by
    ///
    /// [`Ctx::enter_scope`], [`Ctx::checkpoint`], `crate::call::match_with`,
    /// `crate::expr::computed_value`, `crate::literal::deferred`.
    pub fn scope(&self) -> Scope<'r> {
        Scope {
            locals: self.locals.clone(),
            opened: self.opened.clone(),
            env: self.env,
            depth: self.depth,
            defs: self.cx.save_defs(),
            position: self.position,
            erased_as: self.erased_as,
            uses: self.token_uses.clone(),
        }
    }

    /// Goes into a scope and gives back the one that was, which the caller
    /// puts back.
    ///
    /// # Cost
    ///
    /// One [`Ctx::scope`] of the scope that is left (a copy of it, to give
    /// back), a swap of the stack of definitions, and then
    /// [`Ctx::tell_program`], which tells evaluation about each variable of the
    /// program again: a square of the variables of the program, since each is
    /// added with a filter of the list. Called twice for every decision of a
    /// hole at the end of a definition.
    ///
    /// # Called by
    ///
    /// [`Ctx::decide_hole_turns`], [`Ctx::ask_at`],
    /// `crate::constant::settle_one`, `crate::equal_types::settle`,
    /// `crate::literal::settle`.
    pub fn enter_scope(&mut self, scope: Scope<'r>) -> Scope<'r> {
        let was = self.scope();
        let old = std::mem::replace(&mut self.locals, scope.locals);
        self.locals_log.push(LocalsUndo::Replaced(old));
        self.opened = scope.opened;
        self.env = scope.env;
        self.depth = scope.depth;
        self.position = scope.position;
        self.erased_as = scope.erased_as;
        self.token_uses = scope.uses;
        self.token_index.forget();
        self.cx.swap_defs(scope.defs);
        self.names = None;
        self.scope_types.replace(ScopeTypes::default());
        self.tell_program();
        was
    }

    /// Puts the scope away for a decision of a hole, which reads its goal
    /// under the binders it is closed over, by levels of their own: the
    /// locals, the opened records, the uses of tokens, the definitions of the
    /// branches and the variables of the program. [`Ctx::put_back`] puts
    /// them back as they stood. Nothing in between reads or changes the
    /// locals, so, unlike [`Ctx::enter_scope`], nothing is copied or logged:
    /// a decision in a long body does not keep a copy of its scope for the
    /// rest of the definition.
    ///
    /// # Cost
    ///
    /// Constant: it moves what it puts away.
    ///
    /// # Called by
    ///
    /// [`Ctx::decide_hole_turns`], [`Ctx::ask_at`].
    fn put_aside(&mut self) -> Aside<'r> {
        Aside {
            locals: std::mem::take(&mut self.locals),
            opened: std::mem::take(&mut self.opened),
            env: std::mem::take(&mut self.env),
            depth: std::mem::replace(&mut self.depth, Lvl(0)),
            uses: std::mem::take(&mut self.token_uses),
            defs: self.cx.swap_defs(SavedDefs::default()),
            program: self.cx.take_program(),
            names: self.names.take(),
            types: self.scope_types.replace(ScopeTypes::default()),
        }
    }

    /// Puts back what [`Ctx::put_aside`] put away.
    ///
    /// # Cost
    ///
    /// Constant, but for the definitions of the branches the decision may
    /// have given, which it drops.
    fn put_back(&mut self, aside: Aside<'r>) {
        self.locals = aside.locals;
        self.opened = aside.opened;
        self.env = aside.env;
        self.depth = aside.depth;
        self.token_uses = aside.uses;
        self.cx.swap_defs(aside.defs);
        self.cx.give_program(aside.program);
        self.names = aside.names;
        self.scope_types.replace(aside.types);
    }

    /// Drops every local. A definition starts with none.
    ///
    /// # Cost
    ///
    /// Linear in what it drops: the locals, the opened records, the uses of
    /// tokens, the requests, and the kept reads of the scope.
    pub fn clear_locals(&mut self) {
        let old = std::mem::take(&mut self.locals);
        self.locals_log.push(LocalsUndo::Replaced(old));
        self.hole_reads.clear();
        self.scope_read = None;
        self.holes_tried.clear();
        // No local of the definition before this one comes back.
        self.binder_types.clear();
        self.opened.clear();
        self.token_uses.clear();
        self.token_index.forget();
        self.requests.clear();
        self.builds = 0;
        self.building.clear();
        self.request_floor = 0;
        self.branch_uses.clear();
        self.meets.clear();
        self.env = Env::empty();
        self.depth = Lvl(0);
        self.names = None;
        self.scope_types.replace(ScopeTypes::default());
        self.cx.leave_program(Lvl(0));
    }

    // ---- the tokens --------------------------------------------------------

    /// Says that the body being elaborated is, or is not, the body of a
    /// tracked function, and that its binders start after the locals in
    /// scope here. It gives what was said before, which the caller puts
    /// back with [`Ctx::leave_body`].
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn enter_body(&mut self, tracked: bool) -> (bool, usize, bool) {
        let was = (self.body_tracked, self.body_first, self.in_body);
        self.body_tracked = tracked;
        // A body read to find what it takes of the scope around it sees
        // the tokens there; any body inside it does not.
        if !std::mem::take(&mut self.sees_outside) {
            self.body_first = self.locals.len();
        }
        self.in_body = true;
        was
    }

    /// Puts back what [`Ctx::enter_body`] gave.
    pub fn leave_body(&mut self, (tracked, first, in_body): (bool, usize, bool)) {
        self.body_tracked = tracked;
        self.body_first = first;
        self.in_body = in_body;
    }

    /// Says that the binding of a block named `name` has the `type` `id` as
    /// its value.
    pub fn name_type_def(&mut self, id: TypeDefId, name: Symbol) {
        self.type_names.insert(id, name);
    }

    /// The name of the binding whose value is the `type` `id`, when it is
    /// one.
    pub fn type_def_name(&self, id: TypeDefId) -> Option<Symbol> {
        self.type_names.get(&id).copied()
    }

    /// Whether the term being elaborated stands outside every function, loop
    /// and lambda: in the value of a top-level definition, where nothing runs
    /// (`lang.md` 2.2).
    pub fn at_top_level(&self) -> bool {
        !self.in_body
    }

    /// How many locals were in scope where the innermost function body
    /// starts. The search looks at the ones after them (`lang.md` 2.5).
    pub fn body_first(&self) -> usize {
        self.body_first
    }

    /// Starts reading which tokens of the scope below `start` the next body
    /// takes, and gives what was read before, which [`Ctx::collected_kept`]
    /// puts back.
    ///
    /// # Cost
    ///
    /// Constant time.
    pub fn collect_kept(&mut self, start: Lvl) -> Option<KeptTaken> {
        self.sees_outside = true;
        self.kept_taken.replace(KeptTaken {
            start,
            taken: Vec::new(),
        })
    }

    /// The tokens read since [`Ctx::collect_kept`], in the order the body
    /// first took them, with what was read before put back.
    pub fn collected_kept(&mut self, before: Option<KeptTaken>) -> Vec<(Lvl, Vec<u32>)> {
        self.sees_outside = false;
        let read = std::mem::replace(&mut self.kept_taken, before);
        read.map(|read| read.taken).unwrap_or_default()
    }

    /// Notes that the body used the token at `root` and the fields
    /// numbered `steps`, where the tokens a body takes of the scope around it are
    /// being read.
    ///
    /// # Cost
    ///
    /// One copy of `steps` and a scan of the tokens noted so far: linear in
    /// them.
    pub fn note_kept_taken(&mut self, root: Lvl, steps: &[u32]) {
        let Some(read) = self.kept_taken.as_mut() else {
            return;
        };
        if root >= read.start {
            return;
        }
        let one = (root, steps.to_vec());
        if !read.taken.contains(&one) {
            read.taken.push(one);
        }
    }

    /// How many locals were in scope where the trace was last looked for,
    /// or where the scope last went back below that, whichever is less.
    pub fn trace_seen(&self) -> usize {
        self.trace_seen.min(self.locals.len())
    }

    /// Notes that the trace was looked for with this many locals in scope.
    pub fn set_trace_seen(&mut self, len: usize) {
        self.trace_seen = len;
    }

    /// Says how the local at a level holds its value, for the search: as a
    /// token, as a value used once that may hold one, or as neither. A field
    /// that a pattern binds is held as the value it comes out of holds it
    /// (the table of `lang.md` 2.4).
    ///
    /// # Cost
    ///
    /// A scan of the locals from the innermost for the one that binds the
    /// level: linear in the locals above it.
    ///
    /// # Called by
    ///
    /// `crate::matching::open_token`, `crate::matching::hold_fields`,
    /// `crate::unify::Unifier::hold`.
    pub fn set_held(&mut self, level: Lvl, tracked: bool, once: bool) {
        if let Some(local) = self
            .locals
            .iter_mut()
            .rev()
            .find(|local| local.kind.binds() && local.level == level)
        {
            local.tracked = tracked;
            local.once = once;
            if tracked {
                self.tokens_made = self.tokens_made.saturating_add(1);
            }
        }
    }

    /// Holds the local at a level out of the program: a field that a pattern
    /// binds in a value held `tracked` is a token or is held at `ghost`,
    /// whatever its declared class (the table of `lang.md` 2.4).
    ///
    /// # Cost
    ///
    /// A scan for the local, then [`lus_core::eval::Cx::leave_program`] and one
    /// [`lus_core::eval::Cx::hold_in_program`] for each local of the program
    /// above it: a square of those in the worst case.
    ///
    /// # Called by
    ///
    /// `crate::matching::open_token`, `crate::matching::hold_fields`.
    pub fn hold_out_of_program(&mut self, level: Lvl) {
        if let Some(local) = self
            .locals
            .iter_mut()
            .rev()
            .find(|local| local.kind.binds() && local.level == level)
        {
            local.in_program = false;
            local.in_hand = false;
        }
        self.cx.leave_program(level);
        for local in &self.locals {
            if local.kind.binds() && local.level.0 > level.0 && local.in_program && !local.known {
                self.cx.hold_in_program(local.level);
            }
        }
    }

    /// The local that binds a level.
    ///
    /// # Cost
    ///
    /// A scan of the locals from the innermost for the one that binds the
    /// level: linear in the locals above it.
    pub fn local_at(&self, level: Lvl) -> Option<&Local<'r>> {
        self.locals
            .iter()
            .rev()
            .find(|local| local.kind.binds() && local.level == level)
    }

    /// Says where a token, or a value that holds tokens, went.
    pub fn note_token_use(&mut self, used: TokenUse) {
        self.token_uses.push(used);
    }

    /// Where each token of the scope that was used went, oldest first.
    pub fn token_uses(&self) -> &[TokenUse] {
        &self.token_uses
    }

    /// How many uses are noted: where a branch starts noting its own.
    pub fn token_uses_len(&self) -> usize {
        self.token_uses.len()
    }

    /// Takes the index of the tokens out, for a read that needs the context
    /// whole; [`Ctx::put_token_index`] puts it back.
    pub(crate) fn take_token_index(&mut self) -> crate::tokens::scope::Index {
        std::mem::take(&mut self.token_index)
    }

    /// Puts the index of the tokens back.
    pub(crate) fn put_token_index(&mut self, index: crate::tokens::scope::Index) {
        self.token_index = index;
    }

    /// Takes out the uses noted since `from`: what one branch used, which
    /// the branch after it does not see (`lang.md` 2.6).
    ///
    /// # Cost
    ///
    /// Linear in the uses taken: it moves them out.
    pub fn take_token_uses(&mut self, from: usize) -> Vec<TokenUse> {
        if from >= self.token_uses.len() {
            return Vec::new();
        }
        self.token_index.forget();
        self.token_uses.split_off(from)
    }

    /// Says who took the tokens used since `from`: the call or the
    /// constructor whose binder they were written for.
    ///
    /// # Cost
    ///
    /// Linear in the uses noted since `from`; each that has no taker gets a
    /// copy of `by`.
    pub fn token_uses_went_to(&mut self, from: usize, by: &By) {
        for used in self.token_uses.iter_mut().skip(from) {
            if used.by.is_none() {
                used.by = Some(by.clone());
            }
        }
    }

    /// Keeps a request for a token that waits for the end of its statement
    /// (`lang.md` 4.6).
    pub fn push_request(&mut self, request: crate::tokens::Request<'r>) {
        self.requests.push(request);
    }

    /// The requests that wait.
    pub fn waiting_requests(&self) -> &[crate::tokens::Request<'r>] {
        &self.requests
    }

    /// Lets every request that waits see the locals from `from` on: what a
    /// move of the checker brings into scope after the request was made is
    /// a candidate for it (`lang.md` 4.6).
    ///
    /// # Cost
    ///
    /// Linear in the requests that wait.
    pub fn requests_see_from(&mut self, from: usize) {
        for request in &mut self.requests {
            if request.after.is_none() {
                request.after = Some(from);
            }
        }
    }

    /// How many requests wait: where a statement or a block starts making
    /// its own.
    pub fn requests_len(&self) -> usize {
        self.requests.len()
    }

    /// Takes out the requests made since `from`.
    ///
    /// # Cost
    ///
    /// Linear in the requests taken: it moves them out.
    pub fn take_requests(&mut self, from: usize) -> Vec<crate::tokens::Request<'r>> {
        if from >= self.requests.len() {
            return Vec::new();
        }
        self.requests.split_off(from)
    }

    /// Where the requests of the block being elaborated start.
    pub fn request_floor(&self) -> usize {
        self.request_floor
    }

    /// Says where the requests of the block being elaborated start, and
    /// gives what was said before, which the caller puts back.
    pub fn set_request_floor(&mut self, floor: usize) -> usize {
        std::mem::replace(&mut self.request_floor, floor)
    }

    /// Starts a `match`: each of its branches notes what it used of the
    /// tokens around it apart from the others.
    pub fn enter_branches(&mut self) {
        self.branch_uses.push(Vec::new());
    }

    /// Ends one branch that started with `from` uses noted: what it used is
    /// set aside, so that the branch after it starts as this one did
    /// (`lang.md` 2.6).
    ///
    /// # Cost
    ///
    /// Linear in the uses the branch noted.
    pub fn leave_branch_uses(&mut self, from: usize) {
        let own = self.take_token_uses(from);
        match self.branch_uses.last_mut() {
            Some(kept) => kept.extend(own),
            None => self.token_uses.extend(own),
        }
    }

    /// Ends a `match`: the branches use the same tokens, so what any of them
    /// used is used after it (`lang.md` 2.6).
    ///
    /// # Cost
    ///
    /// Linear in the uses the branches made, times the uses already known: each
    /// is looked up in the list by a scan.
    pub fn leave_branches(&mut self) {
        let Some(kept) = self.branch_uses.pop() else {
            return;
        };
        // What a branch used of its own locals ended with it.
        let depth = self.depth;
        for used in kept.into_iter().filter(|used| used.root < depth) {
            let known = self
                .token_uses
                .iter()
                .any(|one| one.root == used.root && one.fields == used.fields);
            if !known {
                self.token_uses.push(used);
            }
        }
    }

    /// Notes the copies of the body of a row reached on two paths, for the
    /// backend to lower as one block (`lang.md` 2.6).
    pub(crate) fn note_join(&mut self, copies: Vec<TermId>, params: u32) {
        if copies.len() >= 2 {
            self.joins.push((copies, params));
        }
    }

    /// The copies noted since the last call, taken out.
    pub fn take_joins(&mut self) -> Vec<(Vec<TermId>, u32)> {
        std::mem::take(&mut self.joins)
    }

    /// Keeps the copies of the body of `global`, as its body holds them.
    pub(crate) fn keep_joins(&mut self, global: GlobalId, joins: Joins) {
        if !joins.is_empty() {
            self.joins_of.push((global, joins));
        }
    }

    /// Follows the copies kept of `global` into its body written anew, as
    /// `new`, a rewrite of `old` that keeps its shape: the levels renamed.
    ///
    /// # Cost
    ///
    /// A scan of the globals with copies kept, and one
    /// `crate::matching::joins_after` over the copies of `global`.
    pub(crate) fn body_moved(&mut self, global: GlobalId, old: TermId, new: TermId) {
        if old == new {
            return;
        }
        let Some(at) = self.joins_of.iter().position(|(found, _)| *found == global) else {
            return;
        };
        let joins = std::mem::take(&mut self.joins_of[at].1);
        let moved = crate::matching::joins_after(self, (old, new), joins);
        if let Some((_, slot)) = self.joins_of.get_mut(at) {
            *slot = moved;
        }
    }

    /// The copies kept of `global`, taken out.
    ///
    /// # Cost
    ///
    /// One pass over the copies kept of every global: linear in them.
    pub(crate) fn joins_of(&mut self, global: GlobalId) -> Joins {
        let mut out = Vec::new();
        self.joins_of.retain(|(found, joins)| {
            if *found == global {
                out.extend(joins.iter().cloned());
                false
            } else {
                true
            }
        });
        out
    }

    /// Says that a declared type is a fact that the search reads
    /// (`lang.md` 4.6).
    ///
    /// # Cost
    ///
    /// Linear in the facts noted: a scan for a repeat.
    pub fn note_read_fact(&mut self, global: GlobalId) {
        if !self.read_facts.contains(&global) {
            self.read_facts.push(global);
        }
    }

    /// The declared functions of the facts of the tokens (`lang.md` 4.6).
    pub fn token_facts(&self) -> &crate::facts::Declared<'r> {
        &self.token_facts
    }

    /// The same, to say that one of them is declared.
    pub fn token_facts_mut(&mut self) -> &mut crate::facts::Declared<'r> {
        &mut self.token_facts
    }

    /// Whether a type is a fact that the search reads: a `Frozen`, an
    /// `Invariant`, a `Permanent` or an `Exposed` (`lang.md` 4.6).
    ///
    /// # Cost
    ///
    /// Constant when no fact is noted; otherwise one [`Ctx::force`] of the type
    /// and a scan of the facts.
    pub fn reads_fact(&self, ty: &Value<'r>) -> Elab<'r, bool> {
        if self.read_facts.is_empty() {
            return Ok(false);
        }
        Ok(match self.force(ty)? {
            Value::Rigid(lus_core::value::Head::Global(global, ..), _) => {
                self.read_facts.contains(&global)
            }
            _ => false,
        })
    }

    /// How many builds the request being answered is nested in.
    pub fn builds(&self) -> u32 {
        self.builds
    }

    /// Sets how many builds the request being answered is nested in, and
    /// gives what it was.
    pub fn set_builds(&mut self, builds: u32) -> u32 {
        std::mem::replace(&mut self.builds, builds)
    }

    /// Starts building the value of a request, named as an error about one
    /// of its fields names it.
    pub fn start_building(&mut self, what: String) {
        self.building.push(what);
    }

    /// Ends the innermost build.
    pub fn end_building(&mut self) {
        self.building.pop();
    }

    /// The request whose value is being built, when one is.
    pub fn building(&self) -> Option<&str> {
        self.building.last().map(String::as_str)
    }

    // ---- what a rebind opens -----------------------------------------------

    /// Says that the fields of a local were taken apart by a rebind. The
    /// record goes away with the scope it was opened in.
    ///
    /// # Cost
    ///
    /// Constant: two pushes and one edit of the scope counted.
    pub fn open_record(&mut self, opened: Opened) {
        let here = self.locals.len();
        self.opened_roots.push(opened.local);
        self.opened.push((here, opened));
        self.scope_edits += 1;
    }

    /// How many records a rebind opened so far, as a mark for
    /// [`Ctx::opened_roots_since`].
    pub fn opened_roots_mark(&self) -> usize {
        self.opened_roots.len()
    }

    /// The locals at the root of the records a rebind opened since the mark,
    /// each once, in order.
    ///
    /// # Cost
    ///
    /// Linear in the roots opened since the mark, times those already found.
    pub fn opened_roots_since(&self, mark: usize) -> Vec<Lvl> {
        let mut found: Vec<Lvl> = Vec::new();
        for level in self.opened_roots.get(mark..).unwrap_or_default() {
            if !found.contains(level) {
                found.push(*level);
            }
        }
        found
    }

    /// What is known about a local whose fields were rebound, the innermost
    /// record of that local first. Nothing opened gives `None`.
    ///
    /// # Cost
    ///
    /// A scan of the opened records from the innermost.
    pub fn opened_record(&self, local: Lvl) -> Option<&Opened> {
        self.opened
            .iter()
            .rev()
            .find(|(_, opened)| opened.local == local)
            .map(|(_, opened)| opened)
    }

    // ---- what is bound in front of a statement ------------------------------

    /// Says what local an expression bound in front of its statement is, or
    /// that it is bound no more.
    ///
    /// # Cost
    ///
    /// One insert or one removal in a map by expression: logarithmic in the
    /// expressions bound in front.
    pub fn set_in_front(&mut self, expr: ExprId, bound: Option<InFront<'r>>) {
        match bound {
            Some(bound) => Rc::make_mut(&mut self.in_front).insert(expr, bound),
            None => Rc::make_mut(&mut self.in_front).remove(&expr),
        };
    }

    /// The local an expression bound in front of its statement is.
    ///
    /// # Cost
    ///
    /// One lookup in a map by expression, and a copy of the entry (its value is
    /// a pointer copy).
    pub fn in_front(&self, expr: ExprId) -> Option<InFront<'r>> {
        self.in_front.get(&expr).cloned()
    }

    /// Takes the table of what is bound in front away and gives it back, so
    /// that a nested hoist point has its own and puts the outer one back
    /// after it.
    pub fn swap_in_front(
        &mut self,
        table: BTreeMap<ExprId, InFront<'r>>,
    ) -> BTreeMap<ExprId, InFront<'r>> {
        Rc::unwrap_or_clone(std::mem::replace(&mut self.in_front, Rc::new(table)))
    }

    /// Says that a call stands in code: a binding holds what it gives.
    pub fn stand_in_code(&mut self, call: ExprId) {
        self.in_code.insert(call);
    }

    /// Takes back what [`Ctx::stand_in_code`] said, once the statement the
    /// call stands in is elaborated.
    pub fn leave_code(&mut self, call: ExprId) {
        self.in_code.remove(&call);
    }

    /// Whether a call stands in code, where a binding holds what it gives.
    pub fn stands_in_code(&self, call: ExprId) -> bool {
        self.in_code.contains(&call)
    }

    /// Sets the locals the parameters of a `type` in a block stand for, and
    /// gives back the ones set before.
    pub fn stand_for(&mut self, levels: Vec<Lvl>) -> Vec<Lvl> {
        std::mem::replace(&mut self.stood_for, levels)
    }

    /// Whether a parameter of the `type` being read stands for this local.
    pub fn is_stood_for(&self, level: Lvl) -> bool {
        self.stood_for.contains(&level)
    }

    /// Says that a call is bound in front of its statement: it was found to
    /// be no term where it stood (`lang.md` 2.7).
    pub fn bind_first(&mut self, call: ExprId) {
        self.bind_first.insert(call);
    }

    /// Says that an operator stands where it is written and is not bound in
    /// front: a number or a type is expected of it (`lang.md` 2.12).
    pub fn leave_operator(&mut self, operator: ExprId) {
        self.left_operators.insert(operator);
    }

    /// The global that names a declared type of the program: what a call of
    /// the type by its name applies.
    ///
    /// # Cost
    ///
    /// A scan of the declared types of the run.
    pub fn global_of_type_con(&self, type_con: TypeConId) -> Option<GlobalId> {
        let (item, _) = self
            .type_items
            .iter()
            .find(|(_, found)| **found == type_con)?;
        self.globals.get(item).copied()
    }

    /// Whether an operator stands where it is written.
    pub fn left_operator(&self, operator: ExprId) -> bool {
        self.left_operators.contains(&operator)
    }

    /// Keeps what the machine's reading of an operator left where it is
    /// written said.
    pub fn note_left_error(&mut self, operator: ExprId, error: lus_diag::diagnostic::Diagnostic) {
        self.left_errors.insert(operator, error);
    }

    /// What the machine's reading of an operator left where it is written
    /// said, when it failed.
    pub fn left_error(&self, operator: ExprId) -> Option<lus_diag::diagnostic::Diagnostic> {
        self.left_errors.get(&operator).cloned()
    }

    /// Notes a call whose `Full` proof is left out.
    pub fn note_pending_full(&mut self, made: crate::call::Applied<'r>, origin: Origin) {
        self.pending_full.push((made, origin));
    }

    /// Notes a binder left out whose type waits for an unknown: the value
    /// that stands for it, and its type.
    pub fn note_pending_unit(&mut self, meta: Value<'r>, ty: Value<'r>, origin: Origin) {
        Rc::make_mut(&mut self.pending_units).push((meta, ty, origin));
    }

    /// Takes the binders whose type waited.
    pub fn take_pending_units(&mut self) -> Vec<(Value<'r>, Value<'r>, Origin)> {
        Rc::unwrap_or_clone(std::mem::take(&mut self.pending_units))
    }

    /// Takes the calls whose `Full` proof waits.
    pub fn take_pending_full(&mut self) -> Vec<(crate::call::Applied<'r>, Origin)> {
        std::mem::take(&mut self.pending_full)
    }

    /// Notes the type a construct found to be bound in front is checked
    /// against there.
    pub fn note_bind_type(&mut self, expr: ExprId, ty: Value<'r>) {
        self.bind_types.insert(expr, ty);
    }

    /// The type [`Ctx::note_bind_type`] noted.
    pub fn bind_type(&self, expr: ExprId) -> Option<Value<'r>> {
        self.bind_types.get(&expr).cloned()
    }

    /// Says which block is about to be elaborated as the branch of its own
    /// `match`, and gives what was said before.
    pub fn set_own_path(&mut self, block: Option<ExprId>) -> Option<ExprId> {
        std::mem::replace(&mut self.own_path, block)
    }

    /// The block [`Ctx::set_own_path`] named, if its elaboration has not
    /// started.
    pub fn own_path(&self) -> Option<ExprId> {
        self.own_path
    }

    /// Whether a call was found to be no term inside an expression.
    pub fn binds_first(&self, call: ExprId) -> bool {
        self.bind_first.contains(&call)
    }

    /// Starts a hoist point that can bind these calls in front of it.
    ///
    /// # Cost
    ///
    /// Linear in the roots: it copies them.
    pub fn enter_point(&mut self, calls: Vec<ExprId>, roots: &[ExprId]) {
        self.points.push(calls);
        self.point_roots.push(roots.to_vec());
    }

    /// Whether an expression is the whole of the point started last: what
    /// it is, the point binds around it, and nothing binds it in front.
    ///
    /// # Cost
    ///
    /// Linear in the roots of the point: a scan.
    pub fn is_point_root(&self, expr: ExprId) -> bool {
        self.point_roots
            .last()
            .is_some_and(|roots| roots.contains(&expr))
    }

    /// Ends the hoist point started last.
    pub fn leave_point(&mut self) {
        self.points.pop();
        self.point_roots.pop();
    }

    /// Whether the hoist point started last is the one that binds a call:
    /// the call is one of its own, and of no point around it. A block with
    /// no statement only groups, so a call in it belongs to the statement
    /// the block stands in (`lang.md` 2.12).
    ///
    /// # Cost
    ///
    /// Linear in the calls of the points: it scans the point and then the
    /// points around it.
    pub fn point_binds(&self, call: ExprId) -> bool {
        let Some((own, around)) = self.points.split_last() else {
            return false;
        };
        own.contains(&call) && !around.iter().any(|point| point.contains(&call))
    }

    /// Asks to hear the types these expressions are checked against, and
    /// gives the table as it was.
    ///
    /// # Cost
    ///
    /// Copies the whole table of types wanted, then adds one entry for each
    /// expression: linear in the table and the expressions.
    pub fn want_types(&mut self, exprs: &[ExprId]) -> BTreeMap<ExprId, Option<Value<'r>>> {
        let mut table = self.wanted.clone();
        for expr in exprs {
            table.insert(*expr, None);
        }
        std::mem::replace(&mut self.wanted, table)
    }

    /// Notes the type an expression is checked against, when it is asked.
    pub fn note_expected(&mut self, expr: ExprId, expected: &Value<'r>) {
        if let Some(slot) = self.wanted.get_mut(&expr) {
            *slot = Some(*expected);
        }
    }

    /// The types heard for these expressions, with the table put back.
    ///
    /// # Cost
    ///
    /// Linear in the expressions asked, one lookup each.
    pub fn heard_types(
        &mut self,
        exprs: &[ExprId],
        before: BTreeMap<ExprId, Option<Value<'r>>>,
    ) -> Vec<(ExprId, Value<'r>)> {
        let table = std::mem::replace(&mut self.wanted, before);
        exprs
            .iter()
            .filter_map(|expr| table.get(expr).cloned().flatten().map(|ty| (*expr, ty)))
            .collect()
    }

    /// The frames of the blocks whose changes leave in a tuple.
    pub fn tuple_frames(&mut self) -> &mut Vec<crate::block::TupleFrame<'r>> {
        &mut self.tuple_frames
    }

    /// The blocks being elaborated, the innermost last.
    pub fn block_ends(&mut self) -> &mut Vec<crate::block::BlockEnd<'r>> {
        &mut self.block_ends
    }

    /// The frames of the loops whose exits carry their hidden states.
    pub fn exit_frames(&mut self) -> &mut Vec<crate::loops::ExitFrame<'r>> {
        &mut self.exit_frames
    }

    /// The loops being elaborated whose type an exit makes.
    pub fn loop_types(&mut self) -> &mut Vec<crate::loops::LoopType<'r>> {
        &mut self.loop_types
    }

    /// The places being elaborated where paths of control meet.
    pub fn meets(&mut self) -> &mut Vec<crate::meets::Meet<'r>> {
        &mut self.meets
    }

    /// How many tokens came into scope so far.
    pub fn tokens_made(&self) -> u32 {
        self.tokens_made
    }

    /// The locals with an address in scope (`lang.md` 2.10).
    pub fn memory(&mut self) -> &mut crate::memory::State<'r> {
        &mut self.memory
    }

    /// The same, to read.
    pub fn memory_now(&self) -> &crate::memory::State<'r> {
        &self.memory
    }

    /// The innermost local of that name, so that a rebind hides the one before
    /// it.
    ///
    /// # Cost
    ///
    /// A scan of the locals from the innermost, comparing names: linear in the
    /// locals above the one found, all of them when none is. Every use of a
    /// name in the source asks it.
    ///
    /// # Called by
    ///
    /// `crate::block::one_statement`, `crate::block::local_level`,
    /// `crate::block::written_outside`, `crate::block::note_block_end`.
    pub fn lookup_local(&self, sym: Symbol) -> Option<usize> {
        self.locals.iter().rposition(|local| {
            local.sym == Some(sym)
                || matches!(&local.kind, LocalKind::SelfLoop(data) if data.forward == Some(sym))
        })
    }

    /// The local `self` stands for: the innermost function or `loop` in scope,
    /// whatever its label (`lang.md` 2.1). A `type` is what `Self` stands
    /// for, never `self`.
    ///
    /// # Cost
    ///
    /// A scan of the locals from the innermost.
    pub fn lookup_self(&self) -> Option<usize> {
        self.locals.iter().rposition(|local| {
            matches!(
                local.kind,
                LocalKind::SelfFunction(SelfFunction::Definition(_) | SelfFunction::Local)
                    | LocalKind::SelfLoop(_)
            )
        })
    }

    /// The local `Self` stands for: the innermost `type` in scope, whatever
    /// its label (`lang.md` 2.1).
    ///
    /// # Cost
    ///
    /// A scan of the locals from the innermost.
    pub fn lookup_self_type(&self) -> Option<usize> {
        self.locals.iter().rposition(|local| {
            matches!(local.kind, LocalKind::SelfFunction(SelfFunction::Type(..)))
        })
    }

    /// The term and the value of a use of a local. A binder is a variable, and
    /// the self name of a top-level definition is that global.
    ///
    /// # Cost
    ///
    /// Copies the whole local at that place (its type and its kept tokens are
    /// pointer copies), then adds one to three nodes to the store and evaluates
    /// the term once ([`Ctx::eval`]). The self name of a `type` over parameters
    /// adds one node for each. A local with a stale change is checked against
    /// the stale list ([`Ctx::read_of_local`]).
    ///
    /// # Called by
    ///
    /// `crate::expr::local_value`, `crate::lambda::binders`,
    /// `crate::block::written_outside`, `crate::opened::head_of`,
    /// `crate::loops::carried_now`.
    pub fn local_use(&mut self, at: usize, origin: Origin) -> Elab<'r, (TermId, Value<'r>)> {
        let Some(local) = self.locals.get(at).cloned() else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        if let LocalKind::SelfFunction(
            SelfFunction::Definition(global) | SelfFunction::Type(global, _, 0),
        ) = local.kind
        {
            // The definition itself, in its own statement: at its own
            // levels (`lang.md` 1.4).
            let term = self.add(Term::own_global(global), origin);
            let value = self.eval(term)?;
            return Ok((term, value));
        }
        if let LocalKind::SelfFunction(SelfFunction::Type(global, first, count)) = local.kind {
            let head = self.add(Term::own_global(global), origin);
            let mut args = Vec::with_capacity(count as usize);
            for at in 0..count {
                let level = Lvl(first.0.saturating_add(at));
                let Some(ix) = level.to_index(self.depth) else {
                    return Err(ElabError::Core(CoreError::BadId));
                };
                args.push(self.add(Term::Var(ix), origin));
            }
            let range = self.cx.store_mut().add_terms(&args);
            let term = self.add(Term::App(head, range), origin);
            let value = self.eval(term)?;
            return Ok((term, value));
        }
        self.read_of_local(local.level, origin)?;
        let Some(ix) = local.level.to_index(self.depth) else {
            return Err(ElabError::Core(CoreError::BadId));
        };
        let term = self.add(Term::Var(ix), origin);
        let value = self.eval(term)?;
        Ok((term, value))
    }

    /// Whether a value of `ty` is one a `match` takes apart: its type has
    /// constructors, or is a tuple (`lang.md` 2.6). A type not known yet may
    /// be one.
    fn may_be_taken_apart(&self, ty: &Value<'r>) -> bool {
        match self.force(ty) {
            Ok(Value::TypeCon(..) | Value::TupleTy(..) | Value::Flex(..)) | Err(_) => true,
            Ok(_) => false,
        }
    }

    fn push(&mut self, mut local: Local<'r>) {
        local.bound_erased = self.position == Position::Erased;
        self.pushes = self.pushes.saturating_add(1);
        local.pushed = self.pushes;
        if local.kind.binds() {
            let parent = self.scope_node();
            // A binding a branch may take apart, a value of a type with
            // constructors or a tuple, is glued to its value, so that a
            // branch that defines its level makes it the constructor in every
            // value that read it (`lang.md` 2.6, 2.7). Any other is its value,
            // which every reader shares. The scope holds it as the
            // environment does.
            let defined = match &local.kind {
                LocalKind::Defined(value) if self.may_be_taken_apart(&local.ty) => {
                    Some(Value::Unfold(
                        UnfoldHead::Local(local.level),
                        Spine::new(),
                        Lazy::ready(self.cx.region(), *value),
                    ))
                }
                LocalKind::Defined(value) => Some(*value),
                _ => None,
            };
            let node = self.cx.metas_mut().push_scope(
                parent,
                local.name,
                local.ty,
                local.mark.unwrap_or(Mark::Many),
                defined,
            );
            local.scope = Some(node);
            // The environment keeps the type of a variable: a call through
            // it is read by that type (rule 6 of `lang.md` 1.3). It is the
            // scope of the node, which a meta made in it reads as it was.
            self.env = match defined {
                Some(glued) => {
                    self.env
                        .push_in_scope(self.cx.region(), glued, None, (node, parent))
                }
                None => self.env.push_in_scope(
                    self.cx.region(),
                    Value::var(local.level),
                    Some(local.ty),
                    (node, parent),
                ),
            };
            self.depth = Lvl(self.depth.0.saturating_add(1));
            if local.in_program && !local.known {
                self.cx.hold_in_program(local.level);
            }
            if local.tracked {
                self.tokens_made = self.tokens_made.saturating_add(1);
            }
        }
        self.locals.push(local);
        self.locals_log.push(LocalsUndo::Pushed);
        self.names = None;
    }

    // ---- the position ------------------------------------------------------

    /// Where the term being elaborated stands.
    pub fn position(&self) -> Position {
        self.position
    }

    /// Goes into another position and gives back the one that was, which the
    /// caller puts back.
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn set_position(&mut self, position: Position) -> Position {
        // What makes a position erased with nothing said is a type.
        if position == Position::Erased && self.position == Position::Runtime {
            self.erased_as = ErasedAs::Type;
        }
        std::mem::replace(&mut self.position, position)
    }

    /// Goes into an erased position that is no type, a binding written `ghost`
    /// or an argument for a binder held at `ghost`, and gives back the position
    /// that was, which the caller puts back. Inside an erased position the
    /// reason it is erased stays the outer one.
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn set_erased(&mut self, why: ErasedAs) -> Position {
        if self.position == Position::Runtime {
            self.erased_as = why;
        }
        std::mem::replace(&mut self.position, Position::Erased)
    }

    /// Why the position is erased, where it is.
    pub fn erased_as(&self) -> ErasedAs {
        self.erased_as
    }

    // ---- metavariables -----------------------------------------------------

    /// A fresh metavariable of that type, made in the scope as it stands.
    ///
    /// The meta refers to its scope and copies none of it (`lang.md` 2.3). It
    /// keeps the node of the innermost binder in the tree of scopes, the
    /// depth, and the environment as it stands, each shared; its type is
    /// written in the scope, at its levels. `Term::Meta(m)` alone is the meta
    /// applied to the variables of its scope, by level, and so is
    /// `Value::Flex(m, [])`.
    ///
    /// A `Runtime` meta is announced to the unifier, which solves it only
    /// under the local definitions that are in force here.
    ///
    /// # Cost
    ///
    /// One entry in the store of metas and one node for its term, plus a walk
    /// of the type ([`lus_core::quote::quotable_over`]) with a logarithmic
    /// look in the tree of scopes for each variable it names. It does not
    /// grow with the scope. A meta read in another scope pays the size of
    /// its scope there, where it is read; a meta that stands for a term of
    /// the source pays it at every reading ([`Ctx::fresh_term_meta`]).
    ///
    /// # Invariants
    ///
    /// - A term [`Term::Meta`] stands only where the levels below the depth
    ///   of `m` are the binders of its scope. A term that moves those levels
    ///   writes the meta as [`Term::MetaIn`] first, with one value for
    ///   each level a solution may name ([`lus_core::meta::scope_written`]).
    /// - An environment reads the meta as itself where its lineage says it is
    ///   a scope the meta's scope is part of, then variables at their own
    ///   level over bound binders ([`lus_core::meta::MetaStore::reads_own_scope`]),
    ///   or where each level a solution may name holds what the scope gave it.
    ///   Anywhere else, a local function applied to real arguments most
    ///   often, it is read with the values that environment gives those
    ///   levels ([`lus_core::value::Elim::Scope`]).
    /// - A solution is a value of the scope and a term at its depth; the value
    ///   is the term evaluated in the environment the meta was made in. No
    ///   lambda is built over the scope. A reader that wants the type as a
    ///   `Pi` writes it from the tree ([`lus_core::meta::closed_type`]).
    /// - The type names only the levels a solution may name: a type that
    ///   names a transparent binding that is no name, or a level past the
    ///   scope, is `BadId`, as a goal that cannot be stated over the locals
    ///   in scope is no goal (`lang.md` 3.4).
    ///
    /// # Called by
    ///
    /// `crate::call::match_with`, `crate::call::apply_binders`,
    /// `crate::memory::ends`, `crate::tokens::request_here`,
    /// [`Ctx::hole_asked_by`].
    pub fn fresh_meta(&mut self, ty: &Value<'r>, origin: Origin) -> Elab<'r, (TermId, Value<'r>)> {
        self.meta_in_scope(ty, origin, false)
    }

    /// A fresh metavariable made here, whose solution may name every binder
    /// in scope when `defined`, a transparent binding among them.
    fn meta_in_scope(
        &mut self,
        ty: &Value<'r>,
        origin: Origin,
        defined: bool,
    ) -> Elab<'r, (TermId, Value<'r>)> {
        let node = self.scope_node();
        // A scope whose binders are not the variables of the environment,
        // in the middle of a move, has no meta of its own: no level of the
        // binders would read as the local it is.
        let top = self
            .locals
            .iter()
            .rev()
            .find(|local| local.kind.binds())
            .map_or(0, |local| local.level.0.saturating_add(1));
        if top != self.depth.0 {
            return Err(ElabError::Core(CoreError::BadId));
        }
        // The type is stated over the binders a solution may name: one that
        // names another is no type of an unknown here, as a goal that cannot
        // be stated over the locals in scope is none (`lang.md` 3.4).
        let depth = self.depth;
        lus_core::quote::quotable_over(&mut self.cx, depth, ty, (node, defined))?;
        let scope = MetaScope {
            node,
            depth: self.depth,
            env: self.env,
            defined,
        };
        let mode = self.position.mode();
        let meta = self.cx.metas_mut().fresh_in(*ty, mode, origin, scope);
        if mode == MetaMode::Runtime {
            let Ctx { cx, unifier, .. } = self;
            unifier.made_runtime(cx, meta);
        }
        // The node given back may be written over with what solves the
        // unknown at this place, so it is shared with no other.
        let node = self.cx.store_mut().add_apart(Term::Meta(meta), origin);
        if !defined {
            return Ok((node, Value::Flex(meta, Spine::new())));
        }
        // One that stands for a term of the source is given each binder as
        // the variable it is, a binding among them, so that a solution names
        // the binding (`lang.md` 3.4). Wherever it is read again it is given
        // what the environment there holds.
        let scope: Vec<Value> = self
            .locals
            .iter()
            .filter(|local| local.kind.binds())
            .map(|local| {
                self.cx
                    .name_of(local.level)
                    .cloned()
                    .unwrap_or_else(|| Value::var(local.level))
            })
            .collect();
        Ok((
            node,
            Value::Flex(meta, Spine::one(Elim::Scope(self.cx.region().run(scope)))),
        ))
    }

    /// The same, for an unknown that stands for a term of the source
    /// (`lang.md` 3.4): its solution may name every binder in scope, a
    /// transparent binding among them. A solution that names `x` of
    /// `x = e;` keeps the binding, and one that cannot name it holds `e`
    /// again, which is the value written twice.
    ///
    /// # Cost
    ///
    /// As [`Ctx::fresh_meta`].
    ///
    /// # Called by
    ///
    /// [`Ctx::fresh_put_off_meta`], `crate::expr::constant`,
    /// `crate::expr::computed_value`.
    pub fn fresh_term_meta(
        &mut self,
        ty: &Value<'r>,
        origin: Origin,
    ) -> Elab<'r, (TermId, Value<'r>)> {
        self.meta_in_scope(ty, origin, true)
    }

    /// The same, for a value the source wrote whose term is put off: a value
    /// whose cast of `lang.md` 3.4 waits for its two types, or a literal
    /// whose integer type waits (2.11). The unknown stands for that value
    /// and for nothing else, so only [`Ctx::solve_for`] solves it. An
    /// equation that would solve it waits for it instead, and a hole is not
    /// decided in its place: what goes in is the value or its cast, and the
    /// equation is then checked against it.
    ///
    /// # Cost
    ///
    /// As [`Ctx::fresh_meta`], and one insertion in the set of reserved
    /// unknowns of the unifier.
    ///
    /// # Called by
    ///
    /// `crate::expr::defer`, `crate::literal::deferred`.
    pub fn fresh_put_off_meta(
        &mut self,
        ty: &Value<'r>,
        origin: Origin,
    ) -> Elab<'r, (TermId, Value<'r>)> {
        let (node, value) = self.fresh_term_meta(ty, origin)?;
        if let Value::Flex(meta, _) = value {
            self.unifier.reserve(meta);
        }
        Ok((node, value))
    }

    /// A type of the scope as a closed type: the `Pi` over the binders of an
    /// abstraction to it. It is the goal of a hole as it is decided where it
    /// is asked (`lang.md` section 3).
    fn closed_over(
        &mut self,
        abstraction: &Abstraction<'r>,
        ty: &Value<'r>,
        origin: Origin,
    ) -> Elab<'r, TermId> {
        let arity = u32::try_from(abstraction.levels.len()).unwrap_or(u32::MAX);
        let mut binders = Vec::with_capacity(abstraction.levels.len());
        for (at, index) in self
            .binders_at(&abstraction.levels)?
            .into_iter()
            .enumerate()
        {
            let place = Lvl(u32::try_from(at).unwrap_or(u32::MAX));
            let local = self.locals.get(index).ok_or(CoreError::BadId)?;
            let (pushed, name, mark) = (local.pushed, local.name, local.mark);
            // Every goal asked in a scope stands under the binders of that
            // scope, so the type of each is written once.
            let now = (self.cx.metas().changes(), self.cx.store().rewrites());
            let ty = match self.binder_types.get(&pushed) {
                Some((known, ty, open)) if *known == at && open.is_none_or(|was| was == now) => *ty,
                _ => {
                    let ty = local.ty;
                    let ty = self.rename(&ty, abstraction, place)?;
                    // A type that holds an unknown is written again once
                    // the unknown is solved.
                    let open = lus_core::zonk::has_unsolved_meta(&self.cx, ty).map(|_| now);
                    self.binder_types.insert(pushed, (at, ty, open));
                    ty
                }
            };
            // The marks of the context ride along for printing. Resource checking reads
            // the term a meta was solved with, never this type.
            let written = Written::from_mark(mark.unwrap_or(Mark::Many));
            binders.push(Binder::new(name, ty, written, false));
        }
        let result = self.rename(ty, abstraction, Lvl(arity))?;
        if binders.is_empty() {
            return Ok(result);
        }
        let telescope = self.cx.store_mut().add_telescope(&binders);
        Ok(self.add(Term::Pi(telescope, result, PiClass::Computed), origin))
    }

    /// A fresh metavariable that stands for a type: its own type is `Type` at
    /// a fresh level.
    ///
    /// # Cost
    ///
    /// One fresh level and one [`Ctx::fresh_meta`].
    pub fn fresh_type_meta(&mut self, origin: Origin) -> Elab<'r, (TermId, Value<'r>)> {
        let level = self.fresh_level();
        let was = self.set_position(Position::Erased);
        let made = self.fresh_meta(&Value::Sort(level, SortClass::Any), origin);
        self.set_position(was);
        made
    }

    /// A fresh metavariable for a `_` of the source, whose place and context
    /// are kept for later hole reporting.
    ///
    /// A hole whose type is a proposition is a proof, and a proof stands in an
    /// erased position wherever it is written (`lang.md` section 3). So such a
    /// hole is an erased unknown even where the program runs, which is what
    /// lets the checker decide it and lets it stay open until it does.
    ///
    /// # Cost
    ///
    /// One [`Ctx::hole_asked_by`].
    ///
    /// # Called by
    ///
    /// `crate::expr::check_form`, `crate::expr::infer`,
    /// `crate::memory::filled_proof`, `crate::memory::full_in_hand`.
    pub fn hole(&mut self, ty: &Value<'r>, origin: Origin) -> Elab<'r, (TermId, Value<'r>)> {
        self.hole_written(ty, origin)
    }

    fn hole_written(&mut self, ty: &Value<'r>, origin: Origin) -> Elab<'r, (TermId, Value<'r>)> {
        self.hole_asked_by(ty, origin, None)
    }

    /// The same for a hole the program did not write: the checker owes it,
    /// and the error of such a hole says who asked (`lang.md` section 8).
    ///
    /// # Cost
    ///
    /// Reads whether the type is a proposition the checker decides, and then,
    /// when it is, reads the facts of the type ([`crate::facts::pairs_read`]).
    /// It makes one unknown ([`Ctx::fresh_meta`]) and notes a site for it
    /// ([`Ctx::note_hole_site`]), which copies every local in scope, the stack
    /// of local definitions and the uses of tokens, and reads the scope for the
    /// hypotheses the decision will use (kept while nothing the read rests on
    /// changed). A type that is a function type to a proposition makes a lambda
    /// over fresh locals first, pushing and dropping each. A hole thus costs
    /// the size of the scope, at every `_`, and again at every goal asked.
    ///
    /// # Called by
    ///
    /// [`Ctx::hole`], `crate::equal_types::try_cast`,
    /// `crate::loops::next_fuel`.
    pub fn hole_asked_by(
        &mut self,
        ty: &Value<'r>,
        origin: Origin,
        asked_by: Option<AskedBy>,
    ) -> Elab<'r, (TermId, Value<'r>)> {
        self.bindings_as_values(|ctx| ctx.hole_here(ty, origin, asked_by))
    }

    /// Runs `run` with every binding a branch refined read as its value:
    /// a hole reads it so, with the hypothesis of the branch that says which
    /// constructor it is (`lang.md` 2.6, 3.1).
    ///
    /// # Cost
    ///
    /// That of `run`. Where a branch defined a binding whose value computes to no
    /// constructor, one [`lus_core::eval::Cx::defs_as_values`] and two swaps of
    /// the definitions in force.
    pub(crate) fn bindings_as_values<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> T {
        if !self.cx.has_bound_values() {
            return run(self);
        }
        let held = self.cx.swap_defs(self.cx.defs_as_values());
        let made = run(self);
        self.cx.swap_defs(held);
        made
    }

    fn hole_here(
        &mut self,
        ty: &Value<'r>,
        origin: Origin,
        asked_by: Option<AskedBy>,
    ) -> Elab<'r, (TermId, Value<'r>)> {
        let decides = self.proves_a_proposition(ty);
        // A `_` whose type waits on an unknown is classified at the end of
        // the definition, once its type is known (`lang.md` 3.1, "When"):
        // its scope is read here, where it stands.
        let later = !decides && crate::holes::waits_on_unknown(&self.cx, ty);
        if decides {
            // A problem that names two tokens reads the fact of the pair
            // (`lang.md` 4.6). A goal of a function type names what it is
            // written with, before its parameters are opened.
            crate::facts::pairs_read(self, ty, origin, None)?;
        }
        if decides && let Some(made) = self.hole_under_parameters(ty, origin, asked_by)? {
            return Ok(made);
        }
        let was = match decides {
            true => self.set_position(Position::Erased),
            false => self.position(),
        };
        let made = self.fresh_meta(ty, origin);
        self.set_position(was);
        let (term, value) = made?;
        self.note_hole_site(&value, Some(ty), origin, asked_by, decides, later);
        if decides {
            self.decide_in_place(&value, ty, origin)?;
        }
        Ok((term, value))
    }

    /// A hole whose goal holds no unknown, decided where its statement
    /// stands, under the hypotheses in scope there (`lang.md` 3.1, "When"):
    /// its proof is the one deciding it last gives, and a token whose type
    /// names it is known where the search needs it. A goal that holds an
    /// unknown, or that is not proved with every hypothesis read, is left to
    /// the end of the definition, which reports it.
    ///
    /// # Cost
    ///
    /// One walk of the goal for an unknown, and one [`Ctx::decide_hole_here`]
    /// for a goal that holds none; with [`Ctx::ask_holes_in_place`] on,
    /// one [`Ctx::ask`] before it, whose answer is kept.
    ///
    /// # Called by
    ///
    /// [`Ctx::hole_asked_by`], [`Ctx::hole_for_left_out`].
    fn decide_in_place(
        &mut self,
        value: &Value<'r>,
        ty: &Value<'r>,
        origin: Origin,
    ) -> Elab<'r, ()> {
        if self.asks_holes_in_place {
            let asked = self.ask(ty, origin)?;
            self.asked_in_place.push((origin, asked));
        }
        let Value::Flex(meta, _) = self.force(value)? else {
            return Ok(());
        };
        let depth = self.depth;
        if !lus_core::quote::unsolved_metas(&mut self.cx, depth, ty)?.is_empty() {
            return Ok(());
        }
        // A list the goal gives for an array carries the proof of its
        // length, which is no unknown of the goal (`lang.md` 2.10). Still
        // open, it may name any local of its scope, and the goal closed
        // over it would read all of them: it is decided first, where it
        // stands (`lang.md` 3.1, "When").
        for proof in crate::memory::open_lengths(self, ty)? {
            match self.decide_hole_here(proof) {
                Ok(_) => {}
                Err(ElabError::Hole(at)) => self.found_holes.truncate(at as usize),
                Err(other) => return Err(other),
            }
        }
        match self.decide_hole_here(meta) {
            Ok(true) => {
                self.decided_in_place.push(origin);
                // Its site is read again only for a hole still open, or one
                // a search decides again (`asked_by`): the copy of the scope
                // goes now, not at the end of the definition, so a body of
                // many such holes does not hold a scope for each.
                if let Some(site) = self.hole_sites.last_mut()
                    && site.meta == Some(meta)
                    && site.asked_by.is_none()
                {
                    site.forget_scope();
                }
            }
            Ok(false) => {}
            // Not proved here: the end of the definition decides it again and
            // reports it there, after what fails before it.
            Err(ElabError::Hole(at)) => self.found_holes.truncate(at as usize),
            Err(other) => return Err(other),
        }
        Ok(())
    }

    /// Makes an unknown a call made for a binder it left out a hole of the
    /// checker, once the other entries told that its type is a goal form
    /// (`lang.md` 2.3). The scope is the one the unknown was made in.
    ///
    /// # Cost
    ///
    /// One [`crate::facts::pairs_read`] and then either one hole under
    /// parameters and one [`Ctx::unify`], or one [`Ctx::note_hole_site`] (a
    /// copy of the scope and a read of it, as [`Ctx::hole_asked_by`] says).
    ///
    /// # Called by
    ///
    /// `crate::call::match_with`, `crate::call::apply_binders`,
    /// `crate::loops::found_at_entry`, `crate::memory::sized_meta`,
    /// `crate::memory::left_out_with_length`.
    pub fn hole_for_left_out(
        &mut self,
        value: &Value<'r>,
        ty: &Value<'r>,
        origin: Origin,
    ) -> Elab<'r, ()> {
        self.bindings_as_values(|ctx| {
            crate::facts::pairs_read(ctx, ty, origin, None)?;
            if let Some((_, made)) = ctx.hole_under_parameters(ty, origin, None)? {
                return ctx.unify(origin, value, &made);
            }
            ctx.note_hole_site(value, Some(ty), origin, None, true, false);
            ctx.decide_in_place(value, ty, origin)
        })
    }

    /// A hole whose type is a function type to a proposition, and no goal
    /// form as it is written, is the lambda of that type whose body is a
    /// hole: its parameters are names in scope at the hole, as they are in
    /// `function (a, b) { _ }` (`lang.md` 3.1). `None` for any other type.
    fn hole_under_parameters(
        &mut self,
        ty: &Value<'r>,
        origin: Origin,
        asked_by: Option<AskedBy>,
    ) -> Elab<'r, Option<(TermId, Value<'r>)>> {
        if crate::holes::goal_kind(&self.cx, ty, 0).is_some() {
            return Ok(None);
        }
        let Value::Pi(closure, _) = self.force(ty)? else {
            return Ok(None);
        };
        let list = self
            .cx
            .store()
            .telescope(closure.telescope)
            .ok_or(CoreError::BadId)?
            .to_vec();
        let here = self.locals_len();
        let mut values: Vec<Value> = Vec::with_capacity(list.len());
        let mut binders: Vec<Binder> = Vec::with_capacity(list.len());
        for binder in &list {
            let env = closure.env.extend(self.cx.region(), values.iter().cloned());
            let at = self.eval_in(&env, binder.ty)?;
            let written = self.quote(&at)?;
            let default = binder.default.map(|default| {
                let value = self.eval_in(&env, default)?;
                self.quote(&value)
            })?;
            binders.push(binder.with_ty(written).with_default(default));
            let level = self.push_bound(None, binder.name, at, Some(binder.mark_shim()));
            values.push(Value::var(level));
        }
        let env = closure.env.extend(self.cx.region(), values.iter().cloned());
        let result = match self.eval_in(&env, closure.body) {
            Ok(result) => result,
            Err(error) => {
                self.truncate_locals(here);
                return Err(error);
            }
        };
        // A function type to `Empty` is a `Not`, written or under a name:
        // its `P` is read where the goal stands (`lang.md` 3.1).
        let empty = self.cx.signature().builtins().type_con(Known::PreludeEmpty);
        if matches!(self.force(&result)?, Value::TypeCon(id, ..) if Some(id) == empty) {
            self.truncate_locals(here);
            return Ok(None);
        }
        let made = self.hole_asked_by(&result, origin, asked_by);
        self.truncate_locals(here);
        let (body, _) = made?;
        let telescope = self.cx.store_mut().add_telescope(&binders);
        let term = self.add(Term::Lam(telescope, body), origin);
        let value = self.eval(term)?;
        Ok(Some((term, value)))
    }

    fn note_hole_site(
        &mut self,
        value: &Value<'r>,
        goal: Option<&Value<'r>>,
        origin: Origin,
        asked_by: Option<AskedBy>,
        decides: bool,
        later: bool,
    ) {
        if let Value::Flex(meta, _) = value {
            if decides {
                self.unifier.note_searched(*meta);
            }
            let abstraction = self.abstraction();
            // A hole is decided with its type closed over the binders of its
            // scope, which is written here, where the types of those binders
            // are written once for every hole made in the scope.
            if decides
                && let Some(ty) = self.cx.metas().ty(*meta).cloned()
                && self.cx.metas().depth(*meta) == self.depth
                && let Ok(closed) = self.closed_over(&abstraction, &ty, origin)
                && let Ok(closed) = self.eval_in(&Env::empty(), closed)
            {
                self.cx.metas_mut().set_closed(*meta, closed);
            }
            let mut site = self.site_here(&abstraction, origin, decides || later, goal);
            site.meta = Some(*meta);
            site.asked_by = asked_by;
            self.hole_sites.push(site);
        }
    }

    /// The scope as a goal made here reads it: the binders the goal is
    /// closed over, and, when the checker decides it, the hypotheses and
    /// what the branches of a `match` taught (`lang.md` 3.1).
    ///
    /// A hole is decided at the end of the definition, where the scope it
    /// was written in is gone, so it is read here. A goal asked where its
    /// statement stands is read the same way and decided at once.
    fn site_here(
        &mut self,
        abstraction: &Abstraction<'r>,
        origin: Origin,
        decides: bool,
        goal: Option<&Value<'r>>,
    ) -> HoleSite<'r> {
        let mut site = HoleSite {
            meta: None,
            origin,
            locals: self.locals.clone(),
            defs: self.cx.save_defs(),
            depth: self.depth,
            arity: Lvl(u32::try_from(abstraction.levels.len()).unwrap_or(u32::MAX)),
            env: abstraction.env,
            binders: abstraction.levels.clone(),
            defs_at: Vec::new(),
            hypotheses: Vec::new(),
            asked_by: None,
            limits: Vec::new(),
            uses: self.token_uses.clone(),
            read: None,
            settled: false,
        };
        if decides {
            self.read_site(&mut site, goal);
        }
        site
    }

    /// Reads into a site what a goal made there may read: the hypotheses,
    /// and what the branches of a `match` taught (`lang.md` 3.1).
    fn read_site(&mut self, site: &mut HoleSite<'r>, goal: Option<&Value<'r>>) {
        let (defs_at, read, id, settled) = self.read_scope(site);
        let (found, goal_reads) = read.for_goal(self, site, goal);
        site.defs_at = defs_at;
        site.hypotheses = found.hypotheses;
        site.limits = found.notes;
        site.read = Some((id, goal_reads));
        site.settled = settled;
        debug_assert!(
            !self.tried() || self.read_again_is(site, goal),
            "the scope read for an earlier goal is not the scope here"
        );
    }

    /// What the scope of a site reads, every goal aside, with the
    /// refinements of its binders and the number of the read. It is read
    /// again only when something it was read from changed: a local, a
    /// record a rebind opened, a token used, a definition in force, a
    /// solution, a node of the store it read or wrote, or the binders and
    /// the place of the site. A solution changes nothing a read reads where
    /// no local it read, no definition in force and no name in force holds
    /// an unknown, and the last answer says so.
    fn read_scope(
        &mut self,
        site: &HoleSite<'r>,
    ) -> (Vec<(Lvl, Value<'r>)>, Rc<ScopeRead<'r>>, u64, bool) {
        let stamp = ReadStamp {
            origin: site.origin,
            binders: site.binders.clone(),
            depth: self.depth,
            locals: self.locals.len(),
            last: self.locals.last().map(|local| local.pushed),
            edits: self.scope_edits,
            uses: self.token_uses.clone(),
            stood_for: self.stood_for.clone(),
            def: self.cx.innermost_def(),
        };
        let changes = self.cx.metas().changes();
        let store = self.cx.store();
        if let Some(kept) = self.scope_read.as_ref().filter(|kept| {
            kept.stamp == stamp
                && store.stands(kept.store)
                && kept.changes.is_none_or(|kept| kept == changes)
        }) {
            let settled = kept.changes.is_none();
            return (
                kept.defs_at.clone(),
                Rc::clone(&kept.read),
                kept.id,
                settled,
            );
        }
        self.counts.sites += 1;
        let defs_at = crate::hypotheses::refinements(self, site);
        let read = Rc::new(ScopeRead::of(self, site));
        self.scope_reads += 1;
        let id = self.scope_reads;
        let settled = read.settled() && self.settled();
        // A read the limit of work cut short is not the scope, and is read
        // again by whoever asks.
        self.scope_read = (self.cx.work_left() > 0).then(|| KeptRead {
            stamp,
            store: self.cx.store().stamp(),
            changes: (!settled).then_some(changes),
            id,
            read: Rc::clone(&read),
            defs_at: defs_at.clone(),
        });
        (defs_at, read, id, settled)
    }

    /// Whether what the read of the scope of a site reads besides its
    /// locals holds no unknown: the definitions in force and the names in
    /// force (`lang.md` 2.6, 4.2). [`ScopeRead::of`] says it of the locals it
    /// reads.
    ///
    /// # Cost
    ///
    /// A look at each level in scope for its name, and a walk of each
    /// definition and each name in force.
    fn settled(&mut self) -> bool {
        let depth = self.depth;
        let mut read: Vec<Value> = self.cx.defs_below(depth).into_values().collect();
        read.extend((0..depth.0).filter_map(|level| self.cx.name_of(Lvl(level)).cloned()));
        read.iter()
            .all(|value| crate::equal_types::is_known(self, value).unwrap_or(false))
    }

    /// Whether reading the scope of a site again gives what it holds: the
    /// same hypotheses with the same terms, the same limits and the same
    /// refinements, as printed. The read is not counted as work of the
    /// definition, and the terms it writes are taken back.
    fn read_again_is(&mut self, site: &HoleSite<'r>, goal: Option<&Value<'r>>) -> bool {
        let left = self.cx.work_left();
        let mark = self.cx.store().mark();
        let defs_at = crate::hypotheses::refinements(self, site);
        let (found, _) = ScopeRead::of(self, site).for_goal(self, site, goal);
        let names = |name: Name| name.0.to_string();
        let printed = |cx: &Cx<'r>, term: TermId| {
            lus_core::print::print_term(cx.store(), cx.signature(), &names, term)
        };
        let value = |cx: &mut Cx<'r>, value: &Value<'r>| {
            quote(cx, site.arity, value, QuoteMode::Folded)
                .map(|term| printed(cx, term))
                .ok()
        };
        let cx = &mut self.cx;
        let same = found.notes == site.limits
            && found.hypotheses.len() == site.hypotheses.len()
            && found
                .hypotheses
                .iter()
                .zip(&site.hypotheses)
                .all(|(now, kept)| {
                    now.text == kept.text
                        && printed(cx, now.term) == printed(cx, kept.term)
                        && printed(cx, now.ty) == printed(cx, kept.ty)
                })
            && defs_at.len() == site.defs_at.len()
            && defs_at
                .iter()
                .zip(&site.defs_at)
                .all(|((at, now), (was, kept))| at == was && value(cx, now) == value(cx, kept));
        // A read the limit of work cuts short says nothing.
        let same = same || self.cx.work_left() == 0;
        self.cx.set_work(left);
        self.cx.store_mut().rewind(mark);
        same
    }

    /// Decides a goal of `lang.md` 3.1 or 3.2 where the checker stands, with
    /// the hypotheses in scope here, and not at the end of the definition
    /// (`lang.md` 3.1, "When", and 4.6, "Where the search runs").
    ///
    /// `goal` is the proposition, a type of this scope. The answer is one of
    /// three. A proof is a term of this scope, the one a hole `_` of that
    /// type written here would be filled with, so the kernel checks it as it
    /// checks any decided hole. A goal that does not hold comes with the
    /// error a hole would report, the counterexample in it. A goal that
    /// mentions an unknown waits, and so does one that fails with a
    /// hypothesis set aside because it mentions one: unification may still
    /// fix the unknown, and the goal is asked again then.
    ///
    /// The error is the compiler's own, and no answer: a goal that passes
    /// the budget of work is LUS9003 here as it is at the end.
    ///
    /// A hypothesis whose proof holds a hole of the program is read once
    /// that hole is decided. A hole is decided last so that unification
    /// fixes its type first (`lang.md` 3.1, "When"): one whose type is
    /// fixed here is decided here, where a goal needs the fact it stands
    /// in, and the answer is the one the end of the definition gives. The
    /// same holds of a hole in the type of a binder the goal stands under:
    /// the proof a call left out, where the result of the call was taken
    /// apart.
    ///
    /// # Cost
    ///
    /// Builds a text key of the scope and the goal on every call, the goal
    /// written with its names ([`Ctx::goal_text`]); looks it up in the answers kept
    /// for the definition; a goal asked before in the same scope is a lookup.
    /// Otherwise one [`Ctx::ask_once`]: one closed goal ([`Ctx::closed_over`]),
    /// one site (a copy of the scope), the decision with the stages `Alone` and
    /// then `Scope` ([`crate::holes::Decide::ask`]), and one application and
    /// one [`lus_core::quote::quote`] of the proof. A goal that waits on an
    /// unknown of a hole of the program decides that hole and asks again, in a
    /// loop, up to the nesting the decision allows.
    ///
    /// # Called by
    ///
    /// `crate::memory::has_the_length`, `crate::memory::erased_element`,
    /// `crate::moves::decided_now`, `crate::moves::split`,
    /// `crate::moves::thaw`.
    pub fn ask(&mut self, goal: &Value<'r>, origin: Origin) -> Elab<'r, Asked> {
        self.ask_as(goal, origin, false)
    }

    /// [`Ctx::ask`], for a caller that only reads whether the goal holds: a
    /// goal not proved comes with the code of its error and no text, which
    /// would cost a print of the goal and of each atom of the
    /// counterexample.
    ///
    /// # Cost
    ///
    /// As [`Ctx::ask`]; an answer is kept apart, and a goal not proved comes
    /// with no text, which saves a print of the goal and of each atom of the
    /// counterexample.
    ///
    /// # Called by
    ///
    /// `crate::facts::sized`, `crate::facts::decided`,
    /// `crate::memory::full_in_hand`, `crate::moves::proved`,
    /// `crate::moves::same_cell`.
    pub fn ask_quietly(&mut self, goal: &Value<'r>, origin: Origin) -> Elab<'r, Asked> {
        self.ask_quietly_written(goal, origin)
    }

    fn ask_quietly_written(&mut self, goal: &Value<'r>, origin: Origin) -> Elab<'r, Asked> {
        self.ask_as(goal, origin, true)
    }

    /// [`Ctx::ask`], quiet or not. A quiet answer is remembered apart, so a
    /// caller that shows the error never reads one; a quiet caller reads
    /// the full answer where there is one.
    fn ask_as(&mut self, goal: &Value<'r>, origin: Origin, quiet: bool) -> Elab<'r, Asked> {
        self.bindings_as_values(|ctx| ctx.ask_here(goal, origin, quiet))
    }

    fn ask_here(&mut self, goal: &Value<'r>, origin: Origin, quiet: bool) -> Elab<'r, Asked> {
        let written = self.goal_text(goal)?;
        let full = format!(
            "{}|{:?}|{}|{}|{:?}|{:?}|{}",
            self.locals.len(),
            self.locals.last().map(|local| local.pushed),
            self.depth.0,
            self.token_uses.len(),
            self.cx.innermost_def(),
            origin,
            written
        );
        let key = match quiet {
            true => format!("quiet|{full}"),
            false => full.clone(),
        };
        self.counts.asks += 1;
        let remembered = [&full, &key]
            .into_iter()
            .find_map(|one| self.asked_memo_index.get(one))
            .and_then(|at| self.asked_memo.get(*at));
        if let Some((_, found)) = remembered {
            self.counts.asks_remembered += 1;
            return Ok(found.clone());
        }
        loop {
            let asked = self.ask_once(goal, origin, quiet)?;
            let Asked::Waits(waits) = &asked else {
                self.asked_memo_index
                    .insert(key.clone(), self.asked_memo.len());
                self.asked_memo.push((key, asked.clone()));
                return Ok(asked);
            };
            let mut decided = false;
            match &waits.mentioned_by {
                crate::holes::MentionedBy::Hypothesis { set_aside, .. } => {
                    for aside in set_aside {
                        decided |= self.decide_hole_here(aside.unknown)?;
                    }
                }
                crate::holes::MentionedBy::Goal => {
                    decided = self.decide_hole_here(waits.unknown)?;
                }
            }
            if !decided {
                return Ok(asked);
            }
        }
    }

    /// A goal as text that tells it apart from any other in the same scope:
    /// written with the names in force, and every argument shown. The terms
    /// written for it stay in the store. Taking them back would cut the
    /// store, and every table kept of what it holds would be read again for
    /// the next goal; what nothing reaches goes when the definition is
    /// compacted.
    ///
    /// # Cost
    ///
    /// One [`Ctx::quote`] and one [`lus_core::print::print_term_with`]: the
    /// size of the goal and of the names it reaches. A name stands for its
    /// value, so an index built over the ones before it is one word, where
    /// the value's own form writes each of them out at every place it is
    /// shared.
    ///
    /// # Called by
    ///
    /// [`Ctx::ask_as`].
    fn goal_text(&mut self, goal: &Value<'r>) -> Elab<'r, String> {
        self.quote(goal).map(|term| {
            let names = |name: Name| name.0.to_string();
            lus_core::print::print_term_with(
                self.cx.store(),
                self.cx.signature(),
                &names,
                term,
                lus_core::print::PrintOptions::verbose(),
            )
        })
    }

    /// Decides one hole of the program before the end of its definition,
    /// when its type is fixed, and says whether it holds. One that was not
    /// decided with every hypothesis read is left for the end.
    ///
    /// A hypothesis it needs may itself hold a hole, the `_` of a fact
    /// stated some lines before: that one is decided first, by the same
    /// rule, and the hole is tried again.
    ///
    /// # Cost
    ///
    /// One [`Ctx::decide_hole_within`] at nesting 0: it gives up at once on a
    /// hole tried before at the same stamp. Otherwise a decision of the hole
    /// ([`crate::unify::HoleSolver::solve`]) in an empty scope, with one
    /// [`Ctx::enter_scope`] each way, and the holes it set aside decided in
    /// turn, up to 64 deep.
    ///
    /// # Called by
    ///
    /// [`Ctx::ask_as`], [`Ctx::decide_holes_in`], [`Ctx::decide_in_place`].
    pub(crate) fn decide_hole_here(&mut self, meta: MetaId) -> Elab<'r, bool> {
        self.decide_hole_within(meta, 0)
    }

    /// Decides here each hole of the program that `value` holds, the `_` of
    /// a proof in an argument the search compares, when its type is fixed
    /// (`lang.md` 3.1, "When"), and says whether any was decided.
    ///
    /// # Cost
    ///
    /// One scan of the value for its unknowns
    /// ([`crate::unify::mentioned_metas`], a walk of the whole value) and one
    /// [`Ctx::decide_hole_here`] for each.
    ///
    /// # Called by
    ///
    /// `crate::cases::scrutinee_term`, `crate::tokens::same_argument`.
    pub fn decide_holes_in(&mut self, value: &Value<'r>) -> Elab<'r, bool> {
        self.decide_holes_in_written(value)
    }

    fn decide_holes_in_written(&mut self, value: &Value<'r>) -> Elab<'r, bool> {
        let depth = self.depth();
        let metas = crate::unify::mentioned_metas(&mut self.cx, depth, value)?;
        let mut decided = false;
        for meta in metas {
            decided |= self.decide_hole_here(meta)?;
        }
        Ok(decided)
    }

    fn decide_hole_within(&mut self, meta: MetaId, rec: u32) -> Elab<'r, bool> {
        // A hole not decided before, with nothing changed that it reads, is
        // not decided now: its site, the solutions, the store and the
        // levels are the same. One tried with fewer turns left than now may
        // have stopped short.
        let before = self.hole_stamp();
        if self
            .holes_tried
            .get(&meta)
            .is_some_and(|(stamp, turns)| *stamp == before && *turns <= rec)
        {
            return Ok(false);
        }
        let decided = self.decide_hole_turns(meta, rec)?;
        if !decided && self.cx.work_left() > 0 && self.hole_stamp() == before {
            self.holes_tried.insert(meta, (before, rec));
        }
        Ok(decided)
    }

    /// What deciding a hole reads besides its site: how many sites there
    /// are, the solutions, the rewrites of the store and the levels.
    fn hole_stamp(&self) -> HoleStamp {
        (
            self.sites().len(),
            self.cx.metas().changes(),
            self.cx.store().rewrites(),
            self.levels.edge_count(),
        )
    }

    fn decide_hole_turns(&mut self, meta: MetaId, rec: u32) -> Elab<'r, bool> {
        loop {
            // An unknown that stands for a value put off is no hole: the
            // value the source wrote goes in there ([`Ctx::solve_for`]).
            if self.cx.metas().is_solved(meta)
                || self.cx.metas().mode(meta) != Some(MetaMode::Erased)
                || self.unifier.is_reserved(meta)
            {
                return Ok(false);
            }
            let base = self.meta_base;
            let found = self.found_holes.len();
            let measures = self.searched_measures();
            // The hole is read under the binders of its own site, as it is
            // at the end of the definition: what this scope defines is put
            // away meanwhile.
            let here = self.put_aside();
            let Ctx {
                cx,
                levels,
                hole_sites,
                sites_before,
                tries,
                found_holes,
                hole_budget,
                reports_holes,
                hole_reads,
                texts,
                session,
                module,
                items,
                types,
                cache,
                ..
            } = self;
            let records = cache
                .as_deref()
                .map(|state| state as &dyn crate::holes::HoleRecords<'_>);
            let mut holes = Decide::new(
                HoleSites::new(*sites_before, hole_sites),
                found_holes,
                texts,
                base,
                tries.clone(),
            )
            .naming(crate::print::ModulePrefixes::of(
                session, *module, items, types,
            ))
            .within(*hole_budget)
            .reporting(*reports_holes)
            .keeping(hole_reads)
            .searching(measures)
            .recording(records);
            let solved = crate::unify::HoleSolver::solve(&mut holes, cx, levels, meta);
            self.put_back(here);
            if solved? {
                return Ok(true);
            }
            // A hole that fails with every hypothesis read fails the same
            // way at the end: its error is the first of the definition,
            // before that of the goal that asked for its fact.
            let fails = self.found_holes.get(found).is_some_and(|hole| {
                hole.error.is_some() && hole.set_aside.is_empty() && hole.asked_by.is_none()
            });
            if fails {
                return Err(ElabError::Hole(u32::try_from(found).unwrap_or(u32::MAX)));
            }
            let aside: Vec<MetaId> = self
                .found_holes
                .get(found)
                .map(|hole| hole.set_aside.iter().map(|aside| aside.unknown).collect())
                .unwrap_or_default();
            self.found_holes.truncate(found);
            if rec >= HOLES_IN_A_ROW {
                return Ok(false);
            }
            // Each turn decides a hole that was open, so the turns end.
            let mut decided = false;
            for unknown in aside {
                decided |= self.decide_hole_within(unknown, rec.saturating_add(1))?;
            }
            if !decided {
                return Ok(false);
            }
        }
    }

    fn ask_once(&mut self, goal: &Value<'r>, origin: Origin, quiet: bool) -> Elab<'r, Asked> {
        let abstraction = self.abstraction();
        let closed = self.closed_over(&abstraction, goal, origin)?;
        // The goal is decided alone first, under what the branches of a
        // `match` define and no hypothesis: the scope is read only for a
        // goal that this does not prove (`lang.md` 3.1).
        let mut site = self.site_here(&abstraction, origin, false, Some(goal));
        site.defs_at = crate::hypotheses::refinements(self, &site);
        let (alone, binders) = self.ask_at(closed, &site, quiet, Stages::Alone, None)?;
        let answered = match alone {
            crate::holes::Answer::Proved(proof) => Ok(crate::holes::Answer::Proved(proof)),
            _ => {
                self.read_site(&mut site, Some(goal));
                self.ask_at(closed, &site, quiet, Stages::Scope, binders)
                    .map(|(answer, _)| answer)
            }
        };
        let proof = match answered? {
            crate::holes::Answer::Proved(proof) => proof,
            crate::holes::Answer::Refuted(error) => {
                // A limit says nothing of the goal, so no caller may read it
                // as a goal that does not hold (`lang.md` section 8).
                if crate::holes::is_a_limit(error.code) {
                    let loc = self.loc(origin);
                    return Err(ElabError::of(crate::holes::diagnostic(loc, &error)));
                }
                return Ok(Asked::Refuted(error));
            }
            crate::holes::Answer::Waits(waits) => return Ok(Asked::Waits(waits)),
        };
        // The proof is a function of the binders the goal was closed over:
        // here it is applied to them, as the unknown of a hole is.
        let proof = match abstraction.levels.is_empty() {
            true => proof,
            false => {
                let args: Vec<Value> = abstraction
                    .levels
                    .iter()
                    .map(|level| Value::var(*level))
                    .collect();
                lus_core::eval::apply(&self.cx, proof, self.cx.region().run(args))?
            }
        };
        let depth = self.depth;
        let term = quote(&mut self.cx, depth, &proof, QuoteMode::Folded)?;
        Ok(Asked::Proved(term))
    }

    /// Decides a goal asked at a site, with these stages of the decision,
    /// under the binders the goal is closed over (see [`Ctx::ask_once`]).
    /// The binders a first stage read of a goal it did not prove come back
    /// with the answer.
    fn ask_at(
        &mut self,
        closed: TermId,
        site: &HoleSite<'r>,
        quiet: bool,
        stages: Stages,
        binders: Option<Binders<'r>>,
    ) -> Result<(crate::holes::Answer<'r>, Option<Binders<'r>>), CoreError> {
        // The goal is read under the binders it is closed over, as it is at
        // the end of the definition: the locals of this scope, what its
        // branches define and which of its variables run are named by
        // levels of their own, and are put away meanwhile.
        let here = self.put_aside();
        let base = self.meta_base;
        let measures = self.searched_measures();
        let Ctx {
            cx,
            levels,
            hole_sites,
            sites_before,
            tries,
            found_holes,
            hole_budget,
            reports_holes,
            hole_reads,
            texts,
            session,
            module,
            items,
            types,
            ..
        } = self;
        let mut holes = Decide::new(
            HoleSites::new(*sites_before, hole_sites),
            found_holes,
            texts,
            base,
            tries.clone(),
        )
        .naming(crate::print::ModulePrefixes::of(
            session, *module, items, types,
        ))
        .within(*hole_budget)
        .reporting(*reports_holes)
        .quiet(quiet)
        .keeping(hole_reads)
        .staged(stages)
        .reading_on(binders)
        .searching(measures);
        let answered = holes.ask(cx, levels, closed, site);
        let binders = holes.take_binders();
        self.put_back(here);
        Ok((answered?, binders))
    }

    /// Asks the goal of every hole the checker decides where the hole is
    /// made, as well as at the end of the definition, and keeps each answer
    /// for [`Ctx::asked_in_place`]. Nothing of the language turns it on: it
    /// is how a test asks a goal at a point of a body.
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn ask_holes_in_place(&mut self) {
        self.asks_holes_in_place = true;
    }

    /// Lowers the work the search of one goal of `lang.md` 3.1 may do before
    /// the goal is refused as a limit of the compiler (LUS9003). A run has
    /// the budget of the search itself: this is how a test reaches the limit
    /// in a time a test can take.
    pub fn set_hole_budget(&mut self, work: u64) {
        self.hole_budget = Some(work);
    }

    /// Asks for a report of every hole the run decides, as a dump of the
    /// holes shows them: each one is written out with its goal and its
    /// hypotheses as it is decided. Without it, only a hole that is not
    /// decided is written out, and [`Ctx::found_holes`] gives the others
    /// with no text.
    pub fn report_holes(&mut self) {
        self.reports_holes = true;
    }

    /// Whether the decided holes are reported ([`Ctx::report_holes`]).
    pub fn reports_holes(&self) -> bool {
        self.reports_holes
    }

    /// What each hole answered where it was made, in the order they were
    /// made, when [`Ctx::ask_holes_in_place`] was called.
    pub fn asked_in_place(&self) -> &[(Origin, Asked)] {
        &self.asked_in_place
    }

    /// The holes decided where they were made, by their origin, in the order
    /// they were made: those whose goal held no unknown there (`lang.md`
    /// 3.1, "When").
    pub fn decided_in_place(&self) -> &[Origin] {
        &self.decided_in_place
    }

    /// Whether a type is one of the propositions the checker decides
    /// (`lang.md` section 3). A type it cannot force is not one.
    fn proves_a_proposition(&self, ty: &Value<'r>) -> bool {
        crate::holes::decides_a_hole(&self.cx, ty, 0).is_some()
    }

    /// Every `_` of the statement being elaborated, in the order they were
    /// written, numbered in the whole run.
    pub fn hole_sites(&self) -> HoleSites<'_, 'r> {
        self.sites()
    }

    fn sites(&self) -> HoleSites<'_, 'r> {
        HoleSites::new(self.sites_before, &self.hole_sites)
    }

    /// Every proof hole the run decided or failed to decide, in the order
    /// they were found.
    pub fn found_holes(&self) -> &[FoundHole] {
        &self.found_holes
    }

    // ---- the casts of `lang.md` 3.4 ----------------------------------------

    /// Writes down the mismatch a cast stands at and gives the number its
    /// holes carry, so that an equation the checker cannot prove is the
    /// ordinary type mismatch again.
    ///
    /// # Cost
    ///
    /// Copies the mismatch, which holds the two values and a copy of the stack
    /// of local definitions.
    pub fn add_cast(&mut self, mismatch: &Mismatch<'r>) -> u32 {
        let at = u32::try_from(self.casts.len()).unwrap_or(u32::MAX);
        self.casts.push(Some(mismatch.clone()));
        at
    }

    /// The mismatch a cast stands at, by its number.
    pub fn cast(&self, at: u32) -> Option<&Mismatch<'r>> {
        self.casts.get(at as usize)?.as_ref()
    }

    /// How many casts the definition made so far.
    pub(crate) fn casts_len(&self) -> usize {
        self.casts.len()
    }

    /// Adds a note to each cast made since `from`, for the error it gives
    /// where its equation does not hold.
    pub(crate) fn note_casts_from(&mut self, from: usize, note: &str) {
        for cast in self.casts.iter_mut().skip(from).flatten() {
            cast.notes.push(note.to_string());
        }
    }

    /// The equation between two values as it stands here, for a cast of
    /// `lang.md` 3.4 to keep until its arguments are decided.
    ///
    /// # Cost
    ///
    /// One [`Ctx::unify_at`] (the names of the scope), one copy of the stack of
    /// local definitions ([`lus_core::eval::Cx::save_defs`]) and a copy of the
    /// two values (pointers).
    ///
    /// # Called by
    ///
    /// `crate::expr::check_against`, `crate::expr::array_of_length`.
    pub fn equation_at(
        &mut self,
        origin: Origin,
        found: &Value<'r>,
        expected: &Value<'r>,
    ) -> Box<Mismatch<'r>> {
        let at = self.unify_at(origin);
        let defs = self.cx.save_defs();
        Box::new(Mismatch::between(at, *found, *expected, defs))
    }

    /// The equation the last [`Ctx::unify`] left waiting, when it left one.
    pub fn waiting_equation(&self) -> Option<u32> {
        self.unifier.made()
    }

    /// Whether that equation still waits.
    pub fn equation_waits(&self, mark: u32) -> bool {
        self.unifier.waits(mark)
    }

    /// Takes back an equation a cast of `lang.md` 3.4 has covered.
    pub fn forget_equation(&mut self, mark: u32) {
        self.unifier.forget(mark);
    }

    /// Holds an equation while a cast of `lang.md` 3.4 is worked out over it,
    /// so that nothing reports it before the cast has had its say.
    pub fn hold_equation(&mut self, mark: u32) {
        self.unifier.hold(mark);
    }

    /// Lets a held equation go again, which is what happens when no cast could
    /// be made.
    pub fn release_equation(&mut self, mark: u32) {
        self.unifier.release(mark);
    }

    /// Puts off a cast whose two types are not fixed yet: the other arguments
    /// of the call may still solve what one of them holds (`lang.md` 3.4).
    ///
    /// # Cost
    ///
    /// Constant: it keeps the cast, which holds a copy of its scope.
    pub fn defer_cast(&mut self, cast: DeferredCast<'r>) {
        Rc::make_mut(&mut self.deferred).push(cast);
    }

    /// Gives the unknown that stood for a value the term it stands for
    /// (`lang.md` 3.4).
    ///
    /// The term is read under one variable for each binder in scope and not
    /// under what they are bound to, so a transparent binding stays the name
    /// the source wrote and its value is not written out again.
    ///
    /// It is one equation like any other, so the unifier does the renaming and
    /// the scope check. The unknown was made with [`Ctx::fresh_put_off_meta`],
    /// so nothing solved it before: an equation that would have solved it
    /// waited for it instead. The solution tries each such equation again, and
    /// one the value does not meet is the error of the definition, as it would
    /// be had the value been in from the start. So the term holds the value
    /// the source wrote, or its cast, and never another value an equation gave.
    ///
    /// # Cost
    ///
    /// Builds an environment of one variable for each binder in scope (linear
    /// in the depth), one [`Ctx::eval_in`] of the term, and one [`Ctx::unify`].
    ///
    /// # Called by
    ///
    /// `crate::equal_types::settle_in_scope`,
    /// `crate::equal_types::stands_as_written`, `crate::literal::settle`,
    /// `crate::literal::settle_known`.
    pub fn solve_for(
        &mut self,
        origin: Origin,
        stands_for: &Value<'r>,
        term: TermId,
    ) -> Elab<'r, ()> {
        // A constant is its value as it is written: no cell holds it, and a
        // type reads an array in it as the list of its full cells, where
        // the term holds its values (`lang.md` 2.10, 2.15). The unknown
        // stands under none of the bindings of the scope, so the name of
        // the constant would be out of its reach.
        let value = match self.constant_of(term) {
            Some(written) => written,
            None => {
                let env = (0..self.depth.0).fold(Env::empty(), |env, level| {
                    env.push(self.cx.region(), Value::var(Lvl(level)))
                });
                self.eval_in(&env, term)?
            }
        };
        // The value is in: the unknown is the unifier's to solve, with this
        // value.
        if let Value::Flex(meta, _) = stands_for {
            self.unifier.unreserve(*meta);
        }
        self.unify(origin, &value, stands_for)
    }

    /// The value as written of the local constant `term` names, when it
    /// names one (`lang.md` 2.15).
    fn constant_of(&self, term: TermId) -> Option<Value<'r>> {
        let Some(Term::Var(ix)) = self.cx.store().term(term) else {
            return None;
        };
        let level = Lvl::of_index(self.depth, ix)?;
        self.locals
            .iter()
            .rev()
            .find(|local| local.level == level && local.kind.binds())
            .and_then(|local| local.constant.map(|constant| *constant.get()))
    }

    /// Puts off a literal whose integer type is not fixed yet.
    pub fn defer_literal(&mut self, literal: DeferredLiteral<'r>) {
        self.literals.push(literal);
    }

    /// The literals that waited, taken off the list.
    pub fn take_deferred_literals(&mut self) -> Vec<DeferredLiteral<'r>> {
        std::mem::take(&mut self.literals)
    }

    /// Puts off the default of a binder that nothing fixed yet.
    pub fn defer_default(&mut self, default: crate::call::DeferredDefault<'r>) {
        self.defaults.push(default);
    }

    /// The defaults that wait.
    pub fn deferred_defaults(&self) -> &[crate::call::DeferredDefault<'r>] {
        &self.defaults
    }

    /// The defaults that waited, taken off the list.
    pub fn take_deferred_defaults(&mut self) -> Vec<crate::call::DeferredDefault<'r>> {
        std::mem::take(&mut self.defaults)
    }

    /// Puts off a binder of the table whose number is not fixed yet.
    pub fn defer_instance(&mut self, instance: crate::table::DeferredInstance<'r>) {
        self.instances.push(instance);
    }

    /// The binders of the table that waited, taken off the list.
    pub fn take_deferred_instances(&mut self) -> Vec<crate::table::DeferredInstance<'r>> {
        std::mem::take(&mut self.instances)
    }

    /// Puts off `problem` until one of `blockers` is solved, or until the
    /// statement being elaborated ends ([`Waiting`]).
    ///
    /// # Cost
    ///
    /// One `crate::block::innermost_statement`, a walk up the statements around
    /// the current one, and one push.
    pub fn wait_on(&mut self, blockers: Vec<Value<'r>>, origin: Origin, problem: Waiter<'r>) {
        let statement = crate::block::innermost_statement(self);
        self.waiting.push(Waiting {
            blockers,
            statement,
            origin,
            problem,
        });
    }

    /// Settles what waits on unknowns: each problem one of whose blockers is
    /// solved is tried again, and each problem whose statement `ending` ends
    /// takes its default. Gives whether any problem took its default.
    ///
    /// # Cost
    ///
    /// One force of each blocker of each problem that waits.
    ///
    /// # Called by
    ///
    /// `crate::tokens::settle_statement`, `crate::block::statements_in_scope`,
    /// [`Ctx::end_of_definition`].
    pub fn settle_waiting(&mut self, ending: Ending) -> Elab<'r, bool> {
        if self.waiting.is_empty() {
            return Ok(false);
        }
        let waiting = std::mem::take(&mut self.waiting);
        let mut left = Vec::with_capacity(waiting.len());
        let mut outcome = Ok(());
        let mut defaulted = false;
        for one in waiting {
            if outcome.is_err() {
                left.push(one);
                continue;
            }
            let ends = match ending {
                Ending::Nothing => false,
                Ending::Statement(block, left) => {
                    matches!(one.statement, Some((at, was)) if at == block && was > left)
                }
                Ending::Block(block) => matches!(one.statement, Some((at, _)) if at == block),
                Ending::Definition | Ending::Stuck => true,
            };
            let mut open = Vec::with_capacity(one.blockers.len());
            for blocker in &one.blockers {
                match self.force(blocker) {
                    Ok(Value::Flex(..)) => open.push(*blocker),
                    Ok(_) => {}
                    Err(error) => {
                        outcome = Err(error);
                        break;
                    }
                }
            }
            if outcome.is_err() || (!ends && open.len() == one.blockers.len()) {
                left.push(one);
                continue;
            }
            outcome = match one.problem {
                // A field fixed is what fixed it.
                Waiter::Kept { field, kept } if ends && !open.is_empty() => {
                    defaulted = true;
                    self.unify(one.origin, &field, &kept)
                }
                Waiter::Kept { .. } => Ok(()),
                Waiter::Spelling(_) if !open.is_empty() => Ok(()),
                Waiter::Spelling(lambda) => crate::numbers::lambda_again(self, &lambda),
            };
        }
        // A problem tried again may have started another.
        left.append(&mut self.waiting);
        self.waiting = left;
        outcome.map(|()| defaulted)
    }

    /// How many casts wait, which is what a call notes before it checks its
    /// arguments so that it drains only its own.
    pub fn deferred_casts(&self) -> usize {
        self.deferred.len()
    }

    /// Hands `named` to the cast put off whose unknown is `value`, to be
    /// made equal to it once the cast is in. False when `value` stands for
    /// no cast that waits.
    ///
    /// # Cost
    ///
    /// One [`Ctx::force`] of the value, and one of the unknown of each cast that
    /// waits: linear in their number.
    pub fn name_by_cast(&mut self, value: &Value<'r>, named: NamedBy<'r>) -> Elab<'r, bool> {
        let Value::Flex(meta, _) = self.force(value)? else {
            return Ok(false);
        };
        let mut found = None;
        for (at, cast) in self.deferred.iter().enumerate() {
            if let Value::Flex(stands, _) = self.force(&cast.stands_for)?
                && stands == meta
            {
                found = Some(at);
            }
        }
        match found.and_then(|at| Rc::make_mut(&mut self.deferred).get_mut(at)) {
            Some(cast) => {
                cast.named.push(named);
                Ok(true)
            }
            None => Ok(false),
        }
    }

    /// The casts that waited from `from` on, taken off the list.
    ///
    /// # Cost
    ///
    /// Constant besides moving the casts taken: linear in them.
    pub fn take_deferred_casts(&mut self, from: usize) -> Vec<DeferredCast<'r>> {
        if from >= self.deferred.len() {
            return Vec::new();
        }
        Rc::make_mut(&mut self.deferred).split_off(from)
    }

    /// The scope as the core reads it, for asking the type of a term the
    /// checker built.
    ///
    /// # Cost
    ///
    /// Linear in the locals in scope: one entry for each that binds, the type
    /// cloned (a pointer copy).
    ///
    /// # Called by
    ///
    /// `crate::block::fits`, `crate::cases::scrutinee_type`,
    /// `crate::equal_types::family`, `crate::call::type_of_default`.
    pub fn scope_locals(&self) -> Locals<'r> {
        let mut locals = Locals::new(self.cx.region());
        for local in &self.locals {
            match &local.kind {
                LocalKind::Defined(value) => {
                    locals.push_defined(local.ty, *value);
                }
                kind if kind.binds() => {
                    locals.push_bound(local.ty);
                }
                _ => {}
            }
        }
        locals
    }

    /// The levels a goal closed here is a function of, and the environment
    /// that moves a value onto its binders: the levels of the scope a
    /// solution of a meta made here may name, as
    /// [`lus_core::meta::MetaStore::kept`] gives them.
    ///
    /// # Cost
    ///
    /// One pass over the locals and one environment of as many values as there
    /// are binders: linear in the locals in scope.
    ///
    /// # Called by
    ///
    /// [`Ctx::note_hole_site`], [`Ctx::ask_once`].
    pub(crate) fn abstraction(&self) -> Abstraction<'r> {
        let mut levels = Vec::new();
        let mut values = Vec::with_capacity(self.locals.len());
        for local in &self.locals {
            if !local.kind.binds() {
                continue;
            }
            // A `Defined` local is already in the environment, so it is no
            // argument. A `Bound` one that a `match` defined is one: the
            // unifier reads a spine argument as it stands, and the type of a
            // later local may mention it. The self name of a local
            // function is a rigid variable of the term too: a solution may
            // mention it (`apply(inner, k)` inside `inner`), so it is an
            // argument like any `Bound` local.
            // A name is an argument too: a solution may be written with it,
            // and the meta is applied to the value it stands for
            // (`lang.md` 4.2).
            let named = matches!(local.kind, LocalKind::Defined(_)) && self.cx.is_name(local.level);
            if named
                || matches!(
                    local.kind,
                    LocalKind::Bound
                        | LocalKind::SelfFunction(SelfFunction::Local)
                        | LocalKind::SelfLoop(_)
                )
            {
                let place = Lvl(u32::try_from(levels.len()).unwrap_or(u32::MAX));
                values.push(Value::var(place));
                levels.push(local.level);
            } else {
                values.push(Value::var(OUT_OF_SCOPE));
            }
        }
        let env = Env::empty().extend(self.cx.region(), values);
        Abstraction { levels, env }
    }

    /// The locals that bind these levels, in their order, as their places
    /// in the scope. The levels ascend, as the binders of the scope do, so
    /// one walk of the scope finds them all, however many there are.
    fn binders_at(&self, levels: &[Lvl]) -> Elab<'r, Vec<usize>> {
        let mut found = Vec::with_capacity(levels.len());
        let mut binders = self
            .locals
            .iter()
            .enumerate()
            .filter(|(_, local)| local.kind.binds());
        for level in levels {
            let Some((at, _)) = binders.find(|(_, local)| local.level == *level) else {
                return Err(ElabError::Core(CoreError::BadId));
            };
            found.push(at);
        }
        Ok(found)
    }

    /// The type of a local under the binders of a metavariable: it is written
    /// out with each local moved onto its new variable as it is reached. It
    /// is the one renaming the elaborator does, and it is over types of the
    /// context; a solution is renamed in `unify/rename.rs`.
    fn rename(
        &mut self,
        value: &Value<'r>,
        abstraction: &Abstraction<'r>,
        depth: Lvl,
    ) -> Elab<'r, TermId> {
        let here = self.depth;
        // The new variables are numbered from zero, and so are the locals a
        // branch defined. Under those definitions a new variable would read
        // as the local of the same number and take its value, so the type is
        // written with none in force (`lang.md` 2.6). Written with them, a local a branch defined would be its
        // definition, which holds in that branch alone, and the type is kept
        // for the binder outside it too.
        let defs = self.cx.swap_defs_only(SavedDefs::default());
        // Each variable goes to the binder of the abstraction that stands
        // for its local; one of a local the abstraction leaves out has no
        // index under the new binders.
        let env = &abstraction.env;
        let onto = |level: Lvl| match env.lookup(level.to_index(here)?) {
            Some(Value::Rigid(lus_core::value::Head::Var(place), spine)) if spine.is_empty() => {
                Some(*place)
            }
            _ => None,
        };
        let written = quote_onto(&mut self.cx, here, value, QuoteMode::Folded, depth, &onto);
        self.cx.swap_defs(defs);
        Ok(written?)
    }

    // ---- unification -------------------------------------------------------

    /// Where an equation made here stands.
    ///
    /// # Cost
    ///
    /// One [`Ctx::names`]: constant when the locals have not changed since the
    /// last one.
    pub fn unify_at(&mut self, origin: Origin) -> UnifyAt {
        let names = self.names();
        UnifyAt { origin, names }
    }

    /// The body of a closure under the values its binders stand for: the
    /// result of a function type under the arguments of a call.
    ///
    /// # Cost
    ///
    /// One [`lus_core::eval::close_body`]: the cost of evaluating the body
    /// once.
    ///
    /// # Called by
    ///
    /// `crate::call::call`, `crate::call::apply_named`,
    /// `crate::lambda::binders`, `crate::loops::next_fuel`,
    /// `crate::loops::call_of_self`.
    pub fn close(&self, closure: &Closure<'r>, values: &[Value<'r>]) -> Elab<'r, Value<'r>> {
        Ok(close_body(&self.cx, closure, values, 0)?)
    }

    /// Ends a definition: the equations that waited are tried again, every
    /// proof hole is left open, and what is left is the first error
    /// before reporting any remaining hole.
    ///
    /// # Cost
    ///
    /// The sum of what waits at the end of a definition, each once: the
    /// requests of the last statement ([`crate::tokens::settle_statement`]),
    /// the literals ([`crate::literal::settle`]), the binders of the table
    /// ([`crate::table::settle`]), the equations
    /// ([`Ctx::settle_equations`]), the casts ([`Ctx::settle_casts`]), the
    /// searches for a measure ([`crate::measure_search::run`]) and the decision
    /// of every hole ([`Ctx::decide_holes`]). It is where the bulk of the proof
    /// search of a definition runs.
    ///
    /// # Called by
    ///
    /// `crate::top::declare`, `crate::top::define`.
    pub fn end_of_definition(&mut self) -> Elab<'r, ()> {
        // A request that no statement ended is asked for the last time.
        crate::tokens::settle_statement(self, 0)?;
        // The order is what `lang.md` 3.4 asks for: the equations that wait
        // are tried again and the pinned step of 2.3 is taken first, because
        // what they fix is what tells a cast whether its two types are known;
        // then every cast that waited is settled; then the holes are decided,
        // the equations the casts owe among them.
        // The measures the checker searches come after the casts and before
        // the other holes: a candidate is judged by the decrease holes of its
        // recursion alone, and once one is taken those holes are decided again
        // with everything else (`lang.md` 2.14).
        // A problem that waits on an unknown takes its default where nothing
        // solved it (`compiler.md` 3.3).
        self.settle_waiting(Ending::Definition)?;
        // A literal waits for its integer type until here (`lang.md` 2.3).
        crate::literal::settle(self)?;
        // The binders of the table come next: a literal may be what fixed
        // the number of their trait (`lang.md` 4.7).
        crate::table::settle(self)?;
        self.settle_equations()?;
        self.settle_casts()?;
        crate::measure_search::run(self)?;
        self.decide_holes()
    }

    /// Notes an argument whose class is checked at the end of the definition.
    pub fn note_class_check(&mut self, check: ClassCheck<'r>) {
        self.class_checks.push(check);
    }

    /// Notes the binder a call left out that a metavariable stands for. The
    /// call made the metavariable, so a rewind to before it drops the note
    /// with it.
    pub fn note_left_out(&mut self, meta: MetaId, left_out: LeftOut) {
        self.left_out.insert(meta, left_out);
    }

    /// The binder a call left out that a metavariable stands for, when it
    /// stands for one.
    pub fn left_out(&self, meta: MetaId) -> Option<&LeftOut> {
        self.left_out.get(&meta)
    }

    /// The class checks of the definition, taken off the context.
    pub fn take_class_checks(&mut self) -> Vec<ClassCheck<'r>> {
        std::mem::take(&mut self.class_checks)
    }

    /// Notes a `constant` the checker runs at the end of the definition.
    pub fn note_const(&mut self, site: ConstSite<'r>) {
        self.const_sites.push(site);
    }

    /// Whether the unknown `meta`, a term, is the head of what stands for a
    /// `constant` or a call the checker runs until the checker computes it.
    ///
    /// # Cost
    ///
    /// Linear in the `constant` sites noted, with a look at the head of the node
    /// of each.
    ///
    /// # Called by
    ///
    /// `crate::constant::parts`.
    pub fn stands_for_a_constant(&self, meta: TermId) -> bool {
        let store = self.cx.store();
        let head = |node: TermId| match store.term(node) {
            Some(Term::App(fun, _)) => store.term(fun),
            other => other,
        };
        let Some(Term::Meta(wanted)) = store.term(meta) else {
            return false;
        };
        self.const_sites
            .iter()
            .any(|site| matches!(head(site.node), Some(Term::Meta(found)) if found == wanted))
    }

    /// The `constant` sites of the definition, taken off the context.
    pub fn take_const_sites(&mut self) -> Vec<ConstSite<'r>> {
        std::mem::take(&mut self.const_sites)
    }

    /// Notes an argument given to a key, checked to be closed at the end of
    /// the definition.
    pub fn note_key(&mut self, site: KeySite<'r>) {
        self.key_sites.push(site);
    }

    /// Puts back sites taken off the context before the ones noted since:
    /// a local function lifted to a definition settles its own while those
    /// of the definition around it wait.
    ///
    /// # Cost
    ///
    /// Linear in the sites noted since `consts` and `keys` were taken off.
    pub fn put_back_sites(&mut self, consts: Vec<ConstSite<'r>>, keys: Vec<KeySite<'r>>) {
        let consts_since = std::mem::replace(&mut self.const_sites, consts);
        self.const_sites.extend(consts_since);
        let keys_since = std::mem::replace(&mut self.key_sites, keys);
        self.key_sites.extend(keys_since);
    }

    /// The key sites of the definition, taken off the context.
    pub fn take_key_sites(&mut self) -> Vec<KeySite<'r>> {
        std::mem::take(&mut self.key_sites)
    }

    /// Says which expression is the value of the top-level definition being
    /// elaborated: the one place where `memory.static` is called
    /// (`lang.md` 2.2). Gives back what was set before.
    pub fn set_static_site(&mut self, site: Option<ExprId>) -> Option<ExprId> {
        std::mem::replace(&mut self.static_site, site)
    }

    /// Whether `expr` is that place. It is one call, so asking takes it.
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn take_static_site(&mut self, expr: ExprId) -> bool {
        let found = self.static_site == Some(expr);
        if found {
            self.static_site = None;
        }
        found
    }

    /// Enters or leaves a `constant`, and gives how many it stood inside before.
    pub fn set_inside_const(&mut self, count: u32) -> u32 {
        std::mem::replace(&mut self.inside_const, count)
    }

    /// How many `constant` the expression being elaborated stands inside.
    pub fn inside_const(&self) -> u32 {
        self.inside_const
    }

    /// Says whether the body being elaborated is the body of a function the
    /// checker runs, and gives what was said before, which the caller puts
    /// back.
    pub fn set_checker_body(&mut self, runs: bool) -> bool {
        std::mem::replace(&mut self.checker_body, runs)
    }

    /// Sets how many branches of a `match` on a value of the program the
    /// expression stands in, and gives what was set before.
    pub fn set_branches_on_input(&mut self, count: u32) -> u32 {
        std::mem::replace(&mut self.branches_on_input, count)
    }

    /// How many branches of a `match` on a value of the program the
    /// expression being elaborated stands in: a path the checker does not
    /// decide when it is one or more (`lang.md` 2.15).
    pub fn branches_on_input(&self) -> u32 {
        self.branches_on_input
    }

    /// True in the body of a function the checker runs (`lang.md` 2.15).
    pub fn checker_body(&self) -> bool {
        self.checker_body
    }

    /// Says which functions the item writes its own type or its value with:
    /// a definition at the top level or a declared function.
    pub fn set_own_functions(&mut self, functions: Vec<FunctionId>) {
        self.own_functions = functions;
    }

    /// True when the item writes its own type or its value with this
    /// function, so a result `constant U` stands on it (`lang.md` 2.15).
    ///
    /// # Cost
    ///
    /// Linear in the functions the item writes itself with.
    pub fn is_own_function(&self, function: FunctionId) -> bool {
        self.own_functions.contains(&function)
    }

    /// Lets a result `constant U` stand on a local function that a block binds
    /// and that is made a definition at the top level (`lang.md` 2.15), while
    /// it is elaborated. Gives back whether it was not allowed before.
    ///
    /// # Cost
    ///
    /// Linear in the functions the item writes itself with.
    pub fn allow_own_function(&mut self, function: FunctionId) -> bool {
        if self.own_functions.contains(&function) {
            return false;
        }
        self.own_functions.push(function);
        true
    }

    /// Records a local function made a definition that takes locals of its
    /// scope first, so that a call of its name gives them.
    pub fn set_lifted(&mut self, global: GlobalId, lifted: crate::function::Lifted) {
        self.lifted.insert(global, lifted);
    }

    /// Forgets what [`Ctx::set_lifted`] recorded of the globals from
    /// `first` on: an attempt at a statement that starts again makes its
    /// globals anew, under the same ids.
    pub fn forget_lifted_from(&mut self, first: GlobalId) {
        self.lifted.retain(|global, _| *global < first);
    }

    /// The local functions made definitions from `first` on, each with the
    /// expression that writes it.
    ///
    /// # Cost
    ///
    /// One lookup in the signature for each local function lifted from `first`
    /// on, each a step of an ordered map.
    pub fn lifted_from(&self, first: GlobalId) -> Vec<(GlobalId, ExprId)> {
        self.lifted
            .range(first..)
            .filter(|(global, lifted)| {
                self.cx
                    .signature()
                    .global(**global)
                    .is_some_and(|decl| decl.ty == lifted.ty)
            })
            .filter_map(|(global, lifted)| Some((*global, lifted.site?)))
            .collect()
    }

    /// What [`Ctx::set_lifted`] recorded of a global, if anything.
    ///
    /// # Cost
    ///
    /// One lookup in the signature and one in the ordered map of lifted
    /// functions: logarithmic in the functions lifted.
    pub fn lifted(&self, global: GlobalId) -> Option<&crate::function::Lifted> {
        let decl = self.cx.signature().global(global)?;
        self.lifted
            .get(&global)
            .filter(|lifted| lifted.ty == decl.ty)
    }

    /// Takes back what [`Ctx::allow_own_function`] allowed.
    pub fn forget_own_function(&mut self, function: FunctionId) {
        self.own_functions.retain(|own| *own != function);
    }

    /// Says where the source wrote the type of the parameter at that level.
    ///
    /// # Cost
    ///
    /// A scan of the locals from the innermost for the level.
    pub fn set_written_at(&mut self, level: Lvl, origin: Origin) {
        if let Some(local) = self
            .locals
            .iter_mut()
            .rev()
            .find(|local| local.level == level)
        {
            local.written_at = Some(origin);
        }
    }

    /// Says that the binder at `level` is one its function's type calls
    /// through: a call through it is a term (rule 6 of `lang.md` 1.3). It
    /// stays in the program, and in hand.
    ///
    /// # Cost
    ///
    /// A scan of the locals from the innermost for the level.
    pub fn set_known(&mut self, level: Lvl) {
        if let Some(local) = self
            .locals
            .iter_mut()
            .rev()
            .find(|local| local.level == level)
        {
            local.known = true;
            self.tell_program();
        }
    }

    /// Marks the local at that level as a key.
    ///
    /// # Cost
    ///
    /// A scan for the local, then [`Ctx::tell_program`]: it tells evaluation
    /// about every variable of the program again, a square of their number.
    ///
    /// # Called by
    ///
    /// `crate::function::open_signature`, `crate::function::binders_and_result`.
    pub fn set_key(&mut self, level: Lvl) {
        if let Some(local) = self
            .locals
            .iter_mut()
            .rev()
            .find(|local| local.level == level)
        {
            local.key = true;
            // A key is closed, though it is a variable (`lang.md` 2.15). It
            // is still in hand (`lang.md` 2.10).
            local.in_program = false;
            self.tell_program();
        }
    }

    /// Says which `loop`s and functions of the definition being elaborated
    /// take a fuel the checker makes, because the structural check refused
    /// them (`lang.md` 2.14). The set holds for every attempt at the
    /// definition until it is set again.
    ///
    /// # Cost
    ///
    /// Linear in the sites: it builds the set again.
    pub fn set_fuelled(&mut self, fuelled: &[SourceExpr]) {
        self.fuelled = fuelled.iter().map(|site| (*site, ())).collect();
    }

    /// Whether the `loop` or the function this expression of the tree being
    /// elaborated writes takes a fuel the checker makes.
    ///
    /// # Cost
    ///
    /// One lookup in a map: logarithmic in the sites.
    pub fn is_fuelled(&self, expr: ExprId) -> bool {
        self.fuelled.contains_key(&self.written(expr))
            || self
                .member
                .as_ref()
                .is_some_and(|member| member.value == Some(expr))
    }

    /// The order of measures an earlier attempt at the statement found for
    /// the recursion this expression writes, when no one measure proves it
    /// (`lang.md` 2.14).
    ///
    /// # Cost
    ///
    /// One lookup in a map: logarithmic in the orders.
    ///
    /// # Called by
    ///
    /// `crate::measure_search::begin`.
    pub(crate) fn order_of(&self, expr: ExprId) -> Option<Vec<u32>> {
        if let Some(member) = self
            .member
            .as_ref()
            .filter(|member| member.value == Some(expr))
            && member.mode == crate::cycle_order::Mode::Fuel
        {
            return self.cycles.orders.get(&member.item).cloned();
        }
        self.orders.get(&self.written(expr)).cloned()
    }

    /// Keeps the order of measures found for the recursion written at
    /// `origin`, for the attempts at the statement that follow.
    ///
    /// # Cost
    ///
    /// One lookup of the site written at `origin` and one insertion in an
    /// ordered map: logarithmic in the orders kept.
    ///
    /// # Called by
    ///
    /// `crate::measure_search::choose`.
    pub(crate) fn set_order(&mut self, origin: Origin, order: Vec<u32>) {
        if let Some(site) = self.written_at(origin) {
            self.orders.insert(site, order);
            self.new_order = true;
        }
    }

    /// Whether the last attempt found an order of measures, which the
    /// statement is elaborated again with; and forgets that it did.
    ///
    /// # Called by
    ///
    /// `crate::top::attempts_short`.
    pub(crate) fn take_new_order(&mut self) -> bool {
        std::mem::take(&mut self.new_order)
    }

    /// What the runs learned of the cycles of forward declarations that no
    /// parameter proves.
    pub(crate) fn cycles(&self) -> &crate::cycle_order::Cycles {
        &self.cycles
    }

    /// The same, to change.
    pub(crate) fn cycles_mut(&mut self) -> &mut crate::cycle_order::Cycles {
        &mut self.cycles
    }

    /// The member of a cycle the statement being elaborated defines.
    pub(crate) fn member(&self) -> Option<&crate::cycle_order::Member> {
        self.member.as_ref()
    }

    /// The same, to change.
    pub(crate) fn member_mut(&mut self) -> Option<&mut crate::cycle_order::Member> {
        self.member.as_mut()
    }

    /// What the run adds to the statement being elaborated, which the
    /// statement's key in the cache reads: 0 for a statement elaborated as
    /// it is written, and otherwise a hash of the run that orders its cycle
    /// (the one that fills the tables, or the one that gives the fuel), the
    /// member's place in its cycle and the order it is given. A statement is
    /// elaborated differently in each, so no run takes another's record.
    ///
    /// # Cost
    ///
    /// Constant: the value is set where the statement begins.
    pub fn statement_mode(&self) -> u64 {
        self.statement_mode
    }

    /// Sets what the run adds to the statement that begins.
    pub(crate) fn set_statement_mode(&mut self, mode: u64) {
        self.statement_mode = mode;
    }

    /// Says which member of a cycle the statement defines, or none.
    pub(crate) fn set_member(&mut self, member: Option<crate::cycle_order::Member>) {
        self.member = member;
    }

    /// Forgets the orders of the statement that ended.
    ///
    /// # Called by
    ///
    /// `crate::top::until_it_ends`.
    pub(crate) fn clear_orders(&mut self) {
        self.orders.clear();
        self.new_order = false;
    }

    /// The expression an origin was made for, when it was made for one. It is
    /// what names a `loop` or a function across a rewind, which hands the
    /// origins out again.
    ///
    /// # Cost
    ///
    /// Constant: the site of the origin holds the key of its node.
    ///
    /// # Called by
    ///
    /// `crate::top::unproved`, `crate::top::made_unproved`.
    pub fn written_at(&self, origin: Origin) -> Option<SourceExpr> {
        let at = usize::try_from(origin.0.checked_sub(1)?).ok()?;
        match self.origins.get(at)?.key? {
            (module, NodeKind::Expr, expr) => Some(SourceExpr { module, expr }),
            _ => None,
        }
    }

    /// The expression of the tree being elaborated, the module's or one the
    /// checker wrote in its place, as [`Ctx::written_at`] names it.
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn written(&self, expr: ExprId) -> SourceExpr {
        SourceExpr {
            module: self.tree_key(),
            expr: index_of(expr.index()),
        }
    }

    /// The unknowns of the measures the checker is still searching.
    fn searched_measures(&self) -> Vec<MetaId> {
        self.searches.iter().map(|search| search.meta).collect()
    }

    /// Registers the search for the measure of a recursion and gives its
    /// place, which its calls name it by.
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn register_search(&mut self, search: Search<'r>) -> u32 {
        self.searches.push(search);
        u32::try_from(self.searches.len().saturating_sub(1)).unwrap_or(u32::MAX)
    }

    /// Notes that a hole site is a decrease the loop of a search owes.
    pub fn note_search_site(&mut self, search: u32, site: usize) {
        if let Some(found) = self.searches.get_mut(search as usize) {
            found.sites.push(site);
        }
    }

    /// The searches of the definition, taken off the context to be run.
    pub fn take_searches(&mut self) -> Vec<Search<'r>> {
        std::mem::take(&mut self.searches)
    }

    /// How many searches the definition has registered so far: the place
    /// the next one takes.
    pub fn searches_len(&self) -> usize {
        self.searches.len()
    }

    /// Puts back searches taken off the context that have not run, before
    /// any registered since.
    pub(crate) fn put_back_searches(&mut self, searches: Vec<Search<'r>>) {
        let since = std::mem::replace(&mut self.searches, searches);
        self.searches.extend(since);
    }

    /// Tries the holes of some sites alone and takes back all it did: the
    /// first hole that did not hold, or `None` when all held. The search for a
    /// measure asks this once for each candidate (`lang.md` 2.14).
    ///
    /// # Cost
    ///
    /// One decision of the holes of the sites alone
    /// ([`crate::holes::Decide::attempt`]), taking back all it did. The search
    /// for a measure calls it once for each candidate.
    ///
    /// # Called by
    ///
    /// `crate::measure_search::choose`.
    pub fn attempt_sites(&mut self, sites: &[usize]) -> Elab<'r, Option<FoundHole>> {
        let base = self.meta_base;
        let Ctx {
            cx,
            levels,
            hole_sites,
            sites_before,
            tries,
            found_holes,
            hole_budget,
            reports_holes,
            hole_reads,
            texts,
            session,
            module,
            items,
            types,
            ..
        } = self;
        let mut holes = Decide::new(
            HoleSites::new(*sites_before, hole_sites),
            found_holes,
            texts,
            base,
            tries.clone(),
        )
        .naming(crate::print::ModulePrefixes::of(
            session, *module, items, types,
        ))
        .within(*hole_budget)
        .reporting(*reports_holes)
        .keeping(hole_reads);
        Ok(holes.attempt(cx, levels, sites)?)
    }

    /// Whether the two sides of the decrease a site owes are one value by
    /// conversion: the measure the unknown of the search holds stays at that
    /// call (`lang.md` 2.14). A site whose goal is no `NaturalLess` stays
    /// nowhere.
    ///
    /// # Cost
    ///
    /// The goal opened under fresh variables, its head read
    /// ([`lus_core::arith::goal::goal_head`]), and one conversion.
    ///
    /// # Called by
    ///
    /// `crate::measure_search::column`.
    pub(crate) fn site_sides_convert(&mut self, site: usize) -> Elab<'r, bool> {
        use lus_core::arith::goal::{Head, Order, goal_head};
        let Some((meta, arity)) = self
            .hole_sites()
            .get(site)
            .and_then(|site| site.meta.map(|meta| (meta, site.arity)))
        else {
            return Ok(false);
        };
        if self.cx.metas().is_solved(meta) {
            return Ok(false);
        }
        let ty = lus_core::meta::closed_type(&mut self.cx, meta)?;
        let goal = match arity.0 {
            0 => ty,
            count => {
                let Value::Pi(closure, _) = self.force(&ty)? else {
                    return Ok(false);
                };
                let fresh: Vec<Value<'r>> = (0..count).map(|at| Value::var(Lvl(at))).collect();
                self.close(&closure, &fresh)?
            }
        };
        let Head::Order(Order::NaturalLess, small, big) = goal_head(&self.cx, &goal)? else {
            return Ok(false);
        };
        let at = lus_core::conv::ConvAt {
            depth: arity,
            mode: lus_core::conv::ConvMode::Full,
            origin: Origin::CHECKER,
        };
        let Ctx { cx, levels, .. } = self;
        let found =
            lus_core::conv::convert(cx, levels, at, &small, &big, &mut lus_core::conv::NoSolving)?;
        Ok(found.is_equal())
    }

    /// The solution a metavariable made here takes to stand for a value of
    /// this scope: the value written in the scope of the metavariable, and
    /// the same as a term there.
    ///
    /// It is worked out where the scope stands and kept, so that the value
    /// can be given to the metavariable later, when the scope is gone.
    ///
    /// # Cost
    ///
    /// One renaming of the whole value into the scope of the metavariable
    /// ([`crate::unify::written_in_scope`]), and an evaluation of what it
    /// wrote where the value could not stand as it is.
    ///
    /// # Called by
    ///
    /// `crate::measure_search::candidates`.
    pub fn solution_here(
        &mut self,
        meta: MetaId,
        value: &Value<'r>,
    ) -> Elab<'r, (Value<'r>, TermId)> {
        let depth = self.depth;
        match crate::unify::written_in_scope(&mut self.cx, meta, depth, value)? {
            Some(written) => Ok(written),
            None => Err(ElabError::Core(CoreError::Malformed)),
        }
    }

    /// Tries every waiting equation again and takes the pinned step of
    /// `lang.md` 2.3, before the casts of 3.4 are settled.
    fn settle_equations(&mut self) -> Elab<'r, ()> {
        let Ctx {
            cx,
            levels,
            unifier,
            ..
        } = self;
        end_error(unifier.settle(cx, levels))
    }

    /// Settles every cast that still waits (`lang.md` 3.4).
    ///
    /// Nothing can fix the two types any more, so each one is tried as it
    /// stands, and the unknown that stood for the value is solved either way:
    /// with the cast when one was made, and with the value as it was written
    /// otherwise. What is left over then is an ordinary equation again.
    fn settle_casts(&mut self) -> Elab<'r, ()> {
        let mut owed = None;
        for cast in self.take_deferred_casts(0) {
            if let Err(error) = crate::equal_types::settle(self, cast, Settle::Last) {
                owed = owed.or(Some(error));
            }
        }
        match owed {
            Some(error) => Err(error),
            None => Ok(()),
        }
    }

    /// Decides every hole of the definition and reports the first error that
    /// is left.
    fn decide_holes(&mut self) -> Elab<'r, ()> {
        self.holes_decided = true;
        self.classify_late_holes();
        let base = self.meta_base;
        let first_hole = self.found_holes.len();
        let Ctx {
            cx,
            levels,
            unifier,
            hole_sites,
            sites_before,
            tries,
            found_holes,
            hole_budget,
            reports_holes,
            hole_reads,
            texts,
            session,
            module,
            items,
            types,
            ..
        } = self;
        let mut holes = Decide::new(
            HoleSites::new(*sites_before, hole_sites),
            found_holes,
            texts,
            base,
            tries.clone(),
        )
        .naming(crate::print::ModulePrefixes::of(
            session, *module, items, types,
        ))
        .within(*hole_budget)
        .reporting(*reports_holes)
        .keeping(hole_reads);
        let ended = unifier.decide(cx, levels, &mut AtEnd(&mut holes));
        // A hole that was not decided leaves its metavariable unsolved, so the
        // unifier answers `Unsolved` for the very hole that has a better error
        // of its own (`lang.md` section 3). The hole's error wins.
        if let Some(at) = self
            .found_holes
            .iter()
            .skip(first_hole)
            .position(|hole| hole.error.is_some())
        {
            let at = u32::try_from(first_hole.saturating_add(at)).unwrap_or(u32::MAX);
            // An equation a cast of `lang.md` 3.4 owes is not a hole the
            // program wrote: what a reader wrote is the value whose type
            // differs, so the error is the ordinary type mismatch, with the
            // equation and what the decision showed as its notes.
            // A limit says nothing of the two types, so it is no mismatch.
            if let Some(hole) = self.found_holes.get(at as usize)
                && let Some(AskedBy::Cast(which)) = hole.asked_by
                && !hole_is_a_limit(hole)
                && let Some(mismatch) = self.cast(which).cloned()
            {
                return Err(ElabError::CastFailed(Box::new(CastFailure {
                    mismatch: Box::new(mismatch),
                    hole: Some(at),
                    notes: Vec::new(),
                })));
            }
            return Err(ElabError::Hole(at));
        }
        end_error(ended)
    }

    /// Marks erased every `_` of the definition still open whose type is a
    /// goal the checker decides now that unification has fixed it, so it is
    /// decided with the rest (`lang.md` 3.1, "When"): a proof is erased
    /// wherever it is written (section 3).
    ///
    /// # Cost
    ///
    /// One [`crate::holes::decides_a_hole`] for each `_` of the definition
    /// that is open and not erased.
    fn classify_late_holes(&mut self) {
        let metas: Vec<MetaId> = self.sites().iter().filter_map(|site| site.1.meta).collect();
        for site in metas {
            // A `_` may have been made one with an unknown the call made for
            // its binder: that unknown is the hole now.
            let meta = match lus_core::eval::force(&self.cx, Value::Flex(site, Spine::new())) {
                Ok(Value::Flex(meta, _)) => meta,
                _ => continue,
            };
            let open = !self.cx.metas().is_solved(meta)
                && self.cx.metas().mode(meta) == Some(MetaMode::Runtime);
            let Some(ty) = self.cx.metas().ty(meta).cloned().filter(|_| open) else {
                continue;
            };
            if self.proves_a_proposition(&ty) {
                self.cx.metas_mut().set_erased(meta);
                self.unifier.note_searched(meta);
            }
        }
    }

    /// The error of the first cast of `lang.md` 3.4 that stands before a place
    /// and whose equation the checker refutes, when there is one.
    ///
    /// A definition gives the first error in it (`lang.md` section 8). The
    /// verdict on a cast comes at the end of the definition, so an error the
    /// body raised on the way out would otherwise win over a cast that stands
    /// before it. The equations of those casts are decided here instead, in
    /// the order the casts stand in the source.
    ///
    /// # Cost
    ///
    /// A scan of the hole sites of the definition (linear in them, with one
    /// [`Ctx::loc`] each), a sort of the casts found, and for each the decision
    /// of its hole ([`crate::unify::HoleSolver::solve`]) until one fails, with
    /// the local definitions set aside. Asked once for each error the body
    /// raises.
    ///
    /// # Called by
    ///
    /// `crate::error::Ctx::diagnostic`.
    pub fn cast_before(&mut self, place: Loc) -> Option<ElabError<'r>> {
        if self.holes_decided {
            return None;
        }
        let mut sites: Vec<(Loc, usize)> = Vec::new();
        for (at, site) in self.sites().since(self.first_hole_site) {
            if !matches!(site.asked_by, Some(AskedBy::Cast(_))) {
                continue;
            }
            let loc = self.loc(site.origin);
            if loc < place {
                sites.push((loc, at));
            }
        }
        if sites.is_empty() {
            return None;
        }
        // Left to right, so that the cast a reader meets first is the one the
        // definition reports.
        sites.sort_by_key(|(loc, at)| (*loc, *at));
        let metas: Vec<MetaId> = sites
            .iter()
            .filter_map(|(_, at)| self.sites().get(*at).and_then(|site| site.meta))
            .collect();
        let base = self.meta_base;
        let first_hole = self.found_holes.len();
        let Ctx {
            cx,
            levels,
            hole_sites,
            sites_before,
            tries,
            found_holes,
            hole_budget,
            reports_holes,
            hole_reads,
            texts,
            session,
            module,
            items,
            types,
            ..
        } = self;
        let mut holes = Decide::new(
            HoleSites::new(*sites_before, hole_sites),
            found_holes,
            texts,
            base,
            tries.clone(),
        )
        .naming(crate::print::ModulePrefixes::of(
            session, *module, items, types,
        ))
        .within(*hole_budget)
        .reporting(*reports_holes)
        .keeping(hole_reads);
        // The error may leave a `match` branch with what it defined still in
        // force. The casts are decided as at the end of the definition, with
        // no such definition: what a branch says holds in it alone
        // (`lang.md` 2.6).
        let held = cx.swap_defs(SavedDefs::default());
        for meta in metas {
            if cx.metas().is_solved(meta) {
                continue;
            }
            // A hole the core gave up on says nothing, and the error the
            // definition already has is the one reported.
            if holes.solve(cx, levels, meta).is_err() {
                break;
            }
        }
        cx.swap_defs(held);
        let at = self
            .found_holes
            .iter()
            .skip(first_hole)
            .position(|hole| hole.error.is_some())?;
        let at = u32::try_from(first_hole.saturating_add(at)).unwrap_or(u32::MAX);
        let hole = self.found_holes.get(at as usize)?;
        let Some(AskedBy::Cast(which)) = hole.asked_by else {
            return None;
        };
        if hole_is_a_limit(hole) {
            return Some(ElabError::Hole(at));
        }
        let mismatch = self.cast(which).cloned()?;
        Some(ElabError::CastFailed(Box::new(CastFailure {
            mismatch: Box::new(mismatch),
            hole: Some(at),
            notes: Vec::new(),
        })))
    }

    /// Gives an unknown of this scope a term written at this depth, where
    /// [`crate::unify::Unifier::solve_written`] may; false where the caller
    /// is to unify the term's value with the unknown instead.
    ///
    /// # Cost
    ///
    /// As [`crate::unify::Unifier::solve_written`].
    ///
    /// # Called by
    ///
    /// `crate::tokens::take_cast`.
    pub(crate) fn solve_written(&mut self, unknown: &Value<'r>, term: TermId) -> Elab<'r, bool> {
        let Value::Flex(meta, _) = unknown else {
            return Ok(false);
        };
        if self.cx.metas().depth(*meta) != self.depth {
            return Ok(false);
        }
        let Ctx {
            cx,
            levels,
            unifier,
            ..
        } = self;
        match unifier.solve_written(cx, levels, unknown, term) {
            Ok(done) => Ok(done),
            Err(UnifyError::Mismatch(mismatch)) => Err(ElabError::Mismatch(mismatch)),
            Err(UnifyError::Core(error)) => Err(ElabError::Core(error)),
        }
    }

    /// [`Ctx::unify`] of the type `found` of a term with the type `expected`
    /// asked of it, where a type at one level is a type at every level above
    /// (`lang.md` 1.4): a sort in `found` may be at a lower level than the
    /// one it meets in `expected`.
    ///
    /// # Cost
    ///
    /// As [`Ctx::unify`].
    ///
    /// # Called by
    ///
    /// `crate::expr::check_against`, `crate::expr::check_result`,
    /// `crate::call::default_here`.
    pub fn fit(&mut self, origin: Origin, found: &Value<'r>, expected: &Value<'r>) -> Elab<'r, ()> {
        let at = self.unify_at(origin);
        let types = self.types_in_scope();
        let Ctx {
            cx,
            levels,
            unifier,
            ..
        } = self;
        match unifier.fit(cx, levels, at, types, found, expected) {
            Ok(()) => Ok(()),
            Err(UnifyError::Mismatch(mismatch)) => Err(ElabError::Mismatch(mismatch)),
            Err(UnifyError::Core(error)) => Err(ElabError::Core(error)),
        }
    }

    /// Makes `found` equal to `expected`. An equation that waits is not an
    /// error yet.
    ///
    /// # Cost
    ///
    /// One [`Ctx::unify_at`] and one [`crate::unify::Unifier::unify`]: a
    /// comparison of the two values that solves the unknowns it meets, and
    /// keeps the equation when it must wait. See its own Cost.
    ///
    /// # Called by
    ///
    /// `crate::block::in_front`, `crate::call::match_with`,
    /// `crate::call::build_units`, `crate::call::put_in_defaults`,
    /// `crate::call::settle_units`.
    pub fn unify(
        &mut self,
        origin: Origin,
        found: &Value<'r>,
        expected: &Value<'r>,
    ) -> Elab<'r, ()> {
        let at = self.unify_at(origin);
        // Conversion reads the type of a variable of this scope (`lang.md`
        // 1.5).
        let types = self.types_in_scope();
        let Ctx {
            cx,
            levels,
            unifier,
            ..
        } = self;
        match unifier.unify(cx, levels, at, types, found, expected) {
            Ok(()) => Ok(()),
            Err(UnifyError::Mismatch(mismatch)) => Err(ElabError::Mismatch(mismatch)),
            Err(UnifyError::Core(error)) => Err(ElabError::Core(error)),
        }
    }

    // ---- going back --------------------------------------------------------

    /// The point the elaboration stands at now, which [`Ctx::rewind`] takes
    /// the context back to. It is what lets a definition be elaborated again
    /// another way once the first attempt is known to be the wrong one.
    ///
    /// # Cost
    ///
    /// Copies a good part of the context: the scope but its locals, the
    /// unifier with its waiting equations, the defaults, the searches, the
    /// requests, the pending proofs of `Full` and the memory state; the rest
    /// are lengths. The table of what is bound in front, the deferred casts,
    /// the binders whose type waits and the metas the unifier was told of are
    /// shared with the context, and copied only where one changes while the
    /// checkpoint holds it. A caller that takes one for each attempt pays
    /// this for each.
    ///
    /// # Called by
    ///
    /// [`Ctx::attempt`], [`Ctx::probe`], `crate::block::in_front`,
    /// `crate::moves::moved`, `crate::top::attempts_short`.
    pub fn checkpoint(&mut self) -> Checkpoint<'r> {
        Checkpoint {
            moved_names: self.moved_names.len(),
            module: self.module,
            statement: self.statement,
            store: self.cx.store().mark(),
            signature: self.cx.mark_signature(),
            metas: self.cx.metas_mut().mark(),
            levels: self.levels.mark(),
            binder_types: self.hole_reads.binder_types_kept(),
            unifier: self.unifier.clone(),
            scope: self.scope_but_locals(),
            locals_log: self.locals_log.len(),
            rebinds: self.rebinds.len(),
            joins: self.joins.len(),
            stale: self.stale.len(),
            kept_terms: self.kept_terms,
            tries: self.tries.count(),
            origins: self.origins.len(),
            definitions: self.definitions.len(),
            definition: self.definition,
            current: self.definition().copied(),
            meta_base: self.meta_base,
            hole_sites: self.sites().len(),
            asked_in_place: self.asked_in_place.len(),
            first_hole_site: self.first_hole_site,
            found_holes: self.found_holes.len(),
            holes_decided: self.holes_decided,
            asked_memo: self.asked_memo.len(),
            casts: self.casts.len(),
            deferred: self.deferred.clone(),
            literals: self.literals.len(),
            spellings: self.spellings.clone(),
            defaults: self.defaults.clone(),
            instances: self.instances.clone(),
            waiting: self.waiting.clone(),
            searches: self.searches.clone(),
            class_checks: self.class_checks.len(),
            const_sites: self.const_sites.len(),
            key_sites: self.key_sites.len(),
            left_out: self.cx.metas().count(),
            in_front: self.in_front.clone(),
            absent: self.absent.clone(),
            replaced: self.replaced.len(),
            requests: self.requests.clone(),
            pending_full: self.pending_full.clone(),
            pending_units: self.pending_units.clone(),
            memory: self.memory.clone(),
            stopped: self.stopped.is_some(),
        }
    }

    /// Says that a value made since the last checkpoint is kept past its
    /// rewind, so the terms it stands on stay.
    pub fn note_kept_terms(&mut self) {
        self.kept_terms = self.kept_terms.saturating_add(1);
    }

    /// How many values were kept past a rewind so far.
    pub fn kept_terms(&self) -> u64 {
        self.kept_terms
    }

    /// [`Ctx::rewind`], except that every term made since stays in the store:
    /// a value found in the walk that is undone, and kept past it, stands on
    /// them. Those terms name no metavariable, so nothing reads what the
    /// rewind takes back through them.
    ///
    /// # Cost
    ///
    /// One [`Ctx::go_back`] that leaves the terms in the store.
    ///
    /// # Called by
    ///
    /// `crate::moves::undo`.
    pub fn rewind_keeping_terms(&mut self, checkpoint: Checkpoint<'r>) {
        self.go_back(checkpoint, true);
    }

    /// Takes the context back to a checkpoint: every term, metavariable,
    /// solution, level, equation, hole, cast, search, origin, global and type
    /// made or changed since is as it was there, and so are the locals. The
    /// terms made since stay when a value was kept past the rewind
    /// ([`Ctx::note_kept_terms`]).
    ///
    /// The names the run has made stay: a name is its text and nothing else,
    /// so making it again gives the same one. The count of local definitions
    /// stays too, because a cached value names a definition by it and a
    /// number handed out again could name another.
    ///
    /// # Cost
    ///
    /// One [`Ctx::go_back`]: it cuts every table back to its length and puts
    /// back the copies, rewinds the signature where it changed (the caches
    /// of the core are then emptied again), tells evaluation about every
    /// variable of the program (a square of their number), drops the key of
    /// each origin dropped, and, when terms were dropped, filters the table
    /// of binder types: linear in the whole table.
    ///
    /// # Called by
    ///
    /// [`Ctx::attempt`], [`Ctx::probe`], `crate::block::in_front`,
    /// `crate::block::match_walk`.
    pub fn rewind(&mut self, checkpoint: Checkpoint<'r>) {
        let keep_terms = self.kept_terms != checkpoint.kept_terms;
        self.go_back(checkpoint, keep_terms);
    }

    /// Runs `body` and keeps what it made when it gives `Ok`. What it made
    /// before an `Err` is undone, and the error is given back: one that
    /// stands on terms, such as a move, is not for this.
    ///
    /// # Cost
    ///
    /// One [`Ctx::checkpoint`], the body, and one [`Ctx::rewind`] when the body
    /// fails: see them. A body that succeeds costs the checkpoint alone.
    ///
    /// # Called by
    ///
    /// `crate::block::written_outside`, `crate::facts::stated_but`,
    /// `crate::facts::refuted_here`, `crate::meets::at_its_path`,
    /// `crate::tokens::settle`.
    pub fn attempt<T>(&mut self, body: impl FnOnce(&mut Self) -> Elab<'r, T>) -> Elab<'r, T> {
        let checkpoint = self.checkpoint();
        let made = body(self);
        if made.is_err() {
            self.rewind(checkpoint);
        }
        made
    }

    /// Runs `body` and undoes everything it made, keeping only what it gives
    /// back.
    ///
    /// # Cost
    ///
    /// One [`Ctx::checkpoint`], the body, and one [`Ctx::rewind`], always.
    ///
    /// # Called by
    ///
    /// `crate::cases::by_case`, `crate::function::elab_binder_naming`,
    /// `crate::moves::holds_every_piece`, `crate::tokens::proposition`.
    pub fn probe<T>(&mut self, body: impl FnOnce(&mut Self) -> T) -> T {
        let checkpoint = self.checkpoint();
        let found = body(self);
        self.rewind(checkpoint);
        found
    }

    fn go_back(&mut self, checkpoint: Checkpoint<'r>, keep_terms: bool) {
        self.moved_names.truncate(checkpoint.moved_names);
        let Checkpoint {
            moved_names: _,
            module,
            statement,
            store,
            signature,
            metas,
            levels,
            binder_types,
            unifier,
            scope,
            locals_log,
            rebinds,
            joins,
            stale,
            kept_terms: _,
            tries,
            origins,
            definitions,
            definition,
            current,
            meta_base,
            hole_sites,
            asked_in_place,
            first_hole_site,
            found_holes,
            holes_decided,
            asked_memo,
            casts,
            deferred,
            literals,
            spellings,
            defaults,
            instances,
            waiting,
            searches,
            class_checks,
            const_sites,
            key_sites,
            left_out,
            in_front,
            absent,
            replaced,
            requests,
            pending_full,
            pending_units,
            memory,
            stopped,
        } = checkpoint;
        if !stopped {
            self.stopped = None;
        }
        self.tries.go_back(tries);
        self.spellings = spellings;
        self.requests = requests;
        self.pending_full = pending_full;
        self.pending_units = pending_units;
        self.memory = memory;
        self.scope_read = None;
        self.holes_tried.clear();
        self.module = module;
        self.statement = statement;
        let terms_before = self.cx.store().term_count();
        match keep_terms {
            true => self.cx.store_mut().rewind_overwrites(store),
            false => self.cx.store_mut().rewind(store),
        }
        self.rebinds.truncate(rebinds);
        self.stale.truncate(stale);
        self.joins.truncate(joins);
        while self.asked_memo.len() > asked_memo {
            if let Some((key, _)) = self.asked_memo.pop() {
                self.asked_memo_index.remove(&key);
            }
        }
        // A type written since the checkpoint is gone with the store.
        let terms = self.cx.store().term_count();
        if terms < terms_before {
            self.binder_types.retain(|_, (_, ty, _)| ty.index() < terms);
        }
        let globals_before = self.cx.signature().global_count();
        let type_cons_before = self.cx.signature().type_con_count();
        self.cx.rewind_signature(signature);
        let declared = self.cx.signature().global_count() < globals_before
            || self.cx.signature().type_con_count() < type_cons_before;
        self.cx.metas_mut().rewind(metas);
        // A term kept past the rewind may name a level made since, as the
        // instance of a mention: the levels stay with the terms, and so do
        // their constraints, which only ever refuse more.
        if !keep_terms {
            self.levels.rewind(levels);
        }
        // A term or an unknown that what is kept names is handed out again,
        // but for what was read before the checkpoint.
        self.hole_reads.go_back(binder_types, terms);
        self.unifier = unifier;
        let Scope {
            locals: _,
            opened,
            env,
            depth,
            defs,
            position,
            erased_as,
            uses,
        } = scope;
        self.token_uses = uses;
        self.token_index.forget();
        self.erased_as = erased_as;
        self.undo_locals(locals_log);
        self.opened = opened;
        self.env = env;
        self.depth = depth;
        self.position = position;
        self.cx.swap_defs(defs);
        self.names = None;
        self.scope_types.replace(ScopeTypes::default());
        self.tell_program();
        // Origin `n` is the site at `n - 1`, so the ones kept are those up to
        // the number of sites there were. A node's origin is made once, with
        // its site, so the keys to drop are those of the sites dropped.
        for site in self.origins.drain(origins.min(self.origins.len())..) {
            if let Some(key) = site.key {
                self.origin_of.remove(key);
            }
        }
        self.definitions.truncate(definitions);
        self.definition = definition;
        if let Some(at) = definition
            && let Some(current) = current
            && let Some(slot) = self.definitions.get_mut(at as usize)
        {
            *slot = current;
        }
        self.meta_base = meta_base;
        // A checkpoint is taken in the region of its statement, so it never
        // reaches back past the sites of the statements before.
        debug_assert!(
            hole_sites >= self.sites_before,
            "a checkpoint reaches back past the sites of the statements before"
        );
        self.hole_sites.truncate(hole_sites - self.sites_before);
        self.asked_in_place.truncate(asked_in_place);
        self.first_hole_site = first_hole_site;
        self.found_holes.truncate(found_holes);
        self.holes_decided = holes_decided;
        self.casts.truncate(casts);
        self.deferred = deferred;
        self.literals.truncate(literals);
        self.defaults = defaults;
        self.instances = instances;
        self.waiting = waiting;
        self.searches = searches;
        self.class_checks.truncate(class_checks);
        self.const_sites.truncate(const_sites);
        self.key_sites.truncate(key_sites);
        drop(self.left_out.split_off(&MetaId::new(left_out)));
        self.in_front = in_front;
        self.absent = absent;
        self.forget_side_tables(replaced, declared);
    }

    /// Drops what the side tables say about a global or a type the signature
    /// no longer holds, which is one declared after the checkpoint a rewind
    /// went back to. The tables are walked only when one was declared since,
    /// which a rewind within a statement never sees.
    fn forget_side_tables(&mut self, replaced: usize, declared: bool) {
        if declared {
            let globals = self.cx.signature().global_count();
            let type_cons = self.cx.signature().type_con_count();
            self.globals.retain(|_, global| global.index() < globals);
            self.items.retain(|global, _| global.index() < globals);
            self.read_facts.retain(|global| global.index() < globals);
            self.types
                .retain(|type_con, _| type_con.index() < type_cons);
            self.type_items
                .retain(|_, type_con| type_con.index() < type_cons);
            for found in self.ctors_by_name.values_mut() {
                found.retain(|(type_con, _)| type_con.index() < type_cons);
            }
            self.ctors_by_name.retain(|_, found| !found.is_empty());
        }
        // What an older entry held comes back last, the newest change first,
        // over the new entry the retain above already dropped.
        while self.replaced.len() > replaced {
            match self.replaced.pop() {
                Some(Replaced::Global(item, global)) => {
                    self.globals.insert(item, global);
                }
                Some(Replaced::TypeItem(item, type_con)) => {
                    self.type_items.insert(item, type_con);
                }
                Some(Replaced::Type(type_con, info)) => {
                    self.types.insert(type_con, info);
                }
                None => break,
            }
        }
    }

    // ---- the top level -----------------------------------------------------

    /// The definition being elaborated.
    pub fn definition(&self) -> Option<&Definition> {
        let at = self.definition?;
        self.definitions.get(at as usize)
    }

    /// The first metavariable of the definition being elaborated, which is
    /// the one every unknown it shows is numbered from.
    pub fn meta_base(&self) -> u32 {
        self.meta_base
    }

    /// Counts what is evaluated from here against the work of one
    /// definition, so that a function that never ends without going deep is
    /// cut short as a deep one is (LUS9002).
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn limit_work(&self) {
        self.cx.set_work(WORK_OF_A_DEFINITION);
    }

    /// The most calls the checking of one definition applied, of the
    /// definitions checked so far. The count is the one LUS9002 limits, and
    /// one program gives one count.
    pub fn most_work(&self) -> u64 {
        self.most_work.get()
    }

    /// How much of each kind of work the run did so far.
    pub fn counts(&self) -> Counts {
        self.counts
    }

    /// The counts, to add to.
    pub(crate) fn counts_mut(&mut self) -> &mut Counts {
        &mut self.counts
    }

    /// Whether an error is built with all its message says.
    pub(crate) fn errors_in_full(&self) -> bool {
        self.errors_in_full
    }

    /// Sets whether errors are built in full, and gives what it was.
    pub(crate) fn set_errors_in_full(&mut self, full: bool) -> bool {
        std::mem::replace(&mut self.errors_in_full, full)
    }

    /// Whether the value at the end of a path is being made.
    pub(crate) fn stopping(&self) -> bool {
        self.stopping
    }

    /// Sets whether the value at the end of a path is being made, and gives
    /// what it was.
    pub(crate) fn set_stopping(&mut self, stopping: bool) -> bool {
        std::mem::replace(&mut self.stopping, stopping)
    }

    /// Notes a request of the end of a path answered by the `Exited` in
    /// scope, with the error it is where the end gives none.
    pub(crate) fn note_stopped(&mut self, error: ElabError<'r>) {
        self.stopped.get_or_insert(error);
    }

    /// Makes the value at the end of a path with `make`, whose requests an
    /// `Exited` in scope answers where no token does (`lang.md` 2.6). An
    /// end that gives no `Exited` and had one answered so is the error of
    /// that request.
    ///
    /// # Cost
    ///
    /// One call of `make`, whose cost is its own, and, when a request was
    /// answered by an `Exited`, one look at the term it made
    /// ([`crate::block::is_exited_end`]).
    pub(crate) fn make_end(
        &mut self,
        make: &mut dyn FnMut(&mut Ctx<'s, 'r>) -> Elab<'r, TermId>,
    ) -> Elab<'r, TermId> {
        let outer = self.stopped.take();
        let was = std::mem::replace(&mut self.stopping, true);
        let made = make(self);
        self.stopping = was;
        let stopped = std::mem::replace(&mut self.stopped, outer);
        match (made, stopped) {
            (Ok(term), Some(error)) if !crate::block::is_exited_end(self, term) => Err(error),
            (made, _) => made,
        }
    }

    /// Notes a second spelling of one meaning, a warning (`lang.md` 8). The
    /// definition is checked as it is written. A spelling with no edit that
    /// writes the first one is not reported.
    ///
    /// # Cost
    ///
    /// Constant: one push.
    pub(crate) fn spell(&mut self, diagnostic: lus_diag::diagnostic::Diagnostic) {
        if diagnostic.edits.is_empty() {
            return;
        }
        self.spellings.push(diagnostic.as_warning());
    }

    /// Whether a spelling was noted at this place, and drops it when `drop`
    /// is true: a claim written whole by name is one error, not one for each
    /// name inside it.
    ///
    /// # Cost
    ///
    /// A scan of the spellings noted, and with `drop` a second one.
    pub(crate) fn spelled_at(&mut self, at: lus_diag::span::Loc, drop: bool) -> bool {
        let found = self.spellings.iter().any(|diagnostic| diagnostic.loc == at);
        if drop {
            self.spellings.retain(|diagnostic| diagnostic.loc != at);
        }
        found
    }

    /// The spelling noted at this place, taken off the list: the whole of
    /// what it stands in is the error instead.
    ///
    /// # Cost
    ///
    /// Two scans of the spellings noted.
    pub(crate) fn take_spelling_at(
        &mut self,
        at: lus_diag::span::Loc,
    ) -> Option<lus_diag::diagnostic::Diagnostic> {
        let found = self
            .spellings
            .iter()
            .position(|diagnostic| diagnostic.loc == at)?;
        let taken = self.spellings.remove(found);
        self.spellings.retain(|diagnostic| diagnostic.loc != at);
        Some(taken)
    }

    /// The spellings noted since the last call, each once, in the order of
    /// the text. A definition elaborated twice notes them twice; two
    /// different errors at one place are two.
    ///
    /// # Cost
    ///
    /// A sort of the spellings noted, by place, code and message.
    pub(crate) fn take_spellings(&mut self) -> Vec<lus_diag::diagnostic::Diagnostic> {
        let mut taken = std::mem::take(&mut self.spellings);
        taken.sort_by(|one, other| {
            let key = |diagnostic: &lus_diag::diagnostic::Diagnostic| {
                (
                    diagnostic.loc.file,
                    diagnostic.loc.span.start,
                    diagnostic.loc.span.end,
                    diagnostic.code,
                )
            };
            key(one)
                .cmp(&key(other))
                .then_with(|| one.message.cmp(&other.message))
        });
        taken.dedup_by(|one, other| one.same_error(other));
        taken
    }

    /// The binders of the source by the place of their types.
    pub(crate) fn binder_sites(&self) -> &crate::edits::Sites {
        &self.sites
    }

    /// The same, to add to.
    pub(crate) fn binder_sites_mut(&mut self) -> &mut crate::edits::Sites {
        &mut self.sites
    }

    /// Forgets the calls of the definition that wrote an entry leaving out
    /// gives as well, where the definition ends.
    pub(crate) fn forget_claims(&mut self) {
        self.sites.claimed.clear();
    }

    /// Whether a call is elaborated again with an entry left out, and so
    /// asks nothing of the kind of its own.
    pub(crate) fn probing(&self) -> bool {
        self.probing
    }

    /// Says whether a call is elaborated again with an entry left out, and
    /// gives what it was.
    pub(crate) fn set_probing(&mut self, probing: bool) -> bool {
        std::mem::replace(&mut self.probing, probing)
    }

    /// Notes an error built short.
    pub(crate) fn built_short(&mut self) {
        self.errors_short = self.errors_short.saturating_add(1);
    }

    /// How many errors were built short so far.
    pub(crate) fn errors_short(&self) -> u64 {
        self.errors_short
    }

    /// Stops counting: what runs between two definitions is the compiler's
    /// own.
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn free_work(&self) {
        // What the definition that ends here took is kept: the most of the
        // run is what a reader of its cost asks for.
        let left = self.cx.work_left();
        if left <= WORK_OF_A_DEFINITION {
            let took = WORK_OF_A_DEFINITION.saturating_sub(left);
            self.most_work.set(self.most_work.get().max(took));
        }
        self.cx.set_work(u64::MAX);
    }

    /// Has every definition, once done, drop what it made that the
    /// signature does not reach ([`Ctx::compact_definition`]). A run whose
    /// reader reads only the signature and the store after it turns it on;
    /// one that reads the metas or the sites of holes after the run does
    /// not.
    ///
    /// # Cost
    ///
    /// Constant.
    ///
    /// # Called by
    ///
    /// `crate::top::elaborate_each`.
    pub fn compact_definitions(&mut self) {
        self.compacts = true;
    }

    /// Whether the definitions are compacted ([`Ctx::compact_definitions`]).
    pub fn compacts(&self) -> bool {
        self.compacts
    }

    /// Cuts the store back to `mark`, where a definition began, and writes
    /// again from there what the signature reaches of what the definition
    /// made: the rest, most of what a body makes, is read no more. The metas
    /// of the definition, from `first_meta` on, lose their solutions, which
    /// read terms that are gone.
    ///
    /// # Cost
    ///
    /// Linear in what the definition added to the store, plus one look at
    /// each global, type and constructor of the signature
    /// ([`lus_term::signature::Signature::relocate`]).
    ///
    /// # Called by
    ///
    /// `crate::top::item_statement`.
    pub fn compact_definition(
        &mut self,
        mark: lus_term::store::StoreMark,
        first_meta: u32,
    ) -> Elab<'r, ()> {
        let mut tail = self.cx.store_mut().cut_back(mark);
        let mut signature = std::mem::take(self.cx.signature_mut());
        let moved = signature.relocate(self.cx.store_mut(), &mut tail);
        *self.cx.signature_mut() = signature;
        moved?;
        // The copies of shared bodies are terms of the bodies just moved.
        for (_, joins) in &mut self.joins_of {
            for (copies, _) in joins.iter_mut() {
                for copy in copies.iter_mut() {
                    *copy = tail.term(self.cx.store_mut(), *copy)?;
                }
            }
        }
        self.cx.metas_mut().forget_solutions(first_meta);
        Ok(())
    }

    /// Starts a definition: it owns the metavariables and the origins from
    /// here on.
    ///
    /// # Cost
    ///
    /// Linear in what it clears: one [`Ctx::clear_locals`] and about thirty
    /// tables, and the start of the unifier
    /// ([`crate::unify::Unifier::begin_definition`]).
    ///
    /// # Called by
    ///
    /// `crate::top::item_statement`.
    pub fn begin_definition(&mut self, definition: Definition) {
        self.clear_locals();
        // A checkpoint is taken for one statement and never outlives it, so
        // nothing goes back past here: the log of the locals of the
        // definitions before, which holds every local they had, is dropped.
        self.locals_log.clear();
        // The sites of the holes of the definitions before were decided
        // with them: what each copied of its scope is read no more.
        for site in &mut self.hole_sites {
            site.forget_scope();
        }
        self.cx.metas_mut().release();
        self.asked_memo.clear();
        self.asked_memo_index.clear();
        self.limit_work();
        self.position = Position::Runtime;
        self.body_runs = true;
        self.in_body = false;
        self.checker_body = false;
        self.own_functions.clear();
        self.branches_on_input = 0;
        self.parameters = None;
        self.in_code.clear();
        self.bind_first.clear();
        self.left_operators.clear();
        self.left_errors.clear();
        self.bind_types.clear();
        self.pending_full.clear();
        self.pending_units = Rc::default();
        self.points.clear();
        self.point_roots.clear();
        self.memory = crate::memory::State::default();
        // The unknowns of a definition are one range of ids, and a reader
        // counts them from its first: an edit somewhere else in the run then
        // leaves the numbers this one shows where they were.
        self.meta_base = self.cx.metas().count();
        // A rule computes only in a definition declared after its lemma
        // (`lang.md` 1.5).
        self.cx.set_defining(definition.global);
        self.definitions.push(definition);
        // A cast that the definition before this one left waiting belongs to
        // that definition and is reported with it.
        self.deferred = Rc::default();
        self.literals.clear();
        self.defaults.clear();
        self.instances.clear();
        self.waiting.clear();
        // So is a search for a measure: it belongs to the definition that met
        // its loop.
        self.searches.clear();
        self.class_checks.clear();
        // So are its `constant`s and the arguments of its keys, which it runs
        // and checks at its end: one that failed before its end never did,
        // and they read terms of its own (`lang.md` 2.15, section 8).
        self.const_sites.clear();
        self.key_sites.clear();
        self.first_hole_site = self.sites().len();
        self.holes_decided = false;
        let at = u32::try_from(self.definitions.len().saturating_sub(1)).unwrap_or(u32::MAX);
        self.definition = Some(at);
        let Ctx { cx, unifier, .. } = self;
        unifier.begin_definition(cx);
    }

    /// Ends a definition, whether it passed or failed.
    ///
    /// # Cost
    ///
    /// One [`Ctx::clear_locals`] and constant work.
    ///
    /// # Called by
    ///
    /// `crate::top::item_statement`.
    pub fn end_definition(&mut self) {
        self.definition = None;
        self.cx.set_defining(None);
        self.free_work();
        // Outside a definition there is nothing to count from, so an unknown
        // is written with the number it really has.
        self.meta_base = 0;
        self.clear_locals();
        self.position = Position::Runtime;
    }

    /// Gives the definition being elaborated its global, which its self name
    /// stands for.
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn set_definition_global(&mut self, global: GlobalId) {
        if let Some(at) = self.definition
            && let Some(definition) = self.definitions.get_mut(at as usize)
        {
            definition.global = Some(global);
            self.cx.set_defining(Some(global));
        }
    }

    /// Declares a global and links it to the item that writes it. An error
    /// is one of the signature, which made the global and then does not
    /// know it.
    ///
    /// # Cost
    ///
    /// Takes the signature of the core mutably three times, each of which
    /// empties the shared values of globals, the table of quoted terms and the
    /// pairs found apart ([`lus_core::eval::Cx::signature_mut`]); one walk of
    /// the declared type for whether it is an action
    /// ([`lus_core::check::action::action_by_type`]); and two map inserts.
    ///
    /// # Called by
    ///
    /// [`Ctx::declare_item`], `crate::devices::declare`,
    /// `crate::function::self_global`, `crate::inductive::self_global`,
    /// `crate::statics::define`.
    pub fn declare_global(
        &mut self,
        item: Option<ItemRef>,
        decl: GlobalDecl,
    ) -> Result<GlobalId, CoreError> {
        self.declare_global_as(item, decl, None)
    }

    /// The same, for a global whose being an action is known already, as
    /// that of a statement made again from what an earlier run kept: the
    /// type is not walked for it.
    ///
    /// # Cost
    ///
    /// As [`Ctx::declare_global`], with no walk of the type when `action` is
    /// given.
    ///
    /// # Called by
    ///
    /// [`Ctx::declare_global`], `crate::cache::apply_whole`.
    pub(crate) fn declare_global_as(
        &mut self,
        item: Option<ItemRef>,
        decl: GlobalDecl,
        action: Option<bool>,
    ) -> Result<GlobalId, CoreError> {
        let global = self.cx.signature_mut().add_global(decl);
        // The constructors a definition sees are those of its module and the
        // ones exported (`lang.md` 2.9).
        self.cx
            .signature_mut()
            .set_module(global, self.module.index())?;
        // A function that takes or gives a token is an action by its type
        // alone (rule 6 of `lang.md` 1.3), and a call of it is no term from
        // here on: in its own body, and in whatever is elaborated after it.
        // A type that is not read yet says nothing; the definition is asked
        // again once it is whole.
        let action = action.unwrap_or_else(|| {
            lus_core::check::action::action_by_type(&self.cx, decl.ty).unwrap_or(false)
        });
        if action {
            self.cx.signature_mut().set_action(global)?;
        }
        // A function whose result is a claim never unfolds (`lang.md` 1.5).
        let lemma = lus_core::class::lemma_by_type(&self.cx, decl.ty).unwrap_or(false);
        let _ = self.cx.signature_mut().set_lemma(global, lemma);
        if let Some(item) = item {
            if let Some(was) = self.globals.insert(item, global) {
                self.replaced.push(Replaced::Global(item, was));
            }
            self.items.insert(global, item);
        }
        Ok(global)
    }

    /// A global with a type and no body: an `external`, an `axiom` or a forward
    /// declaration.
    ///
    /// # Cost
    ///
    /// One [`Ctx::declare_global`].
    pub fn declare_item(
        &mut self,
        item: ItemRef,
        name: Name,
        ty: TermId,
        kind: GlobalKind,
    ) -> Result<GlobalId, CoreError> {
        self.declare_global(
            Some(item),
            GlobalDecl::new(name, ty, None, Unfold::Transparent, kind),
        )
    }

    /// The global an item declares, when it has one.
    pub fn global_of_item(&self, item: ItemRef) -> Option<GlobalId> {
        self.globals.get(&item).copied()
    }

    /// The tables a message reads the module of a definition off
    /// (`lang.md` 2.9).
    pub fn module_tables(&self) -> (&BTreeMap<GlobalId, ItemRef>, &BTreeMap<TypeConId, TypeInfo>) {
        (&self.items, &self.types)
    }

    /// The item a global comes from.
    pub fn item_of_global(&self, global: GlobalId) -> Option<ItemRef> {
        self.items.get(&global).copied()
    }

    /// The type an item declares, when the item is a `type`.
    pub fn type_of_item(&self, item: ItemRef) -> Option<TypeConId> {
        self.type_items.get(&item).copied()
    }

    /// Says that an item has no type at all: its definition failed and it
    /// declared none, so every definition that mentions it is not checked
    /// (`lang.md` section 8).
    pub fn set_absent(&mut self, item: ItemRef) {
        self.absent.insert(item, ());
    }

    /// True when an item failed and left no type behind.
    pub fn is_absent(&self, item: ItemRef) -> bool {
        self.absent.contains_key(&item)
    }

    // ---- the side tables ---------------------------------------------------

    /// Declares what `lus_elab` knows about an inductive type.
    ///
    /// # Cost
    ///
    /// Linear in the constructors: one insert in the table by name for each.
    ///
    /// # Called by
    ///
    /// `crate::inductive::type_body`.
    pub fn declare_type(&mut self, type_con: TypeConId, item: Option<ItemRef>, info: TypeInfo) {
        for ctor in &info.ctors {
            self.ctors_by_name
                .entry(ctor.sym)
                .or_default()
                .push((type_con, ctor.ctor));
        }
        if let Some(item) = item
            && let Some(was) = self.type_items.insert(item, type_con)
        {
            self.replaced.push(Replaced::TypeItem(item, was));
        }
        if let Some(was) = self.types.insert(type_con, info) {
            self.replaced.push(Replaced::Type(type_con, was));
        }
    }

    /// What is known about an inductive type.
    pub fn type_info(&self, type_con: TypeConId) -> Option<&TypeInfo> {
        self.types.get(&type_con)
    }

    /// The constructor of that name of that type, when it has one.
    ///
    /// # Cost
    ///
    /// Linear in the constructors of the type: a scan by name.
    pub fn ctor_of(&self, type_con: TypeConId, sym: Symbol) -> Option<CtorId> {
        let info = self.types.get(&type_con)?;
        info.ctors
            .iter()
            .find(|ctor| ctor.sym == sym)
            .map(|ctor| ctor.ctor)
    }

    /// Every type in the run that has a constructor of that name, in the order
    /// the types were declared.
    pub fn types_with_ctor(&self, sym: Symbol) -> &[(TypeConId, CtorId)] {
        self.ctors_by_name.get(&sym).map_or(&[], Vec::as_slice)
    }

    /// Whether a constructor of that type is exported: the constructor and
    /// the item of the type are both `public` (`lang.md` 2.9).
    ///
    /// # Cost
    ///
    /// Linear in the constructors of the type: a scan.
    pub fn ctor_is_exported(&self, type_con: TypeConId, ctor: CtorId) -> bool {
        self.types.get(&type_con).is_some_and(|info| {
            info.is_pub
                && info
                    .ctors
                    .iter()
                    .any(|found| found.ctor == ctor && found.is_pub)
        })
    }

    /// Whether a constructor of that type is visible in the module being
    /// elaborated: in the module that defines the type always, and elsewhere
    /// when the constructor and the item of the type are both `public`
    /// (`lang.md` 2.9).
    ///
    /// # Cost
    ///
    /// Linear in the constructors of the type: a scan.
    pub fn ctor_is_visible(&self, type_con: TypeConId, ctor: CtorId) -> bool {
        let Some(info) = self.types.get(&type_con) else {
            return false;
        };
        if info.module == self.module {
            return true;
        }
        info.is_pub
            && info
                .ctors
                .iter()
                .any(|found| found.ctor == ctor && found.is_pub)
    }
}

/// The index of an origin in the table of sites. Zero is the checker, so the
/// first site is number one.
fn origin_index(origin: Origin) -> usize {
    (origin.0 as usize).saturating_sub(1)
}

/// The index of a node of the tree as a number, for the table of origins.
fn index_of(index: usize) -> u32 {
    u32::try_from(index).unwrap_or(u32::MAX)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_local_shares_the_data_of_a_loop() {
        // The data of the name of a loop is behind a count, so the kind of a
        // local is the value of a definition and its tag.
        assert_eq!((size_of::<Value>(), size_of::<LocalKind>()), (28, 32));
        assert_eq!(size_of::<Local>(), 224);
    }
}
