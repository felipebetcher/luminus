//! The printer. It writes a term in the surface syntax as far as
//! the term has one. This is the text that errors and snapshots show.
//!
//! Three things the core has and the surface has not are written the way this
//! module documents, and nowhere else. An opaque `Fix` prints with
//! `unbounded` after its result type. A `Fix` that a `loop` made prints the
//! word `loop` in place of `function`. The hypotheses of a branch of a
//! `match` print after its pattern as `with (h: T, ...)`.
//!
//! A binder prints as the source writes it: `name: ghost T`, `name: linear T`,
//! `name: constant T`, `name: T = default` (`lang.md` 1.2 and 2.3).
//!
//! A call writes what its source writes (`lang.md` 2.3): a named argument as
//! `name = e`, or `name` when it is the variable of that name; an implicit
//! argument left out; a defaulted one left out when it is the default, and
//! every later one written by name once one is left out. A definition of
//! another module is written behind its module, `array_list.ArrayList`, when the caller
//! hands over [`ModulePaths`] (`lang.md` 2.9).
//!
//! A fourth is written only when a caller hands over [`InferredMarks`]: the
//! marks a body carries no mark for, those of a binding and of the state of a
//! loop (`lang.md` 1.2). They are written where the source writes none, and
//! the erased one is written `ghost`, which the source never writes: a reader of
//! a dump wants to tell "inferred erased" from "nothing was inferred".

use std::fmt::Write as _;
use std::rc::Rc;

use crate::count;
use crate::error::MAX_DEPTH;
use crate::ids::{
    Class, CtorId, FixId, GlobalId, IdMap, IdSet, Ix, LetId, Mark, MatchId, MetaId, Name,
};
use crate::ids::{TelescopeId, TermId, TypeConId};
use crate::library::Known;
use crate::signature::Signature;
use crate::store::TermStore;
use crate::term::Unfold;
use crate::term::Written;
use crate::term::{
    Binder, BranchData, FixKind, Form, MatchData, PiClass, Range, Role, SOME_VALUE, Term,
};

/// What the printer shows beyond the plain surface form.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct PrintOptions {
    /// Show the arguments a caller leaves out: the implicit ones, and the
    /// parameters of a constructor's type. Off by default, as in the source.
    pub implicits: bool,
    /// Show the motive of a `match`, as `match e as x return T`. Off by
    /// default, because the surface only writes it when inference needs it.
    pub motives: bool,
    /// The metavariable that `?0` stands for: every other one is written with
    /// its number counted from this one. A definition counts its own
    /// unknowns from its first, so the number a reader sees does not move
    /// when something before it in the run changes. `None`, which is the
    /// default, writes the number the metavariable really has.
    pub meta_base: Option<u32>,
    /// Write what an error shows: a `match` in the grammar of `lang.md` 2.1,
    /// a branch as `.C(fields) { body }` with no hypothesis, and a call that
    /// would read as a call of no argument with the implicit arguments it
    /// leaves out written by name. Off by default, where a branch shows its
    /// hypotheses as `with (h: T, ...)`, which `lus dump core` wants.
    pub surface: bool,
    /// Write a call of a function or a claim that an operator stands for as
    /// that operator, `a + b`, `i < n`, `a == b`, as the program writes it
    /// (`lang.md` 2.12), and `natural(x)` as `x` where its place reads `x` so.
    /// Off by default, where a call is written by its name, as the core holds
    /// it, which `lus dump core` wants.
    pub operators: bool,
}

impl PrintOptions {
    /// Shows everything the term holds. This is what a `cannot infer` error
    /// wants and what the snapshot tests pin.
    ///
    /// # Cost
    ///
    /// Constant time: it builds a value of four fields.
    pub fn verbose() -> Self {
        PrintOptions {
            implicits: true,
            motives: true,
            ..PrintOptions::default()
        }
    }
}

/// What a pass inferred for the binders that carry no mark: the binding of a
/// `Let` and the state of a `loop` (`lang.md` 1.2). The printer asks for them
/// and holds no table of its own, because the core does not run the passes.
pub trait InferredMarks {
    /// The mark of a binding, or nothing when none was inferred.
    fn let_mark(&self, id: LetId) -> Option<Mark>;

    /// The marks of the state of a loop, or nothing when none were inferred.
    /// A local function has no state, so it has none.
    fn loop_marks(&self, id: FixId) -> Option<&[Mark]>;
}

/// What a caller that ran no pass knows: nothing.
struct NothingInferred;

/// The module a definition of another module is written behind (`lang.md`
/// 2.9). The core knows no module, so the caller says.
pub trait ModulePaths {
    /// The path written in front of a global of another module, `array_list` in
    /// `array_list.push`, given the name it is written with, or `None` for a global
    /// of this module or of one whose names are in scope everywhere. An empty
    /// path writes a global of another module bare.
    fn of_global(&self, id: GlobalId, name: &str) -> Option<String>;

    /// The same for a type former, `array_list` in `array_list.ArrayList`.
    fn of_type_con(&self, id: TypeConId, name: &str) -> Option<String>;
}

/// What a caller that knows no module says: every name is written bare.
struct NoModules;

impl ModulePaths for NoModules {
    fn of_global(&self, _id: GlobalId, _name: &str) -> Option<String> {
        None
    }

    fn of_type_con(&self, _id: TypeConId, _name: &str) -> Option<String> {
        None
    }
}

/// The innermost branch of a `match` a term stands in, by the `match` and
/// the place of the branch, or `None` outside every branch. One term of the
/// store may stand in several places, and a branch says what a variable is
/// there (`lang.md` 2.6).
pub type InBranch = Option<(MatchId, u32)>;

/// A term the printer writes in the place of another, as a caller that
/// computed what the term leaves waiting says: the number a call whose rule
/// waited gives (`crate::quote::printed_calls`).
pub trait WrittenAs {
    /// The term written in the place of `id` where it stands in `branch`, or
    /// `None` for `id` itself.
    fn written_as(&self, id: TermId, branch: InBranch) -> Option<TermId>;
}

/// What a caller that computed nothing says: each term is written as itself.
struct AsWritten;

impl WrittenAs for AsWritten {
    fn written_as(&self, _id: TermId, _branch: InBranch) -> Option<TermId> {
        None
    }
}

impl WrittenAs for crate::ids::IdMap<(InBranch, TermId), TermId> {
    fn written_as(&self, id: TermId, branch: InBranch) -> Option<TermId> {
        self.get(&(branch, id)).copied()
    }
}

/// What a caller hands the printer beyond the term: the marks a pass
/// inferred, the module each definition is written behind, and the terms
/// written in the place of others.
#[derive(Clone, Copy)]
pub struct Hooks<'a> {
    /// The marks of the binders the term carries no mark on.
    pub marks: &'a dyn InferredMarks,
    /// The module path of a definition of another module.
    pub modules: &'a dyn ModulePaths,
    /// The term written in the place of another.
    pub written_as: &'a dyn WrittenAs,
}

impl Hooks<'static> {
    /// No inferred mark, and every name bare.
    ///
    /// # Cost
    ///
    /// Constant time: it holds two references to tables with no entry.
    pub fn none() -> Self {
        Hooks {
            marks: &NothingInferred,
            modules: &NoModules,
            written_as: &AsWritten,
        }
    }
}

impl InferredMarks for NothingInferred {
    fn let_mark(&self, _id: LetId) -> Option<Mark> {
        None
    }

    fn loop_marks(&self, _id: FixId) -> Option<&[Mark]> {
        None
    }
}

/// How an inferred mark is written. The erased one is written `ghost` here and
/// nowhere else: on a binder of a signature it is written by leaving it out
/// (`lang.md` 1.1), but a reader of a dump has to tell it from a mark that no
/// pass inferred.
fn inferred_text(mark: Mark) -> &'static str {
    match mark {
        Mark::Erased => "ghost",
        Mark::One => "linear",
        Mark::Many => "free",
        Mark::Tracked => "tracked",
    }
}

/// How a written mark stands in front of a binder's type: `ghost T`, `linear T`,
/// `tracked T`, or nothing (`lang.md` 1.2).
fn written_text(written: Written) -> &'static str {
    match written {
        Written::None => "",
        Written::Ghost => "ghost ",
        Written::Once => "linear ",
        Written::Tracked => "tracked ",
    }
}

/// Writes `term` in the surface syntax. `names` gives the text of a `Name`:
/// the core never reads a name itself.
///
/// # Cost
///
/// One [`print_open_term`] with an empty scope: one walk that writes the whole
/// term as a tree. A part shared in the store is written once for each place it
/// stands, so the cost is the length of the text, which can be far more than the
/// number of nodes the store holds. A term nested past [`MAX_DEPTH`] ends in
/// `...`.
///
/// # Called by
///
/// The elaborator uses it to compare two terms by their text, once for each term
/// compared: `lus_elab::holes::same_value`, `lus_elab::holes::same_zonk`,
/// `lus_elab::holes::same_facts`, `lus_elab::hypotheses::same_terms`,
/// `lus_elab::ctx::Ctx::read_again_is`.
pub fn print_term(
    store: &TermStore,
    signature: &Signature,
    names: &dyn Fn(Name) -> String,
    term: TermId,
) -> String {
    print_term_with(store, signature, names, term, PrintOptions::default())
}

/// Writes a closed `term`, showing as much of it as `options` asks for.
///
/// # Cost
///
/// The same as [`print_term`]: one walk that writes the whole term as a tree.
pub fn print_term_with(
    store: &TermStore,
    signature: &Signature,
    names: &dyn Fn(Name) -> String,
    term: TermId,
    options: PrintOptions,
) -> String {
    print_open_term(store, signature, names, &[], term, options)
}

/// Writes a term that stands under `scope`, the names of the variables of its
/// context, outermost first. This is what an error of the elaborator needs:
/// the type it shows is open, and its free variables are the locals of the
/// place it was found.
///
/// A variable that points past `scope` is written `#i`, with the de Bruijn
/// index it carries. The core knows nothing else about it.
///
/// Among the entries of `scope` that share a name the innermost keeps the
/// plain name, and each outer one it hides takes `'1`, `'2`, counting
/// outward. The message is read next to the source, and at that place the
/// plain `world` means the innermost one, because a rebind hides the old:
/// `natural_sum(world'1, world)` is the old world and then the new one.
///
/// # Cost
///
/// One [`PrintScope::new`] over `scope`, then one walk that writes the whole term
/// as a tree, so linear in the length of `scope` and in the length of the text.
/// A term that is one variable reads only the entries inside its index.
pub fn print_open_term(
    store: &TermStore,
    signature: &Signature,
    names: &dyn Fn(Name) -> String,
    scope: &[Name],
    term: TermId,
    options: PrintOptions,
) -> String {
    print_open_term_with_marks(
        store,
        signature,
        names,
        scope,
        term,
        options,
        &NothingInferred,
    )
}

/// The same, showing what a pass inferred on the binders that carry no mark.
/// This is what `lus dump core` writes once the passes have run.
///
/// # Cost
///
/// The same as [`print_open_term`]: one [`PrintScope::new`] over `scope` and one
/// walk of the term.
pub fn print_open_term_with_marks(
    store: &TermStore,
    signature: &Signature,
    names: &dyn Fn(Name) -> String,
    scope: &[Name],
    term: TermId,
    options: PrintOptions,
    marks: &dyn InferredMarks,
) -> String {
    let hooks = Hooks {
        marks,
        modules: &NoModules,
        written_as: &AsWritten,
    };
    print_open_term_hooked(store, signature, names, scope, term, options, hooks)
}

/// The same, with everything the caller hands over in `hooks`.
///
/// # Cost
///
/// One [`PrintScope::new`] over `scope`, which is linear in its length, a clone
/// of its entries, and one walk that writes the whole term as a tree. A caller
/// that prints many terms in one context pays the scope again for each, and
/// should keep a [`PrintScope`] and call [`print_open_term_in`].
///
/// # Called by
///
/// `lus_elab::error::Ctx::print_hooked`.
pub fn print_open_term_hooked(
    store: &TermStore,
    signature: &Signature,
    names: &dyn Fn(Name) -> String,
    scope: &[Name],
    term: TermId,
    options: PrintOptions,
    hooks: Hooks<'_>,
) -> String {
    // A variable alone reads one entry of the context, and the text of an
    // entry is read off the entries inside it alone, so the ones outside
    // it are not written.
    let scope = match store.term(term) {
        Some(Term::Var(ix)) => (ix.0 as usize)
            .checked_add(1)
            .and_then(|reach| scope.len().checked_sub(reach))
            .and_then(|outside| scope.get(outside..))
            .unwrap_or(scope),
        _ => scope,
    };
    let mut printer = Printer::new(store, signature, names, options, hooks, scope);
    printer.term(term, Place::Top, 0);
    printer.out
}

/// The names of a context as a printer writes them. They are the same for
/// every term printed in that context, so a caller that prints many of
/// them works them out once.
///
/// # Invariants
///
/// `entries` has one entry for each name of the scope, outermost first, and the
/// text of each is the one the source would reach: among entries that share a
/// name the innermost keeps the plain one. It is read only, so one scope may
/// serve many terms.
///
/// # Called by
///
/// [`print_open_term_in`], `lus_elab::ctx::Ctx::print_scope`.
#[derive(Clone)]
pub struct PrintScope {
    entries: Vec<Entry>,
}

impl PrintScope {
    /// The context `scope`, outermost first, with each name written by
    /// `names`.
    ///
    /// # Cost
    ///
    /// Walks `scope` once from the inside out: one call of `names` and one insert in
    /// a hash set for each entry. A name that repeats takes the first free mark from a
    /// counter kept for that name, so a long scope of one name is still linear.
    pub fn new(names: &dyn Fn(Name) -> String, scope: &[Name]) -> PrintScope {
        // The whole scope is known before the walk, so it is read from the
        // inside out and the name goes to the entry that the source would
        // reach. Inside the term the printer cannot do this: it writes a
        // binder before it meets what hides it, so there the inner one takes
        // the mark.
        let mut entries: Vec<Entry> = Vec::with_capacity(scope.len());
        // The texts given so far, and for each name the first mark that may
        // still be free: the texts only grow, so a mark that was taken stays
        // taken, and a long scope of entries with one name is read once.
        // The set is only asked whether it holds a text, so a hash serves,
        // and it shares each text with its entry.
        let mut taken: IdSet<Rc<str>> = IdSet::default();
        let mut marks: IdMap<String, u32> = IdMap::default();
        for name in scope.iter().rev() {
            let base = names(*name);
            let text: Rc<str> = match taken.contains(base.as_str()) {
                false => Rc::from(base),
                true => Rc::from(marked(&base, &taken, &mut marks)),
            };
            taken.insert(Rc::clone(&text));
            // A context variable is not a binder of the term, so nothing is
            // known about its parameters: a call of it shows every argument.
            entries.push(Entry {
                text,
                telescope: None,
            });
        }
        entries.reverse();
        PrintScope { entries }
    }
}

/// [`print_open_term_hooked`] in a context whose names were written before.
/// `names` writes the names of the binders inside the term, and is the one
/// the scope was written with.
///
/// # Cost
///
/// A clone of the entries of `scope`, linear in its length, and one walk that
/// writes the whole term as a tree. It does not read the scope again, as
/// [`PrintScope::new`] does.
///
/// # Called by
///
/// `lus_elab::error::Ctx::print_hooked`, `lus_elab::holes::Decide::print`.
pub fn print_open_term_in(
    store: &TermStore,
    signature: &Signature,
    names: &dyn Fn(Name) -> String,
    scope: &PrintScope,
    term: TermId,
    options: PrintOptions,
    hooks: Hooks<'_>,
) -> String {
    let mut printer = Printer::within(store, signature, names, options, hooks, scope);
    printer.term(term, Place::Top, 0);
    printer.out
}

/// The two sides of a mismatch, `left` and `right`, as an error writes them
/// (`lang.md` 2.3). Each is written as the source writes it. When the two
/// would read the same, the first argument where they differ that a call
/// leaves out is written by name on both sides, and nothing else:
/// `ArrayList(items, T = u64)` and `ArrayList(items, T = Text)`. When there is no such
/// argument, both are written with everything the terms hold.
///
/// # Cost
///
/// Writes each side twice, each with its own [`PrintScope::new`]. When the two
/// texts read the same it then looks for the first hidden difference:
/// [`Printer::first_hidden_difference`] goes down the calls of the two terms
/// together and, at each call, writes the head and every argument of both sides
/// again, so a chain of nested calls writes its arguments once for each level
/// above them. It then writes both sides twice more with the one argument
/// revealed, and as a last resort twice more with everything shown. So it is a
/// few walks of the whole of each term, and quadratic in the nesting of calls at
/// worst.
///
/// # Called by
///
/// `lus_elab::error::Ctx::two_sides`.
pub fn print_open_pair(
    store: &TermStore,
    signature: &Signature,
    names: &dyn Fn(Name) -> String,
    scope: &[Name],
    (left, right): (TermId, TermId),
    options: PrintOptions,
    hooks: Hooks<'_>,
) -> (String, String) {
    let side = |term: TermId, reveal: Vec<(TermId, usize)>, options: PrintOptions| {
        let mut printer = Printer::new(store, signature, names, options, hooks, scope);
        printer.reveal = reveal;
        printer.term(term, Place::Top, 0);
        printer.out
    };
    let found = (
        side(left, Vec::new(), options),
        side(right, Vec::new(), options),
    );
    if found.0 != found.1 || options.implicits {
        return found;
    }
    let mut walker = Printer::new(store, signature, names, options, hooks, scope);
    if let Some((at_left, at_right, position)) = walker.first_hidden_difference(left, right, 0) {
        let revealed = (
            side(left, vec![(at_left, position)], options),
            side(right, vec![(at_right, position)], options),
        );
        if revealed.0 != revealed.1 {
            return revealed;
        }
    }
    let whole = PrintOptions {
        implicits: true,
        motives: true,
        ..options
    };
    (
        side(left, Vec::new(), whole),
        side(right, Vec::new(), whole),
    )
}

/// Where a term stands, which decides whether it needs parentheses.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Place {
    /// On its own, as an argument, or as a field: nothing needs parentheses.
    Top,
    /// In front of a call or of a `.field`, where a compound form would read
    /// as something else.
    Head,
    /// An operand of an operator, or an argument whose binder is of `Natural` or
    /// `Integer`, written so when the options ask for operators.
    Operand(Around),
}

/// How a term stands as an operand (`lang.md` 2.12).
#[derive(Clone, Copy, PartialEq, Eq)]
struct Around {
    /// The operator it is an operand of; none for an argument whose binder
    /// is of `Natural` or `Integer`.
    outer: Option<Operator>,
    /// Whether it stands on the right of that operator.
    right: bool,
    /// Whether a number is given to it from outside: an operator of
    /// arithmetic there is that number's.
    given: bool,
    /// Whether `natural(x)` or `integer(x)` there is written `x`, which its place
    /// reads by `natural` or `integer` anyway.
    bare: bool,
}

/// The place of an argument whose binder is of `Natural` or `Integer`.
const A_NUMBER: Around = Around {
    outer: None,
    right: false,
    given: true,
    bare: true,
};

/// An operator a call is written as (`lang.md` 2.12). `>` and `>=` are
/// `<` and `<=` with their operands swapped, and are written so.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Operator {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Less,
    AtMost,
    Equal,
    Unequal,
}

impl Operator {
    fn text(self) -> &'static str {
        match self {
            Operator::Add => "+",
            Operator::Sub => "-",
            Operator::Mul => "*",
            Operator::Div => "/",
            Operator::Rem => "%",
            Operator::Less => "<",
            Operator::AtMost => "<=",
            Operator::Equal => "==",
            Operator::Unequal => "!=",
        }
    }

    /// How tightly it binds, the levels of `lang.md` 2.1.
    fn level(self) -> u8 {
        match self {
            Operator::Mul | Operator::Div | Operator::Rem => 3,
            Operator::Add | Operator::Sub => 2,
            _ => 1,
        }
    }

    fn compares(self) -> bool {
        self.level() == 1
    }

    /// Whether an operator `self` written as an operand of `outer`, on its
    /// right or not, is grouped in `{ }`: it binds less tightly, or as
    /// tightly on the right, and comparisons do not chain.
    fn grouped_under(self, outer: Operator, right: bool) -> bool {
        let (inner, level) = (self.level(), outer.level());
        inner < level || (inner == level && (right || self.compares()))
    }
}

/// A call written as an operator: the operator, its two operands, and
/// whether it computes on `Natural` or `Integer`, where `natural(x)` and `integer(x)` may
/// be written `x`.
#[derive(Clone, Copy)]
struct OperatorCall {
    op: Operator,
    operands: [TermId; 2],
    numbers: bool,
}

/// Where the two operands of a call an operator stands for are among its
/// arguments.
#[derive(Clone, Copy)]
enum Operands {
    /// After this many arguments, the keys of the number; a proof the
    /// operator owes follows them.
    At(usize),
    /// The last two, after the type or the keys.
    Last,
}

/// The functions and the claims an operator stands for: the operator,
/// whether they are of `Natural` or `Integer`, and where the operands are.
/// Each number's own definitions are named only so the checker finds them,
/// and a message writes the operator in their place (`lang.md` 2.12).
const OPERATORS: [(Known, Operator, bool, Operands); 23] = [
    (
        Known::PreludeNaturalSum,
        Operator::Add,
        true,
        Operands::At(0),
    ),
    (
        Known::PreludeIntegerSum,
        Operator::Add,
        true,
        Operands::At(0),
    ),
    (
        Known::PreludeNaturalDifference,
        Operator::Sub,
        true,
        Operands::At(0),
    ),
    (
        Known::PreludeIntegerDifference,
        Operator::Sub,
        true,
        Operands::At(0),
    ),
    (
        Known::PreludeNaturalProduct,
        Operator::Mul,
        true,
        Operands::At(0),
    ),
    (
        Known::PreludeIntegerProduct,
        Operator::Mul,
        true,
        Operands::At(0),
    ),
    (
        Known::PreludeNaturalQuotient,
        Operator::Div,
        true,
        Operands::At(0),
    ),
    (
        Known::PreludeIntegerQuotient,
        Operator::Div,
        true,
        Operands::At(0),
    ),
    (
        Known::PreludeNaturalRemainder,
        Operator::Rem,
        true,
        Operands::At(0),
    ),
    (
        Known::PreludeIntegerRemainder,
        Operator::Rem,
        true,
        Operands::At(0),
    ),
    (
        Known::PreludeNaturalLess,
        Operator::Less,
        true,
        Operands::At(0),
    ),
    (
        Known::PreludeIntegerLess,
        Operator::Less,
        true,
        Operands::At(0),
    ),
    (
        Known::PreludeNaturalLessOrEqual,
        Operator::AtMost,
        true,
        Operands::At(0),
    ),
    (
        Known::PreludeIntegerLessOrEqual,
        Operator::AtMost,
        true,
        Operands::At(0),
    ),
    (
        Known::FixedIntegersFixedIntegerLess,
        Operator::Less,
        false,
        Operands::Last,
    ),
    (
        Known::FixedIntegersFixedIntegerLessOrEqual,
        Operator::AtMost,
        false,
        Operands::Last,
    ),
    (Known::FloatsBefore, Operator::Less, false, Operands::Last),
    (
        Known::FloatsBeforeOrSame,
        Operator::AtMost,
        false,
        Operands::Last,
    ),
    (Known::MemoryPartLess, Operator::Less, false, Operands::Last),
    (
        Known::MemoryPartLessOrEqual,
        Operator::AtMost,
        false,
        Operands::Last,
    ),
    (Known::FloatsSame, Operator::Equal, false, Operands::Last),
    (Known::MemoryPartSum, Operator::Add, false, Operands::At(0)),
    (
        Known::MemoryPartProduct,
        Operator::Mul,
        false,
        Operands::At(0),
    ),
];

/// The externs of an operator whose call gives the value and its equation,
/// `(sum, same)`: the operator stands for the first field of the call, and
/// the operands follow the keys (`lang.md` 2.12).
const FIELD_OPERATORS: [(Known, Operator, usize); 9] = [
    (Known::FixedIntegersFixedIntegerSum, Operator::Add, 2),
    (Known::FixedIntegersFixedIntegerDifference, Operator::Sub, 2),
    (Known::FixedIntegersFixedIntegerProduct, Operator::Mul, 2),
    (Known::FixedIntegersFixedIntegerQuotient, Operator::Div, 2),
    (Known::FixedIntegersFixedIntegerRemainder, Operator::Rem, 2),
    (Known::FloatsFloatSum, Operator::Add, 1),
    (Known::FloatsFloatDifference, Operator::Sub, 1),
    (Known::FloatsFloatProduct, Operator::Mul, 1),
    (Known::FloatsFloatQuotient, Operator::Div, 1),
];

/// The functions of the prelude that read an instance of the trait of their
/// operation, `Less(T, order, a, b)` and `sum(T, addition, a, b, owes)`. At
/// an instance the table gives each is the operator itself (`lang.md` 2.12,
/// 4.7).
const TRAIT_OPERATORS: [(Known, Operator); 7] = [
    (Known::PreludeLess, Operator::Less),
    (Known::PreludeLessOrEqual, Operator::AtMost),
    (Known::PreludeSum, Operator::Add),
    (Known::PreludeDifference, Operator::Sub),
    (Known::PreludeProduct, Operator::Mul),
    (Known::PreludeQuotientOf, Operator::Div),
    (Known::PreludeRemainderOf, Operator::Rem),
];

/// The instances the table gives (`lang.md` 4.7): a global, or a function of
/// the keys of the number applied to them.
const TABLE_INSTANCES: [Known; 27] = [
    Known::PreludeOrderOfNatural,
    Known::PreludeAdditionOfNatural,
    Known::PreludeSubtractionOfNatural,
    Known::PreludeMultiplicationOfNatural,
    Known::PreludeDivisionOfNatural,
    Known::PreludeRemainderOfNatural,
    Known::PreludeOrderOfInteger,
    Known::PreludeAdditionOfInteger,
    Known::PreludeSubtractionOfInteger,
    Known::PreludeMultiplicationOfInteger,
    Known::PreludeDivisionOfInteger,
    Known::PreludeRemainderOfInteger,
    Known::MemoryOrderOfPart,
    Known::MemoryAdditionOfPart,
    Known::MemoryMultiplicationOfPart,
    Known::FixedIntegersOrderOfFixedInteger,
    Known::FixedIntegersDecidableOrderOfFixedInteger,
    Known::FixedIntegersDecidableEqualityOfFixedInteger,
    Known::FixedIntegersAdditionOfFixedInteger,
    Known::FixedIntegersSubtractionOfFixedInteger,
    Known::FixedIntegersMultiplicationOfFixedInteger,
    Known::FixedIntegersDivisionOfFixedInteger,
    Known::FixedIntegersRemainderOfFixedInteger,
    Known::FloatsAdditionOfFloat,
    Known::FloatsSubtractionOfFloat,
    Known::FloatsMultiplicationOfFloat,
    Known::FloatsDivisionOfFloat,
];

/// How many renamings the printer follows from one name to what it renames.
const MAX_RENAMINGS: u32 = 64;

/// What a term that is nested past `MAX_DEPTH` prints as.
const TOO_DEEP: &str = "...";

/// One binder in scope.
#[derive(Clone)]
struct Entry {
    /// What it is written as, once the shadowing rule has had its say.
    text: Rc<str>,
    /// Its parameters, when it is known to be a function: a `Fix` calling
    /// itself, or a binder whose type is a function type. A call of it can
    /// then leave its implicit arguments out, as a call of a global does.
    telescope: Option<TelescopeId>,
}

impl Entry {
    /// A binder, with its parameters when it is known to be a function.
    fn plain(text: String, telescope: Option<TelescopeId>) -> Self {
        Entry {
            text: Rc::from(text),
            telescope,
        }
    }
}

/// How a call writes one parameter (`lang.md` 2.3): its role, its name, and
/// its default when it has one.
#[derive(Clone, Copy)]
struct Slot {
    role: Role,
    name: Name,
    default: Option<TermId>,
    /// True for a parameter that is a type: a some-type writes it, where it
    /// leaves any other implicit one to be found (`lang.md` 2.3).
    is_type: bool,
    /// True for a parameter of `Natural` or `Integer`, which reads a value of an
    /// integer type by `natural` or `integer` (`lang.md` 2.12).
    number: bool,
}

impl Slot {
    fn of(binder: &Binder) -> Slot {
        // A binder made with `Binder::new` takes its role from `implicit`,
        // so the two agree; the flag is read too so that an implicit binder
        // is left out whatever made it.
        let role = if binder.implicit && binder.role == Role::Positional {
            Role::Implicit
        } else {
            binder.role
        };
        Slot {
            role,
            name: binder.name,
            default: binder.default,
            is_type: false,
            number: false,
        }
    }

    /// A parameter of a constructor's own type, which a call never writes.
    fn hidden(binder: &Binder) -> Slot {
        Slot {
            role: Role::Implicit,
            name: binder.name,
            default: None,
            is_type: false,
            number: false,
        }
    }
}

/// How one argument of a call is written.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Shown {
    /// Left out.
    Hidden,
    /// Written by its value, in its place.
    ByValue,
    /// Written `name = e`, or `name` when the value is the variable of that
    /// name, in its place: a named binder of a runtime callee.
    ByName(Name),
    /// Written `name = e` after the entries written in their place: an
    /// implicit or defaulted binder that is written, or one after a default
    /// left out (`lang.md` 2.3).
    After(Name),
}

struct Printer<'a> {
    store: &'a TermStore,
    signature: &'a Signature,
    names: &'a dyn Fn(Name) -> String,
    options: PrintOptions,
    /// What a pass inferred for the binders the term carries no mark on.
    marks: &'a dyn InferredMarks,
    /// The module path a definition of another module is written behind.
    modules: &'a dyn ModulePaths,
    /// The term written in the place of another.
    written_as: &'a dyn WrittenAs,
    /// The innermost branch of a `match` being written.
    branch: InBranch,
    /// The arguments to write by name although a call leaves them out: the
    /// call, and the place of the argument in it. A mismatch whose two sides
    /// would read the same shows the first one that differs.
    reveal: Vec<(TermId, usize)>,
    /// Each binder in scope, the outermost first. A de Bruijn index counts
    /// back from the end.
    scope: Vec<Entry>,
    out: String,
}

impl<'a> Printer<'a> {
    /// A printer whose scope is the context `scope`, outermost first.
    fn new(
        store: &'a TermStore,
        signature: &'a Signature,
        names: &'a dyn Fn(Name) -> String,
        options: PrintOptions,
        hooks: Hooks<'a>,
        scope: &[Name],
    ) -> Self {
        let scope = PrintScope::new(names, scope);
        Printer::within(store, signature, names, options, hooks, &scope)
    }

    /// A printer whose scope is a context whose names were written before.
    fn within(
        store: &'a TermStore,
        signature: &'a Signature,
        names: &'a dyn Fn(Name) -> String,
        options: PrintOptions,
        hooks: Hooks<'a>,
        scope: &PrintScope,
    ) -> Self {
        Printer {
            store,
            signature,
            names,
            options,
            marks: hooks.marks,
            modules: hooks.modules,
            written_as: hooks.written_as,
            branch: None,
            reveal: Vec::new(),
            scope: scope.entries.clone(),
            out: String::new(),
        }
    }

    /// A printer with other options, another scope and nothing to reveal,
    /// for a text that is compared and never written.
    fn aside(&self, options: PrintOptions, scope: Vec<Entry>) -> Printer<'a> {
        Printer {
            store: self.store,
            signature: self.signature,
            names: self.names,
            options,
            marks: self.marks,
            modules: self.modules,
            written_as: self.written_as,
            branch: self.branch,
            reveal: Vec::new(),
            scope,
            out: String::new(),
        }
    }

    /// `id` written on its own under the current scope, without touching
    /// what is written so far.
    fn text_of(&mut self, id: TermId, depth: u32) -> String {
        self.text_at(id, Place::Top, depth)
    }

    /// The same, standing at `place`.
    fn text_at(&mut self, id: TermId, place: Place, depth: u32) -> String {
        let around = std::mem::take(&mut self.out);
        self.term(id, place, depth);
        std::mem::replace(&mut self.out, around)
    }

    // ---- terms -------------------------------------------------------------

    fn term(&mut self, id: TermId, place: Place, depth: u32) {
        if depth >= MAX_DEPTH {
            self.out.push_str(TOO_DEEP);
            return;
        }
        if let Some(other) = self.written_as.written_as(id, self.branch)
            && other != id
        {
            return self.term(other, place, depth.saturating_add(1));
        }
        let Some(term) = self.store.term(id) else {
            let _ = write!(self.out, "<term #{}>", id.index());
            return;
        };
        let compound = matches!(
            term,
            Term::Pi(..)
                | Term::Lam(..)
                | Term::Let(..)
                | Term::TupleTy(..)
                | Term::Match(..)
                | Term::Fix(..)
        );
        // In front of a call a compound form is written in parentheses; as an
        // operand, in the `{ }` a program groups with (`lang.md` 2.1).
        let (open, close) = match place {
            Place::Operand(_) => ("{ ", " }"),
            _ => ("(", ")"),
        };
        let wrap = compound && place != Place::Top;
        if wrap {
            self.out.push_str(open);
        }
        self.node(id, term, place, depth);
        if wrap {
            self.out.push_str(close);
        }
    }

    fn node(&mut self, id: TermId, term: Term, place: Place, depth: u32) {
        let next = depth.saturating_add(1);
        match term {
            Term::Var(ix) => self.variable(ix),
            Term::Global(id, ..) => self.global_name(id),
            Term::TypeCon(id) => self.type_con_name(id),
            Term::Ctor(id) => self.ctor_name(id),
            // The scope a meta reads is part of the meta, and is not shown.
            Term::Meta(id) | Term::MetaIn(id, _) => {
                let _ = write!(self.out, "?{}", self.meta_number(id));
            }
            // Levels are inferred and never written in the source, so the
            // level itself is not shown.
            Term::Sort(_, class) => {
                let class = class.as_str();
                if !class.is_empty() {
                    let _ = write!(self.out, "{class} ");
                }
                self.out.push_str("Type");
            }
            Term::Pi(telescope, result, class) => {
                let prefix = match class {
                    PiClass::Zero => "ghost function ",
                    PiClass::Tracked => "tracked function ",
                    PiClass::Computed => "function ",
                };
                let bound = self.telescope(telescope, prefix, next);
                self.out.push_str(" -> ");
                self.term(result, Place::Top, next);
                self.unbind(bound);
            }
            Term::Lam(telescope, body) => {
                let bound = self.telescope(telescope, "function ", next);
                self.out.push_str(" { ");
                self.term(body, Place::Top, next);
                self.out.push_str("; }");
                self.unbind(bound);
            }
            Term::App(fun, args) => self.call(id, fun, args, place, next),
            Term::Let(id) => self.binding(id, next),
            Term::TupleTy(telescope, class) => self.tuple_ty(telescope, class, next),
            Term::Tuple(ty, fields) => self.tuple(ty, fields, next),
            // A path goes through the value of a some-type without a step
            // (`lang.md` 2.3).
            Term::Proj(base, _, name)
                if !self.options.implicits && (self.names)(name) == SOME_VALUE =>
            {
                self.term(base, Place::Head, next);
            }
            Term::Proj(base, field, name) => {
                // The first field of the call of an operator's extern is
                // the operator (`lang.md` 2.12).
                if field == 0 && self.field_operator(base, place, next) {
                    return;
                }
                self.term(base, Place::Head, next);
                let field = (self.names)(name);
                let _ = write!(self.out, ".{field}");
            }
            Term::Match(id) => self.match_term(id, next),
            Term::Fix(id) => self.fix(id, next),
            Term::Nat(id) => match self.store.nat(id) {
                Some(value) => {
                    let _ = write!(self.out, "{value}");
                }
                None => {
                    let _ = write!(self.out, "<nat #{}>", id.index());
                }
            },
            // A literal of an integer type is written as the source writes
            // it: the number, which its place gives the type of.
            Term::Integer(ty, bits) => {
                let _ = write!(self.out, "{}", ty.number_text(bits));
            }
            Term::Str(id) => match self.store.str_bytes(id) {
                Some(bytes) => self.out.push_str(&quoted(bytes)),
                None => {
                    let _ = write!(self.out, "<string #{}>", id.index());
                }
            },
            // A decided hole prints as the `_` the source wrote.
            Term::Decided(_) => self.out.push('_'),
            Term::Array(elem, len) => {
                self.out.push_str("Array(");
                self.term(elem, Place::Top, next);
                self.out.push_str(", ");
                let place = match self.options.operators {
                    true => Place::Operand(A_NUMBER),
                    false => Place::Top,
                };
                self.term(len, place, next);
                self.out.push(')');
            }
            Term::List(_, items) => {
                self.out.push('[');
                for (at, item) in self.store.terms(items).to_vec().into_iter().enumerate() {
                    if at > 0 {
                        self.out.push_str(", ");
                    }
                    self.term(item, Place::Top, next);
                }
                self.out.push(']');
            }
            Term::Repeat(_, item, count) => {
                self.out.push('[');
                self.term(item, Place::Top, next);
                self.out.push_str("; ");
                self.term(count, Place::Top, next);
                self.out.push(']');
            }
            // The primitive of `lang.md` 1.5, with its four parts.
            Term::Cast(parts) | Term::Ap(parts) => {
                self.out.push_str(match term {
                    Term::Ap(_) => "ap(",
                    _ => "cast(",
                });
                for (at, part) in self.store.terms(parts).to_vec().into_iter().enumerate() {
                    if at > 0 {
                        self.out.push_str(", ");
                    }
                    self.term(part, Place::Top, next);
                }
                self.out.push(')');
            }
            // What the source wrote, and not the value it computed.
            Term::Const(written, _) => {
                self.out.push_str("constant ");
                self.term(written, Place::Head, next);
            }
            Term::Form(id) => match self.store.form(id) {
                Some(form) => self.form(form, next),
                None => {
                    let _ = write!(self.out, "<form #{}>", id.index());
                }
            },
        }
    }

    /// A built-in form of memory. A part, the address of a field and the
    /// bytes of a string are written as the source writes them. The others
    /// have no word in the source, since the checker writes them, and are
    /// shown as calls.
    fn form(&mut self, form: Form, depth: u32) {
        match form {
            Form::Field(at, _, name) => {
                self.term(at, Place::Head, depth);
                let field = (self.names)(name);
                let _ = write!(self.out, ".{field}.pointer");
            }
            // The field of a constructor is written by its name, as the
            // program writes it in the branch that holds that constructor.
            Form::Arm(at, ctor, field) => {
                self.term(at, Place::Head, depth);
                let name = self
                    .signature
                    .ctor(ctor)
                    .and_then(|decl| self.store.telescope(decl.fields))
                    .and_then(|fields| fields.get(field as usize))
                    .map(|binder| binder.name);
                let field = match name {
                    Some(name) => (self.names)(name),
                    None => field.to_string(),
                };
                let _ = write!(self.out, ".{field}.pointer");
            }
            Form::Bytes(id) => match self.store.str_bytes(id) {
                Some(bytes) => self.out.push_str(&quoted(bytes)),
                None => {
                    let _ = write!(self.out, "<string #{}>", id.index());
                }
            },
            Form::Frozen(id) => {
                let text = self.store.str_bytes(id).map(quoted).unwrap_or_default();
                let _ = write!(self.out, "Frozen({text})");
            }
            Form::ConstantRef(id) => {
                self.global_name(id);
                self.out.push_str(".pointer");
            }
            Form::ConstantFrozen(id) => {
                self.out.push_str("Frozen(");
                self.global_name(id);
                self.out.push_str(".pointer)");
            }
            // The type rides along for the checkers, and the source wrote
            // the value alone.
            Form::ValueRef(_, value) => {
                self.term(value, Place::Head, depth);
                self.out.push_str(".pointer");
            }
            Form::ValueFrozen(_, value) => {
                self.out.push_str("Frozen(");
                self.term(value, Place::Head, depth);
                self.out.push_str(".pointer)");
            }
            // The proof of the length is erased, and the list is what the
            // source wrote.
            Form::Sized(list, _) => self.term(list, Place::Head, depth),
            // A view is the address it views; the access is erased.
            Form::View(at, _) => self.term(at, Place::Head, depth),
            Form::Cell(part) => self.form_call("cell", &[part], depth),
            Form::Frame(part) => self.form_call("Frame", &[part], depth),
            Form::End(frame, access) => self.form_call("end", &[frame, access], depth),
            Form::Cut(part) => self.form_call("cut", &[part], depth),
            Form::Mend(content, parts) => {
                let mut all = vec![content];
                all.extend_from_slice(self.store.terms(parts));
                self.form_call("mend", &all, depth);
            }
            Form::Empty(access, parts) => {
                let mut all = vec![access];
                all.extend_from_slice(self.store.terms(parts));
                self.form_call("empty", &all, depth);
            }
        }
    }

    /// A form shown as a call of that word.
    fn form_call(&mut self, word: &str, parts: &[TermId], depth: u32) {
        self.out.push_str(word);
        self.out.push('(');
        for (at, part) in parts.iter().enumerate() {
            if at > 0 {
                self.out.push_str(", ");
            }
            self.term(*part, Place::Top, depth);
        }
        self.out.push(')');
    }

    /// What a coercion the checker inserted stands for: `v` for `.Initialized(v)` and
    /// `items` for `contents(items)`, which the source writes bare (`lang.md`
    /// 2.10). `None` for any other call, and when the options ask for every
    /// implicit argument: then the call is written whole.
    fn coerced(&self, fun: TermId, args: Range<TermId>) -> Option<TermId> {
        if self.options.implicits {
            return None;
        }
        let builtins = self.signature.builtins();
        let head = self.store.term(fun)?;
        let is_coercion = match head {
            Term::Ctor(id) => {
                builtins.ctor(Known::PreludeContentInitialized) == Some(id)
                    && builtins.type_con(Known::PreludeContent).is_some()
                    && self.signature.ctor(id).map(|decl| decl.type_con)
                        == builtins.type_con(Known::PreludeContent)
            }
            Term::Global(id, ..) => builtins.global(Known::PreludeContents) == Some(id),
            _ => false,
        };
        if !is_coercion {
            return None;
        }
        // Both take the parameter of `Content` or `List` first, then the one
        // value they wrap.
        match self.store.terms(args) {
            [_, inside] => Some(*inside),
            _ => None,
        }
    }

    /// A call, written as its source writes it (`lang.md` 2.3), or with every
    /// argument in its place when the options ask for the implicit ones.
    fn call(&mut self, id: TermId, fun: TermId, args: Range<TermId>, place: Place, depth: u32) {
        if self.operator_form(id, fun, args, place, depth) {
            return;
        }
        self.call_leaving_out(id, fun, args, depth, 0);
    }

    // ---- operators -----------------------------------------------------------

    /// Whether the options write a call as the operator it stands for: an
    /// error does, and a call whose hidden argument is revealed does not.
    fn writes_operators(&self, id: TermId) -> bool {
        self.options.operators
            && !self.options.implicits
            && !self.reveal.iter().any(|(call, _)| *call == id)
    }

    /// Writes the call `id` as the program writes it where it is an
    /// operator: `x` for `natural(x)` where its place reads `x` so, and `a operation b`
    /// for a function or a claim an operator stands for, in `{ }` where what
    /// stands around it would bind otherwise (`lang.md` 2.12). False, and
    /// nothing written, for any other call.
    fn operator_form(
        &mut self,
        id: TermId,
        fun: TermId,
        args: Range<TermId>,
        place: Place,
        depth: u32,
    ) -> bool {
        if !self.writes_operators(id) {
            return false;
        }
        let args = self.store.terms(args).to_vec();
        // A literal of `Integer` is written as the number it is.
        if let Some(text) = self.int_literal(fun, &args) {
            self.out.push_str(&text);
            return true;
        }
        if let Place::Operand(around) = place
            && around.bare
            && let Some(read) = self.reading(fun, &args)
        {
            let inside = Around {
                given: false,
                bare: false,
                ..around
            };
            self.term(read, Place::Operand(inside), depth);
            return true;
        }
        let Some(call) = self.operator_call(fun, &args) else {
            return false;
        };
        self.write_operator(call, place, depth);
        true
    }

    /// Writes the first field of the call `base` as the operator its extern
    /// stands for, `a + b` for `fixed_integer_sum(a, b, ..).sum` (`lang.md`
    /// 2.12). False, and nothing written, for any other base.
    fn field_operator(&mut self, base: TermId, place: Place, depth: u32) -> bool {
        if !self.writes_operators(base) {
            return false;
        }
        let Some(Term::App(fun, args)) = self.store.term(base) else {
            return false;
        };
        let Some(Term::Global(id, ..)) = self.store.term(fun) else {
            return false;
        };
        let builtins = self.signature.builtins();
        let Some((_, op, at)) = FIELD_OPERATORS
            .into_iter()
            .find(|(known, ..)| builtins.global(*known) == Some(id))
        else {
            return false;
        };
        let args = self.store.terms(args);
        let rhs = at.checked_add(1).and_then(|next| args.get(next)).copied();
        let (Some(lhs), Some(rhs)) = (args.get(at).copied(), rhs) else {
            return false;
        };
        let call = OperatorCall {
            op,
            operands: [lhs, rhs],
            numbers: false,
        };
        self.write_operator(call, place, depth);
        true
    }

    /// Writes `call` as its operator, in `{ }` where what stands around it
    /// would bind otherwise (`lang.md` 2.12).
    fn write_operator(&mut self, call: OperatorCall, place: Place, depth: u32) {
        let grouped = match place {
            Place::Head => true,
            Place::Operand(Around {
                outer: Some(outer),
                right,
                ..
            }) => call.op.grouped_under(outer, right),
            _ => false,
        };
        let given = match place {
            Place::Operand(around) => around.given && !call.op.compares(),
            _ => false,
        };
        if grouped {
            self.out.push_str("{ ");
        }
        let [lhs, rhs] = call.operands;
        for (right, (operand, other)) in [(false, (lhs, rhs)), (true, (rhs, lhs))] {
            if right {
                let _ = write!(self.out, " {} ", call.op.text());
            }
            let around = match call.numbers {
                true => self.number_operand(call.op, given, right, other),
                false => Around {
                    outer: Some(call.op),
                    right,
                    given: false,
                    bare: false,
                },
            };
            self.term(operand, Place::Operand(around), depth);
        }
        if grouped {
            self.out.push_str(" }");
        }
    }

    /// How an operand of an operator on numbers stands, given the other
    /// operand, as the checker reads it (`lang.md` 2.12): `natural(x)` is
    /// written `x` where the number is given, or where the other operand is
    /// a number of itself, which an operator of arithmetic is in a claim; an
    /// operator of arithmetic is given its number where the operator's is
    /// given, where the other operand has a type, or on the right of another
    /// operator of arithmetic, which gives the number first.
    fn number_operand(&self, op: Operator, given: bool, right: bool, other: TermId) -> Around {
        let untyped = self.untyped(other);
        let read = match self.store.term(other) {
            Some(Term::App(fun, args)) => {
                let args = self.store.terms(args).to_vec();
                self.reading(fun, &args).is_some()
            }
            _ => false,
        };
        let arithmetic = self.arithmetic(other);
        Around {
            outer: Some(op),
            right,
            given: given || (!untyped && !arithmetic) || (arithmetic && right),
            bare: given || (!untyped && !read && (!arithmetic || op.compares())),
        }
    }

    /// What a call is as an operator, when it is one.
    fn operator_call(&self, fun: TermId, args: &[TermId]) -> Option<OperatorCall> {
        let builtins = self.signature.builtins();
        let (global, former) = match self.store.term(fun)? {
            Term::Global(id, ..) => (Some(id), self.former_of(id)),
            Term::TypeCon(id) => (None, Some(id)),
            _ => return None,
        };
        let is = |known: Known| match former {
            Some(id) => builtins.type_con(known) == Some(id),
            None => global.is_some() && builtins.global(known) == global,
        };
        // `Not(Equal(a, b))` is `a != b`.
        if is(Known::PreludeNot) {
            let [claim] = args else {
                return None;
            };
            let Some(Term::App(inner, inner_args)) = self.store.term(*claim) else {
                return None;
            };
            let inner_args = self.store.terms(inner_args).to_vec();
            let equal = self.operator_call(inner, &inner_args)?;
            return (equal.op == Operator::Equal).then_some(OperatorCall {
                op: Operator::Unequal,
                ..equal
            });
        }
        let two = |operands: Operands| -> Option<[TermId; 2]> {
            let at = match operands {
                Operands::At(at) => at,
                Operands::Last => args.len().checked_sub(2)?,
            };
            Some([*args.get(at)?, *args.get(at.checked_add(1)?)?])
        };
        // `Equal(T, a, b)` is of numbers where `T` is one; `==` of two
        // addresses is the equation of their numbers.
        if is(Known::PreludeEqual) {
            let operands = two(Operands::Last)?;
            let numbers = args.first().is_some_and(|ty| self.is_number_type(*ty));
            let addresses = operands.map(|operand| self.address_of(operand));
            let operands = match addresses {
                [Some(a), Some(b)] => [a, b],
                _ => operands,
            };
            return Some(OperatorCall {
                op: Operator::Equal,
                operands,
                numbers: numbers && addresses.iter().all(Option::is_none),
            });
        }
        // `Less(T, order, a, b)` and `sum(T, addition, a, b, owes)` at an
        // instance the table gives are the operator of `T`.
        if let Some((_, op)) = TRAIT_OPERATORS.into_iter().find(|(known, _)| is(*known)) {
            let [ty, instance, ..] = args else {
                return None;
            };
            if !self.table_instance(*instance) {
                return None;
            }
            return Some(OperatorCall {
                op,
                operands: two(Operands::At(2))?,
                numbers: self.is_number_type(*ty),
            });
        }
        let (_, op, numbers, operands) = OPERATORS.into_iter().find(|(known, ..)| is(*known))?;
        Some(OperatorCall {
            op,
            operands: two(operands)?,
            numbers,
        })
    }

    /// Whether a term is an instance the table gives: one of its globals,
    /// or one of them applied to the keys of the number (`lang.md` 4.7).
    fn table_instance(&self, term: TermId) -> bool {
        let head = match self.store.term(term) {
            Some(Term::App(fun, _)) => fun,
            _ => term,
        };
        let Some(Term::Global(id, ..)) = self.store.term(head) else {
            return false;
        };
        let builtins = self.signature.builtins();
        TABLE_INSTANCES
            .into_iter()
            .any(|known| builtins.global(known) == Some(id))
    }

    /// Whether a term is an operator of arithmetic on numbers.
    fn arithmetic(&self, term: TermId) -> bool {
        let Some(Term::App(fun, args)) = self.store.term(term) else {
            return false;
        };
        let args = self.store.terms(args).to_vec();
        self.operator_call(fun, &args)
            .is_some_and(|call| call.numbers && !call.op.compares())
    }

    /// The value `x` of a call `natural(x)` or `integer(x)`.
    fn reading(&self, fun: TermId, args: &[TermId]) -> Option<TermId> {
        let builtins = self.signature.builtins();
        let Some(Term::Global(id, ..)) = self.store.term(fun) else {
            return None;
        };
        let reads = builtins.global(Known::FixedIntegersNatural) == Some(id)
            || builtins.global(Known::FixedIntegersInteger) == Some(id);
        match reads {
            true => args.last().copied(),
            false => None,
        }
    }

    /// The text of `.NonNegative(n)` or `.Negative(n)` of a literal `n`, which the
    /// program writes `n` and `-(n + 1)` (`lang.md` 2.11).
    fn int_literal(&self, fun: TermId, args: &[TermId]) -> Option<String> {
        let builtins = self.signature.builtins();
        let Some(Term::Ctor(id)) = self.store.term(fun) else {
            return None;
        };
        let [value] = args else {
            return None;
        };
        let Some(Term::Nat(literal)) = self.store.term(*value) else {
            return None;
        };
        let value = self.store.nat(literal)?;
        if builtins.ctor(Known::PreludeIntegerNonNegative) == Some(id) {
            return Some(value.to_string());
        }
        if builtins.ctor(Known::PreludeIntegerNegative) == Some(id) {
            return Some(format!("-{}", value + 1u32));
        }
        None
    }

    /// The address `at` of a call `address(at)`.
    fn address_of(&self, term: TermId) -> Option<TermId> {
        let Some(Term::App(fun, args)) = self.store.term(term) else {
            return None;
        };
        let Some(Term::Global(id, ..)) = self.store.term(fun) else {
            return None;
        };
        if self.signature.builtins().global(Known::MemoryAddress) != Some(id) {
            return None;
        }
        self.store.terms(args).last().copied()
    }

    /// Whether a term takes its type from its place, as an operand does
    /// that has none of its own: a literal, a constructor, an unknown, or a
    /// decided hole.
    fn untyped(&self, term: TermId) -> bool {
        match self.store.term(term) {
            Some(
                Term::Nat(_)
                | Term::Integer(..)
                | Term::Ctor(_)
                | Term::Meta(_)
                | Term::MetaIn(..)
                | Term::Decided(_),
            ) => true,
            Some(Term::App(fun, _)) => matches!(
                self.store.term(fun),
                Some(Term::Ctor(_) | Term::Decided(_) | Term::Meta(_) | Term::MetaIn(..))
            ),
            _ => false,
        }
    }

    /// Whether a type is `Natural` or `Integer`, by its former.
    fn is_number_type(&self, ty: TermId) -> bool {
        let builtins = self.signature.builtins();
        let former = match self.store.term(ty) {
            Some(Term::TypeCon(id)) => Some(id),
            Some(Term::Global(id, ..)) => self.former_of(id),
            _ => None,
        };
        former.is_some()
            && (former == builtins.type_con(Known::PreludeNatural)
                || former == builtins.type_con(Known::PreludeInteger))
    }

    /// The former a global of a declared type stands for: its body is the
    /// former, applied to the parameters under a lambda where it has some.
    fn former_of(&self, id: GlobalId) -> Option<TypeConId> {
        let mut body = self.signature.global(id)?.body()?;
        if let Some(Term::Lam(_, inner)) = self.store.term(body) {
            body = inner;
        }
        if let Some(Term::App(head, _)) = self.store.term(body) {
            body = head;
        }
        match self.store.term(body) {
            Some(Term::TypeCon(former)) => Some(former),
            _ => None,
        }
    }

    /// A call whose arguments that are one of the `left` innermost variables
    /// are left out: the type of the value of a some-type, written as the
    /// source writes the some-type (`lang.md` 2.3). With `left` at zero it
    /// is any call.
    fn call_leaving_out(
        &mut self,
        id: TermId,
        fun: TermId,
        args: Range<TermId>,
        depth: u32,
        left: u32,
    ) {
        // A decided hole is applied to the context it stood in, which its
        // goal already holds, so it prints as the `_` the source wrote and
        // nothing else.
        if matches!(self.store.term(fun), Some(Term::Decided(_))) {
            self.out.push('_');
            return;
        }
        if let Some(inside) = self.coerced(fun, args) {
            self.term(inside, Place::Top, depth);
            return;
        }
        // A part written out is shown as its literal (`lang.md` 2.11).
        if let Some((top, bottom)) = crate::part::of_term(self.store, self.signature.builtins(), id)
        {
            match bottom == 1u32.into() {
                true => self.out.push_str(&top.to_string()),
                false => {
                    let _ = write!(self.out, "{top}/{bottom}");
                }
            }
            return;
        }
        self.term(fun, Place::Head, depth);
        let args = self.store.terms(args).to_vec();
        // An argument whose binder is of `Natural` or `Integer` is a number there.
        let numbers: Vec<bool> = match self.options.operators && !self.options.implicits {
            true => self.slots(fun).iter().map(|slot| slot.number).collect(),
            false => Vec::new(),
        };
        let texts: Vec<String> = args
            .iter()
            .enumerate()
            .map(|(at, arg)| match numbers.get(at) {
                Some(true) => self.text_at(*arg, Place::Operand(A_NUMBER), depth),
                _ => self.text_of(*arg, depth),
            })
            .collect();
        let mut shown = self.shown(id, fun, &texts);
        if left > 0 {
            self.leave_out(fun, &args, left, &mut shown);
        }
        // The entries written in their place come first, then the ones
        // written by name after them, each group in the order of the
        // declaration (`lang.md` 2.3).
        let in_place = |how: &Shown| matches!(how, Shown::ByValue | Shown::ByName(_));
        let after = |how: &Shown| matches!(how, Shown::After(_));
        let paired: Vec<(Shown, &String)> = shown.iter().copied().zip(&texts).collect();
        let written: Vec<(Shown, &String)> = paired
            .iter()
            .filter(|(how, _)| in_place(how))
            .chain(paired.iter().filter(|(how, _)| after(how)))
            .copied()
            .collect();
        // A constructor with nothing left to write is written bare, and so is
        // a type former with no parameters. A function with no explicit
        // parameters keeps its empty parentheses (`lang.md` 2.3).
        let bare = matches!(self.store.term(fun), Some(Term::Ctor(_) | Term::TypeCon(_)));
        if written.is_empty() && (bare || left > 0) {
            return;
        }
        self.out.push('(');
        for (position, (how, text)) in written.into_iter().enumerate() {
            if position > 0 {
                self.out.push_str(", ");
            }
            match how {
                Shown::ByName(name) => {
                    let name = (self.names)(name);
                    // The pun: a named argument that is the variable of its
                    // own name is written as that name alone.
                    if *text != name {
                        let _ = write!(self.out, "{name} = ");
                    }
                }
                // An implicit binder has no pun: `k = k` is how it takes the
                // variable of its own name.
                Shown::After(name) => {
                    let _ = write!(self.out, "{} = ", (self.names)(name));
                }
                Shown::ByValue | Shown::Hidden => {}
            }
            self.out.push_str(text);
        }
        self.out.push(')');
    }

    /// How a some-type writes the arguments of the type of its value: a
    /// parameter left out is not written, a parameter that is a type is
    /// written by name, and so is every one after a parameter left out.
    fn leave_out(&self, fun: TermId, args: &[TermId], left: u32, shown: &mut [Shown]) {
        let slots = self.slots(fun);
        let mut after = false;
        for (position, how) in shown.iter_mut().enumerate() {
            let Some(slot) = slots.get(position) else {
                continue;
            };
            let is_left = matches!(
                args.get(position).and_then(|arg| self.store.term(*arg)),
                Some(Term::Var(ix)) if ix.0 < left
            );
            let a_type = *how == Shown::Hidden && slot.is_type;
            let later = *how == Shown::ByValue && after;
            if is_left {
                *how = Shown::Hidden;
                after = true;
            } else if a_type || later {
                *how = Shown::After(slot.name);
            }
        }
    }

    /// How each argument of the call `id` of `fun` is written, given the text
    /// of each argument.
    fn shown(&self, id: TermId, fun: TermId, texts: &[String]) -> Vec<Shown> {
        let slots = self.slots(fun);
        if self.options.implicits {
            return vec![Shown::ByValue; texts.len()];
        }
        // A runtime callee names its runtime binders, and an entry written
        // after them is written by name too (`lang.md` 2.3).
        let runtime = slots
            .iter()
            .any(|slot| matches!(slot.role, Role::Named | Role::Written { .. }));
        // Once a defaulted binder is left out, every later one is written by
        // name.
        let mut left_out = false;
        let mut shown = Vec::with_capacity(texts.len());
        for (position, text) in texts.iter().enumerate() {
            let revealed = self.reveal.contains(&(id, position));
            let Some(slot) = slots.get(position) else {
                shown.push(Shown::ByValue);
                continue;
            };
            let how = match slot.role {
                Role::Named | Role::Written { .. } => Shown::ByName(slot.name),
                Role::Positional if left_out => Shown::After(slot.name),
                Role::Positional => Shown::ByValue,
                Role::Implicit if revealed => Shown::After(slot.name),
                Role::Implicit => Shown::Hidden,
                // A token is shown by its name: which one a call uses is
                // what a reader of the call looks for.
                Role::Found => Shown::After(slot.name),
                Role::Defaulted => {
                    let earlier = texts.get(..position).unwrap_or(&[]);
                    if !revealed && self.is_default(slot, earlier, text) {
                        left_out = true;
                        Shown::Hidden
                    } else if left_out || runtime || revealed {
                        Shown::After(slot.name)
                    } else {
                        Shown::ByValue
                    }
                }
            };
            shown.push(how);
        }
        if self.options.surface {
            self.write_left_out(fun, &slots, &mut shown);
        }
        shown
    }

    /// In an error, a call of a function whose every argument is an implicit
    /// one left out writes them by name: `decide_le(a = a, b = b)` and not
    /// `decide_le()`, which says nothing of what it was called on. A
    /// constructor or a type former written bare is left as it is.
    fn write_left_out(&self, fun: TermId, slots: &[Slot], shown: &mut [Shown]) {
        if matches!(self.store.term(fun), Some(Term::Ctor(_) | Term::TypeCon(_))) {
            return;
        }
        let implicit = |position: usize| {
            slots
                .get(position)
                .is_some_and(|slot| slot.role == Role::Implicit)
        };
        let all_left_out = !shown.is_empty()
            && shown
                .iter()
                .enumerate()
                .all(|(position, how)| *how == Shown::Hidden && implicit(position));
        if !all_left_out {
            return;
        }
        for (how, slot) in shown.iter_mut().zip(slots) {
            *how = Shown::After(slot.name);
        }
    }

    /// True when `text`, the argument of `slot`, is what its default gives
    /// under the arguments before it, whose texts are `earlier`. A default
    /// stands under the binders before its own and nothing else, so it is
    /// written with those names standing for the arguments given to them.
    fn is_default(&self, slot: &Slot, earlier: &[String], text: &str) -> bool {
        let Some(default) = slot.default else {
            return false;
        };
        let scope = earlier
            .iter()
            .map(|text| Entry::plain(text.clone(), None))
            .collect();
        let mut aside = self.aside(self.options, scope);
        aside.term(default, Place::Top, 0);
        aside.out == text
    }

    /// For each argument of a call of `fun`, how a call writes it. A callee
    /// the core cannot read has no slots, and every argument is written by
    /// value.
    fn slots(&self, fun: TermId) -> Vec<Slot> {
        let of_telescope = |telescope: TelescopeId| -> Vec<Slot> {
            self.store
                .telescope(telescope)
                .unwrap_or(&[])
                .iter()
                .map(|binder| Slot {
                    is_type: matches!(self.store.term(binder.ty), Some(Term::Sort(..))),
                    number: self.options.operators && self.is_number_type(binder.ty),
                    ..Slot::of(binder)
                })
                .collect()
        };
        match self.store.term(fun) {
            // A renaming takes the parameters of what it renames.
            Some(Term::Global(id, ..)) if self.alias_target(id).is_some() => self
                .alias_target(id)
                .map(|target| self.slots(target))
                .unwrap_or_default(),
            // A global's parameters are the binders of its type, when that
            // type is a function type.
            Some(Term::Global(id, ..)) => {
                let Some(decl) = self.signature.global(id) else {
                    return Vec::new();
                };
                match self.store.term(decl.ty) {
                    Some(Term::Pi(telescope, ..)) => of_telescope(telescope),
                    _ => Vec::new(),
                }
            }
            // A type former takes its parameters, then its indices, as an
            // erased callee (`lang.md` 2.3).
            Some(Term::TypeCon(id)) => {
                let Some(decl) = self.signature.type_con(id) else {
                    return Vec::new();
                };
                let mut slots = of_telescope(decl.params);
                slots.extend(of_telescope(decl.indices));
                slots
            }
            // A constructor takes the parameters of its type first, and those
            // are never written (`lang.md` 2.3), then its fields.
            Some(Term::Ctor(id)) => {
                let Some(decl) = self.signature.ctor(id) else {
                    return Vec::new();
                };
                let mut slots: Vec<Slot> = self
                    .signature
                    .type_con(decl.type_con)
                    .and_then(|owner| self.store.telescope(owner.params))
                    .unwrap_or(&[])
                    .iter()
                    .map(Slot::hidden)
                    .collect();
                slots.extend(of_telescope(decl.fields));
                slots
            }
            // A local function: a `Fix` calling itself, or a binder whose type
            // is a function type. The scope remembers its parameters.
            Some(Term::Var(ix)) => {
                let telescope = (ix.0 as usize)
                    .checked_add(1)
                    .and_then(|back| self.scope.len().checked_sub(back))
                    .and_then(|position| self.scope.get(position))
                    .and_then(|entry| entry.telescope);
                match telescope {
                    Some(telescope) => of_telescope(telescope),
                    None => Vec::new(),
                }
            }
            // Anything else has a type the core cannot read from here.
            _ => Vec::new(),
        }
    }

    /// The first argument, walking the two terms side by side, where they
    /// differ and that a call leaves out on either side: the call on the
    /// left, the call on the right, and the place of the argument. The walk
    /// goes through calls only, so both sides stand under the same scope.
    fn first_hidden_difference(
        &mut self,
        left: TermId,
        right: TermId,
        depth: u32,
    ) -> Option<(TermId, TermId, usize)> {
        if depth >= MAX_DEPTH {
            return None;
        }
        let (Some(Term::App(left_fun, left_args)), Some(Term::App(right_fun, right_args))) =
            (self.store.term(left), self.store.term(right))
        else {
            return None;
        };
        let whole = PrintOptions {
            implicits: true,
            motives: true,
            ..self.options
        };
        let mut aside = self.aside(whole, self.scope.clone());
        if aside.text_of(left_fun, depth) != aside.text_of(right_fun, depth) {
            return None;
        }
        let left_args = self.store.terms(left_args).to_vec();
        let right_args = self.store.terms(right_args).to_vec();
        if left_args.len() != right_args.len() {
            return None;
        }
        let left_texts: Vec<String> = left_args
            .iter()
            .map(|arg| self.text_of(*arg, depth))
            .collect();
        let right_texts: Vec<String> = right_args
            .iter()
            .map(|arg| self.text_of(*arg, depth))
            .collect();
        let left_shown = self.shown(left, left_fun, &left_texts);
        let right_shown = self.shown(right, right_fun, &right_texts);
        let next = depth.saturating_add(1);
        for (position, (left_arg, right_arg)) in left_args.iter().zip(&right_args).enumerate() {
            if aside.text_of(*left_arg, depth) == aside.text_of(*right_arg, depth) {
                continue;
            }
            let hidden = |shown: &[Shown]| shown.get(position) == Some(&Shown::Hidden);
            if hidden(&left_shown) || hidden(&right_shown) {
                return Some((left, right, position));
            }
            return self.first_hidden_difference(*left_arg, *right_arg, next);
        }
        None
    }

    /// The parameters of a binder whose type is a function type, so that a
    /// call of it can leave its implicit arguments out.
    fn parameters_of(&self, ty: TermId) -> Option<TelescopeId> {
        match self.store.term(ty) {
            Some(Term::Pi(telescope, ..)) => Some(telescope),
            _ => None,
        }
    }

    /// A tuple type, `(a: T, b: U)`, with `ghost` in front when that is its
    /// written class. A later field names an earlier one bare
    /// (`lang.md` 2.13).
    fn tuple_ty(&mut self, telescope: TelescopeId, class: Option<Class>, depth: u32) {
        if class.is_none() && !self.options.implicits && self.some_type(telescope, depth) {
            return;
        }
        if let Some(class) = class {
            let _ = write!(self.out, "{} ", class.as_str());
        }
        let bound = self.telescope(telescope, "", depth);
        self.unbind(bound);
    }

    /// The fields of a tuple type that is the type of some value of a type
    /// former (`lang.md` 2.3): every field is written `ghost` but the last,
    /// which is the value and whose type is a former applied.
    fn some_fields(&self, telescope: TelescopeId) -> Option<(usize, TermId)> {
        let binders = self.store.telescope(telescope)?;
        let (last, left) = binders.split_last()?;
        let fits = !left.is_empty()
            && (self.names)(last.name) == SOME_VALUE
            && last.written != Written::Ghost
            && left.iter().all(|binder| binder.written == Written::Ghost)
            && matches!(self.store.term(last.ty), Some(Term::App(..)));
        fits.then_some((left.len(), last.ty))
    }

    /// A some-type, written as the source writes it: the former with the
    /// parameters left out not written, `ArrayList(T = u64)`. False, with nothing
    /// written, for any other tuple type.
    fn some_type(&mut self, telescope: TelescopeId, depth: u32) -> bool {
        let Some((left, value)) = self.some_fields(telescope) else {
            return false;
        };
        let Some(Term::App(fun, args)) = self.store.term(value) else {
            return false;
        };
        let names: Vec<Name> = self
            .store
            .telescope(telescope)
            .unwrap_or(&[])
            .iter()
            .take(left)
            .map(|binder| binder.name)
            .collect();
        // The type of the value stands under the parameters left out.
        for name in names {
            let text = self.fresh(name);
            self.scope.push(Entry::plain(text, None));
        }
        let count = u32::try_from(left).unwrap_or(u32::MAX);
        self.call_leaving_out(value, fun, args, depth, count);
        self.unbind(left);
        true
    }

    /// A tuple value. The type is not written: the source writes the fields
    /// only, and leaves an implicit one out.
    fn tuple(&mut self, ty: TermId, fields: Range<TermId>, depth: u32) {
        let binders = self
            .tuple_binders(ty, 0)
            .and_then(|id| self.store.telescope(id))
            .unwrap_or(&[])
            .to_vec();
        // A value packed into a some-type is written as the value it holds.
        if !self.options.implicits
            && let Some(telescope) = self.tuple_binders(ty, 0)
            && self.some_fields(telescope).is_some()
            && let Some(value) = self.store.terms(fields).last().copied()
        {
            self.term(value, Place::Top, depth);
            return;
        }
        self.out.push('(');
        let mut written = 0;
        for (position, field) in self.store.terms(fields).to_vec().into_iter().enumerate() {
            let implicit = binders.get(position).is_some_and(|binder| binder.implicit);
            if implicit && !self.options.implicits {
                continue;
            }
            if written > 0 {
                self.out.push_str(", ");
            }
            written += 1;
            self.term(field, Place::Top, depth);
        }
        self.out.push(')');
    }

    /// The fields of the tuple type that `ty` stands for: the type itself, or
    /// a name that unfolds to one.
    fn tuple_binders(&self, ty: TermId, depth: u32) -> Option<TelescopeId> {
        if depth >= MAX_DEPTH {
            return None;
        }
        match self.store.term(ty)? {
            Term::TupleTy(telescope, _) => Some(telescope),
            Term::Global(id, ..) => {
                let body = self.signature.global(id)?.body()?;
                self.tuple_binders(body, depth.saturating_add(1))
            }
            _ => None,
        }
    }

    fn binding(&mut self, id: LetId, depth: u32) {
        let Some(data) = self.store.let_data(id) else {
            let _ = write!(self.out, "<let #{}>", id.index());
            return;
        };
        self.out.push_str("{ ");
        let text = self.fresh(data.name);
        let _ = write!(self.out, "{text}: ");
        // A mark the usage pass inferred stands where the source writes one,
        // in front of the type (`lang.md` 1.2).
        match self.marks.let_mark(id) {
            Some(mark) => {
                let _ = write!(self.out, "{} ", inferred_text(mark));
            }
            None => self.out.push_str(written_text(data.written)),
        }
        self.term(data.ty, Place::Top, depth);
        self.out.push_str(" = ");
        self.term(data.value, Place::Top, depth);
        self.out.push_str("; ");
        let telescope = self.parameters_of(data.ty);
        self.scope.push(Entry::plain(text, telescope));
        self.term(data.body, Place::Top, depth);
        self.unbind(1);
        self.out.push_str("; }");
    }

    fn match_term(&mut self, id: MatchId, depth: u32) {
        let Some(data) = self.store.match_data(id) else {
            let _ = write!(self.out, "<match #{}>", id.index());
            return;
        };
        if self.options.surface {
            self.match_as_written(id, &data, depth);
            return;
        }
        self.out.push_str("match ");
        self.term(data.scrutinee, Place::Head, depth);
        if self.options.motives {
            self.motive(&data, depth);
        }
        self.out.push_str(" {");
        let next = depth.saturating_add(1);
        let outer = self.branch;
        for (at, branch) in self
            .store
            .branches(data.branches)
            .to_vec()
            .into_iter()
            .enumerate()
        {
            self.out.push(' ');
            let mut bound = self.pattern(&branch);
            self.branch = Some((id, count(at)));
            if self.store.telescope_len(branch.hypotheses) > 0 {
                bound = bound.saturating_add(self.telescope(branch.hypotheses, " with ", next));
            }
            self.out.push_str(" => ");
            self.term(branch.body, Place::Top, next);
            self.branch = outer;
            self.out.push(',');
            self.unbind(bound);
        }
        // A catch-all takes the scrutinee as it is and binds nothing, so `_`
        // is the pattern that stands for it (`lang.md` 2.6).
        if let Some(body) = data.default {
            self.out.push_str(" _ => ");
            self.term(body, Place::Top, next);
            self.out.push(',');
        }
        self.out.push_str(" }");
    }

    /// `as x return T`. The motive has one binder, the scrutinee, and the
    /// match carries the name the source gave it.
    fn motive(&mut self, data: &MatchData, depth: u32) {
        let text = self.fresh(data.motive_name);
        let _ = write!(self.out, " as {text} return ");
        self.scope.push(Entry::plain(text, None));
        self.term(data.motive, Place::Top, depth);
        self.unbind(1);
    }

    /// A `match` as the source writes it (`lang.md` 2.1, 2.6): each branch a
    /// pattern and a block, `.C(fields) { body }`, with no `=>` and no `,`,
    /// and a catch-all as `_ { body }`. The hypotheses of a branch have no
    /// name the program can write, so they are not written; the body still
    /// stands under them, so they are brought into scope.
    fn match_as_written(&mut self, id: MatchId, data: &MatchData, depth: u32) {
        self.out.push_str("match ");
        self.term(data.scrutinee, Place::Head, depth);
        self.out.push_str(" {");
        let next = depth.saturating_add(1);
        let outer = self.branch;
        for (at, branch) in self
            .store
            .branches(data.branches)
            .to_vec()
            .into_iter()
            .enumerate()
        {
            self.branch = Some((id, count(at)));
            self.out.push(' ');
            let mut bound = self.pattern_as_written(&branch);
            for binder in self
                .store
                .telescope(branch.hypotheses)
                .unwrap_or(&[])
                .to_vec()
            {
                let text = self.fresh(binder.name);
                self.scope.push(Entry::plain(text, None));
                bound = bound.saturating_add(1);
            }
            self.out.push_str(" { ");
            self.term(branch.body, Place::Top, next);
            self.out.push_str(" }");
            self.unbind(bound);
            self.branch = outer;
        }
        if let Some(body) = data.default {
            self.out.push_str(" _ { ");
            self.term(body, Place::Top, next);
            self.out.push_str(" }");
        }
        self.out.push_str(" }");
    }

    /// The pattern of a branch as the source writes it (`lang.md` 2.6): the
    /// constructor with its dot, a named field bare when the branch binds it
    /// to its own name and `name = x` when not, a positional field in its
    /// place, an implicit one by name after them, and a bare `.C` when
    /// nothing is written. A tuple is `(a, b)`. Every field is bound, in
    /// declaration order, because the body is under all of them.
    fn pattern_as_written(&mut self, branch: &BranchData) -> usize {
        let written = self.store.names(branch.names).to_vec();
        let fields = branch
            .ctor
            .and_then(|ctor| self.signature.ctor(ctor))
            .map(|decl| decl.fields)
            .and_then(|id| self.store.telescope(id))
            .unwrap_or(&[])
            .to_vec();
        if let Some(ctor) = branch.ctor {
            self.out.push('.');
            self.ctor_name(ctor);
        }
        let count = fields.len().max(written.len());
        let mut in_place = Vec::with_capacity(count);
        let mut after = Vec::new();
        for position in 0..count {
            let binder = fields.get(position);
            let name = written
                .get(position)
                .copied()
                .or_else(|| binder.map(|b| b.name));
            let text = match name {
                Some(name) => self.fresh(name),
                None => self.fresh_text("_field"),
            };
            let telescope = binder.and_then(|b| self.parameters_of(b.ty));
            self.scope.push(Entry::plain(text.clone(), telescope));
            let Some(binder) = binder else {
                in_place.push(text);
                continue;
            };
            let declared = (self.names)(binder.name);
            match Slot::of(binder).role {
                Role::Positional => in_place.push(text),
                Role::Named | Role::Defaulted if text == declared => in_place.push(text),
                Role::Named | Role::Defaulted => in_place.push(format!("{declared} = {text}")),
                // A pattern takes a field that does not run by name, after
                // the others, whether or not a call writes it (`lang.md` 2.6).
                Role::Implicit | Role::Found | Role::Written { .. } => {
                    after.push(format!("{declared} = {text}"));
                }
            }
        }
        in_place.extend(after);
        if !in_place.is_empty() || branch.ctor.is_none() {
            let _ = write!(self.out, "({})", in_place.join(", "));
        }
        count
    }

    /// The pattern of a branch. Explicit fields come positionally and implicit
    /// ones by name, as `lang.md` 2.6 writes them. Every field is bound, in
    /// declaration order, because the body is under all of them.
    fn pattern(&mut self, branch: &BranchData) -> usize {
        let written = self.store.names(branch.names).to_vec();
        let fields = branch
            .ctor
            .and_then(|ctor| self.signature.ctor(ctor))
            .map(|decl| decl.fields)
            .and_then(|id| self.store.telescope(id))
            .unwrap_or(&[])
            .to_vec();
        // With no constructor the scrutinee is a tuple, and the branch binds
        // every field, so what is left is the tuple pattern alone.
        if let Some(ctor) = branch.ctor {
            self.ctor_name(ctor);
        }
        // The source names win. A term the checker made may carry fewer, and
        // then the field's declared name stands in.
        let count = fields.len().max(written.len());
        let mut bound = Vec::with_capacity(count);
        for position in 0..count {
            let binder = fields.get(position);
            let name = written
                .get(position)
                .copied()
                .or_else(|| binder.map(|b| b.name));
            let text = match name {
                Some(name) => self.fresh(name),
                None => self.fresh_text("_field"),
            };
            let telescope = binder.and_then(|b| self.parameters_of(b.ty));
            self.scope.push(Entry::plain(text.clone(), telescope));
            bound.push(text);
        }
        if bound.is_empty() && branch.ctor.is_some() {
            return 0;
        }
        // The explicit fields come in order, and the implicit ones by name
        // after them, which is how `lang.md` 2.6 writes `le_step(rest, k: k)`.
        // A tuple pattern has no declared binders, so every name is explicit.
        let implicit_at = |position: usize| fields.get(position).is_some_and(|b| b.implicit);
        let explicit = (0..count).filter(|position| !implicit_at(*position));
        let implicit = (0..count).filter(|position| implicit_at(*position));
        self.out.push('(');
        for (written_so_far, position) in explicit.chain(implicit).enumerate() {
            if written_so_far > 0 {
                self.out.push_str(", ");
            }
            let text = bound.get(position).cloned().unwrap_or_default();
            if implicit_at(position) {
                let _ = write!(self.out, "{text}: {text}");
            } else {
                self.out.push_str(&text);
            }
        }
        self.out.push(')');
        bound.len()
    }

    fn fix(&mut self, id: FixId, depth: u32) {
        let Some(data) = self.store.fix_data(id) else {
            let _ = write!(self.out, "<fix #{}>", id.index());
            return;
        };
        // A `loop` and a local function are one node, and only `kind` tells
        // them apart.
        let word = match data.kind {
            FixKind::Function => "function",
            FixKind::Loop => "loop",
        };
        // The binders and the result are not under the function; only the body
        // is, and there the function comes last. So they are
        // written aside first: the self name is only known once they are in
        // scope, because a binder of that name hides it.
        let around = std::mem::take(&mut self.out);
        // The state of a loop carries no mark in the source either, so the
        // marks the usage pass inferred stand on its binders.
        let state: Vec<Mark> = match self.marks.loop_marks(id) {
            Some(marks) => marks.to_vec(),
            None => Vec::new(),
        };
        let bound = self.telescope_marked(data.telescope, "", depth, &state);
        self.out.push_str(" -> ");
        self.term(data.result, Place::Top, depth);
        if data.unfold == Unfold::Opaque {
            // The core has one node for a local function and for a loop, and
            // an opaque one is a loop that says `unbounded` (`lang.md` 2.14).
            self.out.push_str(" unbounded");
        }
        let signature = std::mem::replace(&mut self.out, around);
        let name = self.fresh(data.name);
        let _ = write!(self.out, "{word} {name}{signature} {{ ");
        self.scope.push(Entry::plain(name, Some(data.telescope)));
        self.term(data.body, Place::Top, depth);
        self.out.push_str("; }");
        self.unbind(bound + 1);
    }

    // ---- pieces ------------------------------------------------------------

    /// Writes `prefix` and then `(binder, binder, ...)`, leaving every binder
    /// in scope. The caller unbinds as many as this returns.
    fn telescope(&mut self, id: TelescopeId, prefix: &str, depth: u32) -> usize {
        self.telescope_marked(id, prefix, depth, &[])
    }

    /// The same, with a mark for each binder that a pass inferred. A binder
    /// past the end of `inferred` keeps the mark the term carries.
    fn telescope_marked(
        &mut self,
        id: TelescopeId,
        prefix: &str,
        depth: u32,
        inferred: &[Mark],
    ) -> usize {
        let binders = self.store.telescope(id).unwrap_or(&[]).to_vec();
        self.out.push_str(prefix);
        self.out.push('(');
        for (position, binder) in binders.iter().enumerate() {
            if position > 0 {
                self.out.push_str(", ");
            }
            self.binder(*binder, depth, inferred.get(position).copied());
        }
        self.out.push(')');
        binders.len()
    }

    /// One binder, `name: linear T`. Its type is under the binders before it, so
    /// it is written before the name is pushed. `inferred` is the mark a pass
    /// found for a binder the source writes none on.
    fn binder(&mut self, binder: Binder, depth: u32, inferred: Option<Mark>) {
        let text = self.fresh(binder.name);
        let _ = write!(self.out, "{text}: ");
        // The prefixes stand at the head of the type, as the source writes
        // them (`lang.md` 1.2).
        match inferred {
            Some(mark) => {
                let _ = write!(self.out, "{} ", inferred_text(mark));
            }
            None => self.out.push_str(written_text(binder.written)),
        }
        if binder.key {
            self.out.push_str("constant ");
        }
        self.term(binder.ty, Place::Top, depth);
        if let Some(default) = binder.default {
            self.out.push_str(" = ");
            self.term(default, Place::Top, depth);
        }
        let telescope = self.parameters_of(binder.ty);
        self.scope.push(Entry::plain(text, telescope));
    }

    // ---- names -------------------------------------------------------------

    /// The number a metavariable is written with: counted from the base when
    /// there is one, and the number it really has when there is none or when
    /// it was made before the base, which nothing of one definition is.
    fn meta_number(&self, id: MetaId) -> u32 {
        match self.options.meta_base {
            Some(base) => id.index().checked_sub(base).unwrap_or(id.index()),
            None => id.index(),
        }
    }

    fn variable(&mut self, ix: Ix) {
        let from_end = (ix.0 as usize).checked_add(1);
        let found = from_end
            .and_then(|back| self.scope.len().checked_sub(back))
            .and_then(|position| self.scope.get(position))
            .map(|entry| entry.text.clone());
        let Some(text) = found else {
            // A term printed on its own may mention binders that are not here.
            let _ = write!(self.out, "#{}", ix.0);
            return;
        };
        self.out.push_str(&text);
    }

    fn global_name(&mut self, id: GlobalId) {
        // A name that renames a definition of another module is written as
        // the path of that definition (`lang.md` 2.9).
        let id = match self
            .alias_target(id)
            .and_then(|target| self.store.term(target))
        {
            Some(Term::Global(target, ..)) => target,
            Some(Term::TypeCon(target)) => return self.type_con_name(target),
            _ => id,
        };
        match self.signature.global(id) {
            Some(decl) => {
                let text = (self.names)(decl.name);
                if let Some(module) = self.modules.of_global(id, &text)
                    && !module.is_empty()
                {
                    let _ = write!(self.out, "{module}.");
                }
                self.out.push_str(&text);
            }
            None => {
                let _ = write!(self.out, "<global #{}>", id.index());
            }
        }
    }

    /// What a global that renames a definition of another module stands
    /// for: `public ArrayList = std.array_list.ArrayList;` has the body `std.array_list.ArrayList`, a name
    /// written behind its module. A renaming of a renaming is followed to
    /// the end. Any other global is not a renaming.
    fn alias_target(&self, id: GlobalId) -> Option<TermId> {
        let mut at = id;
        let mut found = None;
        // A chain of renamings is as long as the modules it crosses, and no
        // run holds a chain this long; the bound only keeps the walk total.
        for _ in 0..MAX_RENAMINGS {
            // A function is no renaming, and is read no further than that.
            let Some(decl) = self.signature.global(at) else {
                break;
            };
            if decl.body_is_function(self.store) != Some(false) {
                break;
            }
            let Some(body) = decl.body() else {
                break;
            };
            match self.store.term(body) {
                Some(Term::Global(target, ..))
                    if target != at && self.modules.of_global(target, "").is_some() =>
                {
                    found = Some(body);
                    at = target;
                }
                Some(Term::TypeCon(target)) if self.modules.of_type_con(target, "").is_some() => {
                    return Some(body);
                }
                _ => break,
            }
        }
        found
    }

    fn type_con_name(&mut self, id: TypeConId) {
        match self.signature.type_con(id) {
            Some(decl) => {
                let text = (self.names)(decl.name);
                if let Some(module) = self.modules.of_type_con(id, &text)
                    && !module.is_empty()
                {
                    let _ = write!(self.out, "{module}.");
                }
                self.out.push_str(&text);
            }
            None => {
                let _ = write!(self.out, "<type #{}>", id.index());
            }
        }
    }

    fn ctor_name(&mut self, id: CtorId) {
        match self.signature.ctor(id) {
            Some(decl) => {
                let text = (self.names)(decl.name);
                self.out.push_str(&text);
            }
            None => {
                let _ = write!(self.out, "<ctor #{}>", id.index());
            }
        }
    }

    /// The text to write a new binder with. An inner binder that would hide an
    /// outer one of the same name gets `'1`, then `'2`, and so on.
    fn fresh(&self, name: Name) -> String {
        self.fresh_text(&(self.names)(name))
    }

    fn fresh_text(&self, base: &str) -> String {
        let taken = |text: &str| self.scope.iter().any(|entry| &*entry.text == text);
        if !taken(base) {
            return base.to_string();
        }
        let mut tick: u32 = 1;
        loop {
            let candidate = format!("{base}'{tick}");
            if !taken(&candidate) {
                return candidate;
            }
            // The scope is finite, so some number is free.
            tick = tick.saturating_add(1);
        }
    }

    /// Drops the last `count` binders of the scope.
    fn unbind(&mut self, count: usize) {
        let keep = self.scope.len().saturating_sub(count);
        self.scope.truncate(keep);
    }
}

/// `base`, which `taken` holds, with the first mark that it does not hold.
/// It is what `fresh_text` does, against a list instead of the scope, for the
/// entries of a context that are named before the walk begins.
///
/// A mark can never be a name of the source: an identifier is `_`, a letter or
/// a digit (`lus_syntax::lexer`), so no name holds a `'`.
fn marked(base: &str, taken: &IdSet<Rc<str>>, marks: &mut IdMap<String, u32>) -> String {
    // Every mark below this one is taken already.
    let mut tick: u32 = marks.get(base).copied().unwrap_or(1);
    loop {
        let candidate = format!("{base}'{tick}");
        if !taken.contains(candidate.as_str()) {
            marks.insert(base.to_string(), tick);
            return candidate;
        }
        // The context is finite, so some number is free.
        tick = tick.saturating_add(1);
    }
}

/// A string literal with its quotes, using the six escapes of `lang.md` 2.1.
/// A byte that is not printable ASCII is written `\xHH`, so any byte comes out.
fn quoted(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len().saturating_add(2));
    out.push('"');
    for &byte in bytes {
        match byte {
            b'"' => out.push_str("\\\""),
            b'\\' => out.push_str("\\\\"),
            b'\n' => out.push_str("\\n"),
            b'\t' => out.push_str("\\t"),
            0 => out.push_str("\\0"),
            0x20..=0x7e => out.push(byte as char),
            _ => {
                let _ = write!(out, "\\x{byte:02x}");
            }
        }
    }
    out.push('"');
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::Builder;

    #[test]
    fn a_string_keeps_every_byte() {
        assert_eq!(quoted(b"hi"), "\"hi\"");
        assert_eq!(quoted(b"a\nb\tc"), "\"a\\nb\\tc\"");
        assert_eq!(quoted(b"say \"no\""), "\"say \\\"no\\\"\"");
        assert_eq!(quoted(b"back\\slash"), "\"back\\\\slash\"");
        assert_eq!(quoted(&[0, 0x01, 0xff]), "\"\\0\\x01\\xff\"");
        assert_eq!(quoted(b""), "\"\"");
    }

    #[test]
    fn an_id_the_store_does_not_hold_prints_instead_of_panicking() {
        let builder = Builder::new();
        assert_eq!(builder.print(TermId::new(0)), "<term #0>");
    }

    /// A global of the table of the library, of no type that matters here.
    fn known(builder: &mut Builder, qualified: &str) -> TermId {
        let sort = builder.sort();
        let (_, name) = qualified.split_once('.').unwrap_or(("", qualified));
        let id = builder.declare(name, sort);
        builder.note_known(id, qualified);
        builder.global(id)
    }

    fn with_operators(builder: &Builder, term: TermId) -> String {
        let options = PrintOptions {
            operators: true,
            ..PrintOptions::default()
        };
        builder.print_with(term, options)
    }

    #[test]
    fn each_numbers_own_definitions_print_as_their_operator() {
        let mut b = Builder::new();
        let (one, two) = (b.nat_lit(1), b.nat_lit(2));
        let part_sum = known(&mut b, "memory.part_sum");
        let sum = b.app(part_sum, &[one, two]);
        assert_eq!(with_operators(&b, sum), "1 + 2");
        // A function by recursion, shown before it unfolds.
        let at_most = known(&mut b, "prelude.NaturalLessOrEqual");
        let claim = b.app(at_most, &[one, two]);
        assert_eq!(with_operators(&b, claim), "1 <= 2");
        // `Not(Same(precision, a, b))` is `a != b`.
        let same = known(&mut b, "floats.Same");
        let precision = b.nat_lit(0);
        let equal = b.app(same, &[precision, one, two]);
        let not = known(&mut b, "prelude.Not");
        let unequal = b.app(not, &[equal]);
        assert_eq!(with_operators(&b, unequal), "1 != 2");
        // Off, the names stand.
        assert_eq!(b.print(sum), "part_sum(1, 2)");
    }

    #[test]
    fn the_first_field_of_the_call_of_an_operators_extern_is_the_operator() {
        let mut b = Builder::new();
        let (one, two, key) = (b.nat_lit(1), b.nat_lit(2), b.nat_lit(0));
        let extern_sum = known(&mut b, "fixed_integers.fixed_integer_sum");
        let call = b.app(extern_sum, &[key, key, one, two, key, key]);
        let value = b.proj(call, 0, "sum");
        assert_eq!(with_operators(&b, value), "1 + 2");
        // The equation is no operator.
        let same = b.proj(call, 1, "same");
        assert!(with_operators(&b, same).ends_with(".same"));
    }

    #[test]
    fn a_function_of_a_trait_at_an_instance_of_the_table_is_the_operator() {
        let mut b = Builder::new();
        let (one, two, key) = (b.nat_lit(1), b.nat_lit(2), b.nat_lit(0));
        let ty = b.sort();
        let less = known(&mut b, "prelude.Less");
        let order_of = known(&mut b, "fixed_integers.order_of_fixed_integer");
        let order = b.app(order_of, &[key, key]);
        let claim = b.app(less, &[ty, order, one, two]);
        assert_eq!(with_operators(&b, claim), "1 < 2");
        // At an instance the table does not give, the call stands.
        let other = known(&mut b, "prelude.order_of_mine");
        let claim = b.app(less, &[ty, other, one, two]);
        assert!(!with_operators(&b, claim).contains('<'));
    }

    #[test]
    fn a_term_nested_past_the_limit_is_cut_off() {
        // Ten thousand frames of the printer need more stack than a test
        // thread is given, so this one runs on a big one.
        let text = lus_testkit::with_big_stack(|| {
            let mut builder = Builder::new();
            let mut term = builder.u64_lit(1);
            for _ in 0..(MAX_DEPTH + 10) {
                term = builder.proj(term, 0, "f");
            }
            builder.print(term)
        });
        assert!(
            text.starts_with(TOO_DEEP),
            "{}",
            &text[..20.min(text.len())]
        );
        // The ten nodes above the limit are still written, and nothing
        // overflowed on the way out.
        assert!(text.ends_with(".f"));
        assert_eq!(text.len(), TOO_DEEP.len() + 2 * MAX_DEPTH as usize);
    }
}
