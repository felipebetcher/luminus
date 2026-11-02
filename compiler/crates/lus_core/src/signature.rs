//! What the core knows about top-level things. The elaborator
//! fills it as it goes; evaluation only reads it.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::class::ClassFormula;
use crate::count;
use crate::error::CoreError;
use crate::float::FloatOp;
use crate::ids::TypeConId;
use crate::ids::{Class, CtorId, DecidedId, GlobalId, LevelId, Name, TelescopeId, TermId};
use crate::integer::{Named, Operation};
use crate::library::{Found, Known};
use crate::store::TermStore;
use crate::term::{Range, Term, Unfold};

/// How many globals deep a height is read before a deeper one counts as
/// `0`: a bound on the walk, which only orders what conversion unfolds.
const HEIGHT_DEPTH: usize = 256;

/// What kind of top-level thing a global is.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum GlobalKind {
    /// A definition written in Luminus.
    Def,
    /// A declaration: a name with a type and no body. Whether it produces
    /// code is the class of its type, and whether a declared type has a size
    /// is the backend's table (`lang.md` 2.2).
    Extern,
}

/// A definition or a declaration.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct GlobalDecl {
    /// The name, for printing only.
    pub name: Name,
    /// Its type, closed.
    pub ty: TermId,
    /// Its body. `None` for an `extern`, or a forward declaration whose
    /// definition has not come yet.
    pub body: Option<TermId>,
    /// `Opaque` for what may not end.
    pub unfold: Unfold,
    /// Which of the two it is.
    pub kind: GlobalKind,
}

/// Whether the calls of a function are inlined, as the attributes of its
/// definition ask (`lang.md` 2.2).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub enum Inlining {
    /// The optimizer decides.
    #[default]
    Default,
    /// `inline`: every call is inlined.
    Always,
    /// `noinline`: no call is.
    Never,
}

/// How the code of a global is compiled, as the attributes of its
/// definition ask (`lang.md` 2.2). Nothing the checker reads: a program with
/// its attributes taken out is the same program.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Compile {
    /// Whether its calls are inlined.
    pub inline: Inlining,
    /// `cold`: it is called rarely.
    pub cold: bool,
}

/// A cell of static memory (`lang.md` 2.2): what the definition that made it
/// gave `memory.static`. The cell itself is a declared value of type
/// `Ref(T)`, a name with no body, since its address is a new one that only
/// its type speaks of (`lang.md` 2.15).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct StaticCell {
    /// `T`, the type of what the cell holds, closed.
    pub ty: TermId,
    /// The value the cell holds when the program starts, closed: a value
    /// form of `T`, or a `const` with the value form it computes to.
    pub value: TermId,
    /// The access to the cell, a declared value no name of a program
    /// reaches: it is in scope in `main` from its first statement
    /// (`lang.md` 4.2).
    pub access: GlobalId,
}

/// An inductive type former.
///
/// # Invariants
///
/// `ctors` is in declaration order and only [`Signature::add_ctor`] fills it;
/// [`Signature::add_type_con`] empties it. The position of a constructor in it
/// is its `number`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct TypeConDecl {
    /// The name, for printing only.
    pub name: Name,
    /// The parameters: the same variable in every constructor's result.
    pub params: TelescopeId,
    /// The indices, under the parameters.
    pub indices: TelescopeId,
    /// The universe level of the type.
    pub level: LevelId,
    /// The class written in front of `type`, when one was. With none, the
    /// class comes from the fields of the constructors (`lang.md` 2.4).
    pub class: Option<Class>,
    /// Its constructors, in declaration order. `add_ctor` fills this.
    pub ctors: Vec<CtorId>,
    /// The width in bytes of its tag when its definition says
    /// `#[tagged(W)]`: it then has the tag shape at that width, never the
    /// niche shape (`lang.md` 2.2, 5).
    pub tagged: Option<u32>,
}

/// One constructor of one type former.
///
/// # Invariants
///
/// `number` is the position of the constructor in [`TypeConDecl::ctors`] of its
/// type, and [`Signature::add_ctor`] sets it. `fields` stands under the
/// parameters of the type and `result_indices` under the parameters and the
/// fields.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct CtorDecl {
    /// The name, for printing only.
    pub name: Name,
    /// The type it belongs to.
    pub type_con: TypeConId,
    /// Its fields, under the parameters of the type.
    pub fields: TelescopeId,
    /// The indices of its result, under the parameters and the fields.
    pub result_indices: Range<TermId>,
    /// Its position in the type. `add_ctor` sets this from the position, so a
    /// caller need not count.
    pub number: u32,
    /// Where it is visible: everywhere, or in the module of its type only
    /// (`lang.md` 2.9). A value is taken apart, and its access cut and
    /// mended, only where its constructor is visible (`lang.md` 2.10, 4.1).
    pub visible: Visible,
}

/// Where a constructor is visible (`lang.md` 2.9).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub enum Visible {
    /// In every module: the type and the constructor are `pub`.
    #[default]
    Everywhere,
    /// In this module only, by its number in the run: the one that defines
    /// the type.
    Module(u32),
}

impl Visible {
    /// Whether a definition of the module `here` sees it. A definition the
    /// run gives no module sees every constructor.
    ///
    /// # Cost
    ///
    /// Constant time: one match.
    pub fn from(self, here: Option<u32>) -> bool {
        match (self, here) {
            (Visible::Everywhere, _) | (_, None) => true,
            (Visible::Module(module), Some(here)) => module == here,
        }
    }
}

/// The names the checker treats specially (`lang.md` 2.11). Each one is set
/// when the file of `std/` that the table of `library.rs` names declares it.
/// When one is not set, none of the rules that need it fire.
///
/// # Invariants
///
/// `version` goes up on every [`Builtins::set`] and [`Builtins::clear`], so a
/// reader that keeps a table over this one reads it again when `version`
/// moves. A name that is not set makes none of the rules that need it fire.
/// It is `Copy`, and a [`SignatureMark`] holds a copy of it, one slot for each
/// name of the table.
///
/// # Called by
///
/// [`Signature::builtins`], [`Signature::builtins_mut`].
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Builtins {
    /// What the library declared for each name of the table, by the name.
    found: [Option<Found>; Known::COUNT],
    /// How many times the table changed: a reader that keeps a table of its
    /// own over this one reads it again when this moves.
    version: u32,
    /// The name of the value among the fields of a some-type, `self`
    /// (`lang.md` 2.3 and 2.13): a tuple type is one when its last field has
    /// this name.
    pub some_value: Option<Name>,
    /// The proofs the equations of the machine externs give on literals,
    /// which no term of the program holds (`lang.md` 2.15).
    pub equations: Equations,
    /// The `Mask` of the first thread, which no name of a program
    /// reaches: it is in scope in `main` from its first statement, and
    /// `main` may leave it (`lang.md` 4.2 and 4.8).
    pub first_root: Option<GlobalId>,
    /// The `Blocking` of the first thread, which no name of a program
    /// reaches: it is in scope in `main` from its first statement, and
    /// `main` may leave it (`lang.md` 4.2).
    pub first_blocking: Option<GlobalId>,
}

impl Default for Builtins {
    fn default() -> Self {
        Builtins {
            found: [None; Known::COUNT],
            version: 0,
            some_value: None,
            equations: Equations::default(),
            first_root: None,
            first_blocking: None,
        }
    }
}

impl Builtins {
    /// What the library declared for a name of the table, as the checker
    /// reads it. `None` where the library declared nothing for it.
    pub fn found(&self, known: Known) -> Option<Found> {
        self.found[known as usize]
    }

    /// The global the library declared for a name of the table.
    ///
    /// # Cost
    ///
    /// Constant time: an index and a match.
    pub fn global(&self, known: Known) -> Option<GlobalId> {
        match self.found(known)? {
            Found::Global(id) => Some(id),
            Found::Type(_) | Found::Ctor(_) => None,
        }
    }

    /// The type former the library declared for a name of the table.
    ///
    /// # Cost
    ///
    /// Constant time: an index and a match.
    pub fn type_con(&self, known: Known) -> Option<TypeConId> {
        match self.found(known)? {
            Found::Type(id) => Some(id),
            Found::Global(_) | Found::Ctor(_) => None,
        }
    }

    /// The constructor the library declared for a name of the table.
    ///
    /// # Cost
    ///
    /// Constant time: an index and a match.
    pub fn ctor(&self, known: Known) -> Option<CtorId> {
        match self.found(known)? {
            Found::Ctor(id) => Some(id),
            Found::Global(_) | Found::Type(_) => None,
        }
    }

    /// Says what the library declared for a name of the table.
    pub fn set(&mut self, known: Known, found: Found) {
        self.found[known as usize] = Some(found);
        self.version = self.version.wrapping_add(1);
    }

    /// How many times the table changed.
    pub fn version(&self) -> u32 {
        self.version
    }

    /// Says what the library declared for each name of a group, in its
    /// order.
    pub fn set_all<const N: usize>(&mut self, group: [Known; N], found: [Found; N]) {
        for (known, found) in group.into_iter().zip(found) {
            self.set(known, found);
        }
    }

    /// Says that the library declared nothing for a name of the table.
    pub fn clear(&mut self, known: Known) {
        self.found[known as usize] = None;
        self.version = self.version.wrapping_add(1);
    }

    /// The name of the table a global is, when it is one.
    ///
    /// # Cost
    ///
    /// Scans the table of names from the first, so linear in the number of names of
    /// [`Known::ALL`], one [`Builtins::global`] for each, and it stops at the first
    /// match. It keeps nothing; [`crate::eval::Cx::known_of`] keeps a table by global
    /// and calls this once for each change of `version`.
    ///
    /// # Called by
    ///
    /// [`Builtins::computed`], [`crate::eval::Cx::known_of`].
    pub fn known_of(&self, id: GlobalId) -> Option<Known> {
        Known::ALL
            .iter()
            .copied()
            .find(|known| self.global(*known) == Some(id))
    }

    /// The globals of a group of names of the table, in its order.
    pub fn globals<const N: usize>(&self, group: [Known; N]) -> [Option<GlobalId>; N] {
        group.map(|known| self.global(known))
    }

    /// The constructors of a group of names of the table, in its order.
    pub fn ctors<const N: usize>(&self, group: [Known; N]) -> [Option<CtorId>; N] {
        group.map(|known| self.ctor(known))
    }

    /// The extern of `machine.lus` or of `floats.lus` that the checker
    /// computes on literals, when `id` is one (`lang.md` 2.11 and 2.15). It is the one list of
    /// them that evaluation, strict evaluation and the table of what never
    /// reduces read.
    ///
    /// # Cost
    ///
    /// One [`Builtins::known_of`], so linear in the number of names of the table,
    /// then one [`Builtins::computed_of`]. It does this on every call.
    ///
    /// # Called by
    ///
    /// `crate::strict::Run::has_rule`, `crate::strict::Run::keys_of_rule`,
    /// [`crate::check::closed::no_equation`].
    pub fn computed(&self, id: GlobalId) -> Option<Computed> {
        Builtins::computed_of(self.known_of(id)?)
    }

    /// The same, of the name of the table a global is.
    ///
    /// # Cost
    ///
    /// Searches each group of names for `known` with `position`: linear in the sizes
    /// of the groups of [`Known`], at most once each. It allocates nothing.
    ///
    /// # Called by
    ///
    /// [`Builtins::computed`], `crate::eval::machine_call`,
    /// [`crate::eval::owes_what_fails`].
    pub fn computed_of(known: Known) -> Option<Computed> {
        let at = |group: &[Known]| group.iter().position(|one| *one == known);
        match known {
            Known::MachineNat => return Some(Computed::Nat),
            Known::MachineInt => return Some(Computed::Int),
            Known::FloatsBitsOf => return Some(Computed::BitsOf),
            _ => {}
        }
        if let Some(found) = at(&Known::FLOATS) {
            return FloatOp::ALL.get(found).copied().map(Computed::Float);
        }
        if let Some(found) = at(&Known::OPERATIONS) {
            return Operation::ALL.get(found).copied().map(Computed::Operation);
        }
        if let Some(found) = at(&Known::NAMED) {
            return Named::ALL.get(found).copied().map(Computed::Named);
        }
        at(&Known::WRAPPING)
            .map(Computed::Wrapping)
            .or_else(|| at(&Known::CHECKED).map(Computed::Checked))
            .or_else(|| at(&Known::CONVERSIONS).map(Computed::Conversion))
    }
}

/// An extern of `machine.lus` or of `floats.lus` that the checker computes
/// on literals (`lang.md` 2.11 and 2.15).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Computed {
    /// `nat`, an integer of an unsigned type as a `Nat`.
    Nat,
    /// `int`, an integer of either sign as an `Int`.
    Int,
    /// An operation an operator stands for.
    Operation(Operation),
    /// A wrapping form, by its place in `Builtins::wrapping`.
    Wrapping(usize),
    /// A checked form, by its place in `Builtins::checked`.
    Checked(usize),
    /// A conversion, by its place in `Builtins::conversions`.
    Conversion(usize),
    /// An operation called by name that is no wrapping or checked form.
    Named(Named),
    /// `bits_of`, the bits of a float as a `Nat`.
    BitsOf,
    /// An operation of `floats.lus` that runs.
    Float(FloatOp),
}

impl Computed {
    /// How many keys it takes before its operands: the sign and the width
    /// of an operation, of a wrapping form and of a checked form, and those
    /// of the source and of the target of a conversion, and the width alone
    /// of a named operation on unsigned values only, and the precision of
    /// an operation on floats with the sign and the width of the integer of
    /// a conversion. `nat` and `int` read the keys off their literal, which
    /// comes last, and `bits_of` reads its precision with its float.
    ///
    /// # Cost
    ///
    /// Constant time: a match, and the `keys` of the operation it holds.
    pub fn keys(self) -> usize {
        match self {
            Computed::Nat | Computed::Int => 0,
            Computed::BitsOf => 2,
            Computed::Float(op) => op.keys(),
            Computed::Operation(_) | Computed::Wrapping(_) | Computed::Checked(_) => 2,
            Computed::Conversion(_) => 4,
            Computed::Named(named) => named.keys(),
        }
    }
}

/// The proofs the equations of `lang.md` 2.15 put in a `Dec` or a `Result`
/// of a machine extern applied to literals. Each is a decided hole whose goal
/// is a function of the extern's parameters, so the proof at one call is it
/// applied to the literals: the equation is part of what the `extern`
/// asserts, as its type is.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Equations {
    /// `lt` of `a` and `b` is `.Yes` of this when `a < b`.
    pub lt_yes: Option<DecidedId>,
    /// `lt` of `a` and `b` is `.No` of this when `a >= b`.
    pub lt_no: Option<DecidedId>,
    /// `eq` of `a` and `b` is `.No` of this when `a != b`.
    pub eq_no: Option<DecidedId>,
    /// A checked form is `.Error` of its own when what its operator owes does
    /// not hold of the two literals, in the order of `Builtins::checked`
    /// (`lang.md` 2.11).
    pub misses: [Option<DecidedId>; 7],
}

/// What an entry older than the newest mark was before a change, which a
/// rewind puts back.
#[derive(Clone)]
enum Undo {
    Global(GlobalId, GlobalDecl),
    TypeCon(TypeConId, TypeConDecl),
    Ctor(CtorId, CtorDecl),
}

/// A point in the history of a [`Signature`], which it can be taken back to:
/// how many globals, formers and constructors it held, the builtins, and how
/// many changes to older entries it had written down.
///
/// # Invariants
///
/// `globals`, `type_cons` and `ctors` are the lengths of the three vectors at the
/// mark, `builtins` the table at the mark, and `undo` the length of the log. It
/// is valid for the signature it was taken from, while no rewind has gone
/// below it.
///
/// # Called by
///
/// [`Signature::mark`], [`Signature::rewind`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SignatureMark {
    globals: usize,
    type_cons: usize,
    ctors: usize,
    builtins: Builtins,
    undo: usize,
}

/// How many entries of each kind there were at the newest mark. A change to
/// an entry below it is written down; with no mark taken nothing is.
#[derive(Clone, Copy, Default)]
struct Watch {
    globals: u32,
    type_cons: u32,
    ctors: u32,
}

/// Everything the core knows about the top level of a program.
///
/// # Invariants
///
/// `ghosts`, `modules`, `checker_runs`, `variadic`, `c_symbols`, `objective`,
/// `statics`, `devices`, `actions` and `compiles` are keyed by global, and every key is
/// below the length of `globals`: a rewind drops the keys of a global it drops.
/// `undo` holds, oldest first, the entries below `watch` as they were before each
/// change, so a rewind puts back what a change took.
///
/// `formulas`, `held_formulas`, `known_formulas`, `code_binders` and
/// `erased_binders` are caches with one cell for each type former or global.
/// Any change to a former, a constructor, the type or the body of a global,
/// or the builtins, empties the last two, and each formula computed while
/// what the change touched was declared. `heights` is emptied only when a
/// body is replaced or put back.
///
/// # Called by
///
/// [`crate::eval::Cx`], `lus_elab::ctx::Ctx`.
#[derive(Clone, Default)]
pub struct Signature {
    globals: Vec<GlobalDecl>,
    type_cons: Vec<TypeConDecl>,
    ctors: Vec<CtorDecl>,
    builtins: Builtins,
    /// The entries older than the newest mark as they were before each change
    /// since, oldest change first.
    undo: Vec<Undo>,
    watch: Watch,
    /// The class formula of each type former, one for each, computed the
    /// first time a class asks for it. A formula reads formers, constructors,
    /// the types and bodies of globals and the builtins through the types of
    /// its fields, so a change to one of those forgets each formula computed
    /// while what it touched was declared.
    formulas: Vec<OnceLock<KeptFormula>>,
    /// The same, as a value held `tracked` reads its fields: there a
    /// `0 type` has the class its fields give (`lang.md` 2.4).
    held_formulas: Vec<OnceLock<KeptFormula>>,
    /// The same, with only what is known counted: a field whose class only
    /// counts as one, by the sort of a variable or of a field, adds nothing
    /// (rule 2 of `lang.md` 1.3).
    known_formulas: Vec<OnceLock<KeptFormula>>,
    /// How many times the class formulas were forgotten. A class computed
    /// from the formers, the constructors, the types and bodies of globals
    /// and the builtins stands while it stays the same.
    class_epoch: u64,
    /// For each of the last [`CHANGES_KEPT`] times, oldest first, the count
    /// it brought `class_epoch` to and the lowest global and former that it
    /// or any later one changed.
    class_changes: VecDeque<(u64, ClassFloor)>,
    /// The top-level definitions written `0 T`: ghost constants, erased
    /// whatever the class of `T`, with no place in code (`lang.md` 1.2).
    ghosts: BTreeSet<GlobalId>,
    /// The module each global is defined in, by its number in the run, for
    /// the constructors it sees (`lang.md` 2.9).
    modules: BTreeMap<GlobalId, u32>,
    /// The functions whose result is `const U`: they run in the checker at
    /// every call (`lang.md` 2.15).
    checker_runs: BTreeSet<GlobalId>,
    /// The declared C functions written with `...`, each with how many of
    /// its binders stand before it (`lang.md` 5). Typing reads none of it.
    variadic: BTreeMap<GlobalId, u32>,
    /// The declared C functions and values that name their C symbol after
    /// `=`, each with it (`lang.md` 2.2). Typing reads none of it.
    c_symbols: BTreeMap<GlobalId, Name>,
    /// The actions: a call of one is no term, so evaluation never unfolds
    /// it (rule 6 of `lang.md` 1.3).
    actions: Vec<bool>,
    /// How each global is compiled, one for each global. Typing reads none
    /// of it (`lang.md` 2.2).
    compiles: Vec<Compile>,
    /// The cells of static memory, each with what its definition gave
    /// (`lang.md` 2.2).
    statics: BTreeMap<GlobalId, StaticCell>,
    /// The cell each access to a cell of static memory is the access to.
    static_accesses: BTreeMap<GlobalId, GlobalId>,
    /// The declared values whose type is a `Ref(T)`, each with its `Device`
    /// (`lang.md` 4.2).
    devices: BTreeMap<GlobalId, GlobalId>,
    /// The declared value each such `Device` is the `Device` of.
    device_values: BTreeMap<GlobalId, GlobalId>,
    /// The declared types of the library that `Objective` answers by name,
    /// each with its answer (`lang.md` 3.8). Any other declared type is
    /// answered by its class.
    objective: BTreeMap<GlobalId, bool>,
    /// For each global whose type is a function type, which of its binders
    /// may hold a code address: the arguments a call is read at to know
    /// whether it is a term. Computed the first time a call asks, and
    /// emptied with the class formulas, which it reads.
    code_binders: Vec<OnceLock<Vec<bool>>>,
    /// For each global whose type is a function type, which of the binders
    /// of its first `Pi` hold their argument at `0`: the arguments of a call
    /// that stand in an erased position. Computed the first time a call
    /// asks, and emptied with the class formulas, which it reads.
    erased_binders: Vec<OnceLock<Vec<bool>>>,
    /// The definitional height of each global, computed the first time a
    /// conversion asks for it. A height reads the bodies and nothing else
    /// of the signature, so it is kept until a body is replaced or put
    /// back.
    heights: Vec<OnceLock<u32>>,
}

/// A class formula kept, with what the signature declared when it was
/// computed: a change that touched only globals and formers declared after
/// it changes nothing it read.
struct KeptFormula {
    formula: ClassFormula,
    globals: u32,
    type_cons: u32,
    /// The value of `class_epoch` it was kept at.
    epoch: u64,
    /// The last value of `class_epoch` a build with debug assertions
    /// computed it again at.
    checked: AtomicU64,
}

impl Clone for KeptFormula {
    fn clone(&self) -> Self {
        KeptFormula {
            formula: self.formula.clone(),
            globals: self.globals,
            type_cons: self.type_cons,
            epoch: self.epoch,
            checked: AtomicU64::new(self.checked.load(Ordering::Relaxed)),
        }
    }
}

/// How many of the last changes [`Signature::class_stands`] looks back
/// over. A class read before them is read again.
const CHANGES_KEPT: usize = 128;

/// The lowest global and the lowest type former a change of the signature
/// touched: what was read before either existed reads nothing it changed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct ClassFloor {
    globals: u32,
    type_cons: u32,
}

impl ClassFloor {
    /// A change that may touch anything: the builtins, or a rewind.
    const ALL: ClassFloor = ClassFloor {
        globals: 0,
        type_cons: 0,
    };

    /// A change to the global `id` alone.
    fn global(id: GlobalId) -> ClassFloor {
        ClassFloor {
            globals: id.index(),
            type_cons: u32::MAX,
        }
    }

    /// A change to the type former `id` alone, or to one of its
    /// constructors.
    fn type_con(id: TypeConId) -> ClassFloor {
        ClassFloor {
            globals: u32::MAX,
            type_cons: id.index(),
        }
    }

    /// The lower of the two, part by part.
    fn lowest(self, other: ClassFloor) -> ClassFloor {
        ClassFloor {
            globals: self.globals.min(other.globals),
            type_cons: self.type_cons.min(other.type_cons),
        }
    }
}

impl Signature {
    /// A signature that holds nothing.
    pub fn new() -> Self {
        Signature::default()
    }

    // ---- globals -----------------------------------------------------------

    /// Adds a definition or a declaration.
    ///
    /// # Cost
    ///
    /// Five pushes, one for the declaration, one for how it is compiled and
    /// one for each cache cell: constant time, amortised. It does not empty
    /// the class formulas.
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::declare_global`.
    pub fn add_global(&mut self, decl: GlobalDecl) -> GlobalId {
        let id = GlobalId::new(count(self.globals.len()));
        self.globals.push(decl);
        self.compiles.push(Compile::default());
        self.code_binders.push(OnceLock::new());
        self.erased_binders.push(OnceLock::new());
        self.heights.push(OnceLock::new());
        id
    }

    /// The definitional height of a global: `0` for one that does not unfold,
    /// an `extern` or an opaque definition, and one more than the highest
    /// global its body names for any other. A global met again while its
    /// own height is asked counts as `0`. Conversion unfolds the higher of two
    /// calls first, so that the two meet at one head before either unfolds
    /// past it.
    ///
    /// # Cost
    ///
    /// Reads the height from the cache when it is there. Otherwise it walks the whole
    /// body of the global once, node by node, through [`crate::children::children`],
    /// and asks itself the height of each other global the body names, so it walks
    /// the bodies of every global the body reaches, down to `HEIGHT_DEPTH` deep. A
    /// global met again while it is asked counts `0`. A height is kept only when no
    /// definition it read was missing a body; one that is not kept is walked again at
    /// the next call, and the walk takes the size of the bodies it reaches.
    ///
    /// # Mirrors
    ///
    /// `lus_kernel::eval::height` checks this again: the definitional height of
    /// a global (`lang.md` 2.2).
    ///
    /// # Called by
    ///
    /// `crate::conv::Conversion::higher`, where two glued calls are compared: it asks the height of
    /// each of the two heads.
    pub fn height(&self, store: &TermStore, id: GlobalId) -> u32 {
        let mut asking = Vec::new();
        self.height_asking(store, id, &mut asking).0
    }

    /// The same, with the globals whose height is being asked, and whether
    /// the height holds for good: it reads no definition whose body has not
    /// come yet. Only such a height is kept, so giving a body forgets none.
    fn height_asking(
        &self,
        store: &TermStore,
        id: GlobalId,
        asking: &mut Vec<GlobalId>,
    ) -> (u32, bool) {
        crate::watch::body(id);
        if let Some(known) = self
            .heights
            .get(id.index() as usize)
            .and_then(OnceLock::get)
        {
            return (*known, true);
        }
        let Some(decl) = self.global(id) else {
            return (0, true);
        };
        let body = match (decl.body, decl.unfold, decl.kind) {
            (Some(body), Unfold::Transparent, _) => body,
            (None, _, GlobalKind::Def) => return (0, false),
            _ => return (0, true),
        };
        if asking.contains(&id) || asking.len() >= HEIGHT_DEPTH {
            return (0, true);
        }
        asking.push(id);
        let mut highest = 0;
        let mut holds = true;
        let mut seen = BTreeSet::new();
        let mut stack = vec![body];
        while let Some(term) = stack.pop() {
            if !seen.insert(term) {
                continue;
            }
            let Some(node) = store.term(term) else {
                continue;
            };
            if let Term::Global(named) = node
                && named != id
            {
                let (height, held) = self.height_asking(store, named, asking);
                highest = highest.max(height);
                holds &= held;
            }
            if let Ok(parts) = crate::children::children(store, self, node) {
                stack.extend(parts.into_iter().map(|part| part.term));
            }
        }
        asking.pop();
        let height = highest.saturating_add(1);
        if holds && let Some(cell) = self.heights.get(id.index() as usize) {
            let _ = cell.set(height);
        }
        (height, holds)
    }

    /// What is known about a global, or `None` when there is no such global.
    pub fn global(&self, id: GlobalId) -> Option<&GlobalDecl> {
        self.globals.get(id.index() as usize)
    }

    /// Gives a body to a global that was declared without one. A forward
    /// declaration gets its body this way. Setting it twice is an error and
    /// never a panic.
    ///
    /// # Cost
    ///
    /// One lookup and a write, then [`Signature::forget_binder_classes`] for a
    /// definition, which clears and allocates two vectors with a cell for
    /// each global, and [`Signature::forget_class_formulas`] for any other
    /// global, which forgets the class formulas that read it. So it is linear in the
    /// number of globals on every call, and the elaborator calls it once for
    /// each definition: a file of `n` definitions costs the square of `n` in
    /// these calls.
    ///
    /// # Called by
    ///
    /// `lus_elab::top::define`, `lus_elab::inductive::type_body`.
    pub fn set_global_body(&mut self, id: GlobalId, body: TermId) -> Result<(), CoreError> {
        let decl = self
            .globals
            .get_mut(id.index() as usize)
            .ok_or(CoreError::BadId)?;
        if decl.body.is_some() {
            return Err(CoreError::BodyAlreadySet);
        }
        if id.index() < self.watch.globals {
            self.undo.push(Undo::Global(id, *decl));
        }
        decl.body = Some(body);
        // A field whose type names this global now has the class of the
        // body. A class formula that read a definition without its body was
        // not kept, so for a definition the formulas kept stand, and only
        // what binders read off the class of their types is forgotten.
        if decl.kind == GlobalKind::Def {
            self.forget_binder_classes();
        } else {
            self.forget_class_formulas(ClassFloor::global(id));
        }
        Ok(())
    }

    /// Replaces the body of a global. The checker sets a body once, and
    /// never changes it; a test that asks the kernel about a program with
    /// one body changed does, on a copy of the signature. Every table of the
    /// signature but that body stays exact: the declarations, the builtins,
    /// the ghosts, modules, actions, statics, devices, objective answers and
    /// known names. Only the caches that read a body are emptied.
    ///
    /// # Cost
    ///
    /// One write, then [`Signature::forget_class_formulas`] and
    /// [`Signature::forget_heights`]: linear in the number of globals and type
    /// formers.
    #[cfg(any(test, feature = "testing"))]
    pub fn replace_global_body(&mut self, id: GlobalId, body: TermId) -> Result<(), CoreError> {
        let decl = self
            .globals
            .get_mut(id.index() as usize)
            .ok_or(CoreError::BadId)?;
        decl.body = Some(body);
        self.forget_class_formulas(ClassFloor::global(id));
        self.forget_heights();
        Ok(())
    }

    /// Makes a global with no body a declared value: the name of a cell of
    /// static memory, which a declared type or a forward declaration made a
    /// definition before its value came (`lang.md` 2.2).
    ///
    /// # Cost
    ///
    /// One write, then [`Signature::forget_class_formulas`]: linear in the number of
    /// globals and type formers, on every call.
    ///
    /// # Called by
    ///
    /// `lus_elab::statics::define`.
    pub fn set_global_declared(&mut self, id: GlobalId) -> Result<(), CoreError> {
        let decl = self
            .globals
            .get_mut(id.index() as usize)
            .ok_or(CoreError::BadId)?;
        if decl.body.is_some() {
            return Err(CoreError::BodyAlreadySet);
        }
        if id.index() < self.watch.globals {
            self.undo.push(Undo::Global(id, *decl));
        }
        decl.kind = GlobalKind::Extern;
        self.forget_class_formulas(ClassFloor::global(id));
        Ok(())
    }

    /// Replaces the type of a global. The elaborator does this once, at the
    /// end of a definition, with the type it declared and every metavariable
    /// that the body solved written out: a stored type never holds a solved
    /// meta.
    ///
    /// # Cost
    ///
    /// One write, then [`Signature::forget_class_formulas`]: linear in the number of
    /// globals and type formers, on every call. The elaborator calls it once for
    /// each definition.
    ///
    /// # Called by
    ///
    /// `lus_elab::top::zonk_global_ty`.
    pub fn set_global_ty(&mut self, id: GlobalId, ty: TermId) -> Result<(), CoreError> {
        let decl = self
            .globals
            .get_mut(id.index() as usize)
            .ok_or(CoreError::BadId)?;
        if id.index() < self.watch.globals {
            self.undo.push(Undo::Global(id, *decl));
        }
        decl.ty = ty;
        // A declared former has the class of the sort that ends its type.
        self.forget_class_formulas(ClassFloor::global(id));
        Ok(())
    }

    /// Makes a definition a ghost constant: it was written `0 T`, so it is
    /// erased and has no place in code (`lang.md` 1.2). The elaborator says
    /// so as it declares the global, so a rewind to before the declaration
    /// takes it back with the global.
    ///
    /// # Cost
    ///
    /// One insert into a table: logarithmic in its size.
    ///
    /// # Called by
    ///
    /// `lus_elab::top::define`.
    pub fn set_ghost(&mut self, id: GlobalId) -> Result<(), CoreError> {
        if self.globals.get(id.index() as usize).is_none() {
            return Err(CoreError::BadId);
        }
        self.ghosts.insert(id);
        Ok(())
    }

    /// True when the global is a definition written `0 T`, a ghost constant.
    pub fn is_ghost(&self, id: GlobalId) -> bool {
        self.ghosts.contains(&id)
    }

    /// Says which module the global is defined in. The elaborator says so as
    /// it declares the global, so a rewind takes it back with the global.
    ///
    /// # Cost
    ///
    /// One insert into a table: logarithmic in its size.
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::declare_global`.
    pub fn set_module(&mut self, id: GlobalId, module: u32) -> Result<(), CoreError> {
        if self.globals.get(id.index() as usize).is_none() {
            return Err(CoreError::BadId);
        }
        self.modules.insert(id, module);
        Ok(())
    }

    /// The module the global is defined in, when the run said one.
    pub fn module(&self, id: GlobalId) -> Option<u32> {
        self.modules.get(&id).copied()
    }

    /// Marks a function as one the checker runs, because its result is
    /// written `const U` (`lang.md` 2.15). The elaborator says so as it
    /// declares the global, so a rewind to before the declaration takes it
    /// back with the global.
    ///
    /// # Cost
    ///
    /// One insert into a table: logarithmic in its size.
    ///
    /// # Called by
    ///
    /// `lus_elab::top::mark_checker_function`.
    pub fn set_runs_in_checker(&mut self, id: GlobalId) -> Result<(), CoreError> {
        if self.globals.get(id.index() as usize).is_none() {
            return Err(CoreError::BadId);
        }
        self.checker_runs.insert(id);
        Ok(())
    }

    /// True when the global is a function whose result is `const U`.
    pub fn runs_in_checker(&self, id: GlobalId) -> bool {
        self.checker_runs.contains(&id)
    }

    /// Marks a declared C function as written with `...` after `fixed` of its
    /// binders (`lang.md` 5). The elaborator says so as it declares the
    /// global, so a rewind to before the declaration takes it back with it.
    ///
    /// # Cost
    ///
    /// One insert into a table: logarithmic in its size.
    ///
    /// # Called by
    ///
    /// `lus_elab::top::mark_variadic`.
    pub fn set_variadic(&mut self, id: GlobalId, fixed: u32) -> Result<(), CoreError> {
        if self.globals.get(id.index() as usize).is_none() {
            return Err(CoreError::BadId);
        }
        self.variadic.insert(id, fixed);
        Ok(())
    }

    /// Names the C symbol of a declaration written `= "symbol"`
    /// (`lang.md` 2.2). The elaborator says so once the global is declared,
    /// so a rewind to before the declaration takes it back with it.
    ///
    /// # Cost
    ///
    /// One insert into a table: logarithmic in its size.
    pub fn set_c_symbol(&mut self, id: GlobalId, symbol: Name) -> Result<(), CoreError> {
        if self.globals.get(id.index() as usize).is_none() {
            return Err(CoreError::BadId);
        }
        self.c_symbols.insert(id, symbol);
        Ok(())
    }

    /// The C symbol a declaration names after `=`, or `None` when it names
    /// none and its symbol is its name.
    pub fn c_symbol(&self, id: GlobalId) -> Option<Name> {
        self.c_symbols.get(&id).copied()
    }

    /// How many binders of a declared C function stand before its `...`, or
    /// `None` when it was written with none.
    pub fn variadic(&self, id: GlobalId) -> Option<u32> {
        self.variadic.get(&id).copied()
    }

    /// Makes a declared value a cell of static memory (`lang.md` 2.2). The
    /// elaborator says so as it declares the cell and its access, so a
    /// rewind to before the declaration takes it back with them.
    ///
    /// # Cost
    ///
    /// Two inserts into tables: logarithmic in their size.
    ///
    /// # Called by
    ///
    /// `lus_elab::statics::define`.
    pub fn set_static(&mut self, id: GlobalId, cell: StaticCell) -> Result<(), CoreError> {
        let count = self.globals.len();
        if id.index() as usize >= count || cell.access.index() as usize >= count {
            return Err(CoreError::BadId);
        }
        self.statics.insert(id, cell);
        self.static_accesses.insert(cell.access, id);
        Ok(())
    }

    /// What the cell of static memory `id` was made with. `None` when the
    /// global is no such cell.
    pub fn static_cell(&self, id: GlobalId) -> Option<&StaticCell> {
        self.statics.get(&id)
    }

    /// The cell of static memory that the global `id` is the access to.
    pub fn static_of_access(&self, id: GlobalId) -> Option<GlobalId> {
        self.static_accesses.get(&id).copied()
    }

    /// Every cell of static memory, in the order they were declared.
    pub fn statics(&self) -> impl Iterator<Item = (GlobalId, &StaticCell)> {
        self.statics.iter().map(|(id, cell)| (*id, cell))
    }

    /// Gives a declared value whose type is a `Ref(T)` its `Device`, a
    /// declared value no name of a program reaches (`lang.md` 4.2). The
    /// elaborator says so as it declares the `Device`, so a rewind to before
    /// the declaration takes it back with it.
    ///
    /// # Cost
    ///
    /// Two inserts into tables: logarithmic in their size.
    ///
    /// # Called by
    ///
    /// `lus_elab::devices::declare`.
    pub fn set_device(&mut self, value: GlobalId, device: GlobalId) -> Result<(), CoreError> {
        let count = self.globals.len();
        if value.index() as usize >= count || device.index() as usize >= count {
            return Err(CoreError::BadId);
        }
        self.devices.insert(value, device);
        self.device_values.insert(device, value);
        Ok(())
    }

    /// The `Device` of the declared value `value`. `None` when it has none.
    pub fn device_of(&self, value: GlobalId) -> Option<GlobalId> {
        self.devices.get(&value).copied()
    }

    /// The declared value that the global `device` is the `Device` of.
    pub fn value_of_device(&self, device: GlobalId) -> Option<GlobalId> {
        self.device_values.get(&device).copied()
    }

    /// Every declared value that has a `Device`, with it, in the order the
    /// values were declared.
    pub fn devices(&self) -> impl Iterator<Item = (GlobalId, GlobalId)> {
        self.devices.iter().map(|(value, device)| (*value, *device))
    }

    /// Makes a global an action: a call of it is no term, and evaluation
    /// never unfolds it (rule 6 of `lang.md` 1.3). Whoever works out the
    /// table of actions says so here, since evaluation reads the signature
    /// and no table of a pass. A rewind to before the declaration takes it
    /// back with the global.
    ///
    /// # Cost
    ///
    /// One write; the table grows to the global, so linear in the gap the first time
    /// it reaches a new global and constant after.
    ///
    /// # Called by
    ///
    /// [`crate::check::action::fill_actions`], `lus_elab::ctx::Ctx::declare_global`.
    pub fn set_action(&mut self, id: GlobalId) -> Result<(), CoreError> {
        let at = id.index() as usize;
        if self.globals.get(at).is_none() {
            return Err(CoreError::BadId);
        }
        if self.actions.len() <= at {
            self.actions.resize(at.saturating_add(1), false);
        }
        self.actions[at] = true;
        Ok(())
    }

    /// Takes the global `id` out of the table of actions.
    pub fn unset_action(&mut self, id: GlobalId) {
        if let Some(slot) = self.actions.get_mut(id.index() as usize) {
            *slot = false;
        }
    }

    /// Says how a global is compiled, from the attributes of its definition
    /// (`lang.md` 2.2). The attributes are fixed by the source, so setting
    /// them again gives the same value and a rewind need not put back an
    /// older one; a rewind to before the declaration takes it back with the
    /// global.
    ///
    /// # Cost
    ///
    /// One write: constant time.
    ///
    /// # Called by
    ///
    /// `lus_elab::top::item_statement`.
    pub fn set_compile(&mut self, id: GlobalId, compile: Compile) -> Result<(), CoreError> {
        let slot = self
            .compiles
            .get_mut(id.index() as usize)
            .ok_or(CoreError::BadId)?;
        *slot = compile;
        Ok(())
    }

    /// How a global is compiled. A global no attribute was written on, and
    /// an id the signature does not hold, gives the default.
    ///
    /// # Cost
    ///
    /// Constant time: one index.
    pub fn compile(&self, id: GlobalId) -> Compile {
        self.compiles
            .get(id.index() as usize)
            .copied()
            .unwrap_or_default()
    }

    /// Says whether a declared type of the library is objective, where its
    /// class alone does not say it (`lang.md` 3.8).
    pub fn set_objective(&mut self, id: GlobalId, objective: bool) {
        self.objective.insert(id, objective);
    }

    /// Whether a declared type is objective, when the library says it by
    /// name.
    pub fn objective_by_name(&self, id: GlobalId) -> Option<bool> {
        self.objective.get(&id).copied()
    }

    /// True when the global is an action.
    ///
    /// # Cost
    ///
    /// Constant time: one index.
    pub fn is_action(&self, id: GlobalId) -> bool {
        let answer = self
            .actions
            .get(id.index() as usize)
            .copied()
            .unwrap_or(false);
        crate::watch::action(id, answer);
        answer
    }

    /// True when the signature holds an action. With none, every call of a
    /// definition whose arguments are closed is a term.
    ///
    /// # Cost
    ///
    /// Scans the whole table of actions: linear in the number of globals, on every
    /// call.
    pub fn has_actions(&self) -> bool {
        crate::watch::any_action(&self.actions);
        self.actions.contains(&true)
    }

    /// Which binders of a global may hold a code address, when a call asked
    /// since the last change to the declarations.
    ///
    /// # Cost
    ///
    /// Constant time: one index and a read of the cell. It gives the slice and copies
    /// nothing.
    ///
    /// # Called by
    ///
    /// `crate::eval::code_given_by`.
    pub fn code_binders(&self, id: GlobalId) -> Option<&[bool]> {
        Some(
            self.code_binders
                .get(id.index() as usize)?
                .get()?
                .as_slice(),
        )
    }

    /// Keeps which binders of a global may hold a code address. It takes a
    /// shared borrow, as [`Signature::keep_class_formula`] does.
    pub fn keep_code_binders(&self, id: GlobalId, binders: Vec<bool>) {
        if let Some(cell) = self.code_binders.get(id.index() as usize) {
            let _ = cell.set(binders);
        }
    }

    /// Which binders of a global hold their argument at `0`, when a call
    /// asked since the last change to the declarations.
    ///
    /// # Cost
    ///
    /// Constant time: one index and a read of the cell. It gives the slice and copies
    /// nothing.
    ///
    /// # Called by
    ///
    /// [`crate::check::action::erased_part`].
    pub fn erased_binders(&self, id: GlobalId) -> Option<&[bool]> {
        Some(
            self.erased_binders
                .get(id.index() as usize)?
                .get()?
                .as_slice(),
        )
    }

    /// Keeps which binders of a global hold their argument at `0`, as
    /// [`Signature::keep_code_binders`] keeps the others.
    pub fn keep_erased_binders(&self, id: GlobalId, binders: Vec<bool>) {
        if let Some(cell) = self.erased_binders.get(id.index() as usize) {
            let _ = cell.set(binders);
        }
    }

    /// How many globals the signature holds.
    pub fn global_count(&self) -> u32 {
        count(self.globals.len())
    }

    // ---- type formers ------------------------------------------------------

    /// Adds a type former. Its list of constructors starts empty, and
    /// `add_ctor` fills it in declaration order.
    ///
    /// # Cost
    ///
    /// One push, then [`Signature::forget_class_formulas`]: linear in the number of
    /// globals and type formers, on every call.
    ///
    /// # Called by
    ///
    /// `lus_elab::inductive::declare`.
    pub fn add_type_con(&mut self, mut decl: TypeConDecl) -> TypeConId {
        decl.ctors.clear();
        let id = TypeConId::new(count(self.type_cons.len()));
        self.type_cons.push(decl);
        self.forget_class_formulas(ClassFloor::type_con(id));
        id
    }

    /// What is known about a type former.
    pub fn type_con(&self, id: TypeConId) -> Option<&TypeConDecl> {
        self.type_cons.get(id.index() as usize)
    }

    /// Replaces the parameters and the indices of a type former. The
    /// elaborator does this once, at the end of a `type` definition, with every
    /// metavariable that the definition solved written out: a stored telescope
    /// never holds a solved meta. Nothing else of the declaration changes.
    ///
    /// The signature holds no store, so it cannot count the binders of a
    /// telescope: giving telescopes of the same lengths as the ones that are
    /// there is the caller's duty. `zonk_telescope` gives one binder for one
    /// binder, and `zonk_type_con` checks the lengths before it calls this.
    ///
    /// # Cost
    ///
    /// One lookup, a clone of the declaration when it is older than the last mark,
    /// then [`Signature::forget_class_formulas`]: linear in the number of globals and
    /// type formers.
    ///
    /// # Called by
    ///
    /// [`crate::zonk::zonk_type_con`].
    pub fn set_type_con_telescopes(
        &mut self,
        id: TypeConId,
        params: TelescopeId,
        indices: TelescopeId,
    ) -> Result<(), CoreError> {
        let decl = self
            .type_cons
            .get_mut(id.index() as usize)
            .ok_or(CoreError::BadId)?;
        if id.index() < self.watch.type_cons {
            self.undo.push(Undo::TypeCon(id, decl.clone()));
        }
        decl.params = params;
        decl.indices = indices;
        self.forget_class_formulas(ClassFloor::type_con(id));
        Ok(())
    }

    /// Gives a type former the width in bytes of its tag that `#[tagged(W)]`
    /// fixes (`lang.md` 2.2, 5). The elaborator does this once its
    /// constructors are in, before anything reads its layout.
    ///
    /// # Cost
    ///
    /// One lookup, and a clone of the declaration when it is older than the
    /// last mark.
    ///
    /// # Called by
    ///
    /// `lus_elab::inductive::type_body`.
    pub fn set_type_con_tagged(&mut self, id: TypeConId, width: u32) -> Result<(), CoreError> {
        let decl = self
            .type_cons
            .get_mut(id.index() as usize)
            .ok_or(CoreError::BadId)?;
        if id.index() < self.watch.type_cons {
            self.undo.push(Undo::TypeCon(id, decl.clone()));
        }
        decl.tagged = Some(width);
        Ok(())
    }

    /// How many type formers the signature holds.
    pub fn type_con_count(&self) -> u32 {
        count(self.type_cons.len())
    }

    // ---- constructors ------------------------------------------------------

    /// Adds a constructor to the type it names and gives it the next number in
    /// that type. A type the signature does not hold is an error.
    ///
    /// # Cost
    ///
    /// One clone of the owner's declaration when it is older than the last mark, two
    /// pushes, then [`Signature::forget_class_formulas`]: linear in the number of
    /// globals and type formers, once for each constructor, so a type of `k`
    /// constructors costs `k` times that.
    ///
    /// # Called by
    ///
    /// `lus_elab::inductive::add_constructors`.
    pub fn add_ctor(&mut self, mut decl: CtorDecl) -> Result<CtorId, CoreError> {
        let owner = self
            .type_cons
            .get_mut(decl.type_con.index() as usize)
            .ok_or(CoreError::BadId)?;
        if decl.type_con.index() < self.watch.type_cons {
            self.undo.push(Undo::TypeCon(decl.type_con, owner.clone()));
        }
        decl.number = count(owner.ctors.len());
        let id = CtorId::new(count(self.ctors.len()));
        owner.ctors.push(id);
        self.ctors.push(decl);
        self.forget_class_formulas(ClassFloor::type_con(decl.type_con));
        Ok(id)
    }

    /// What is known about a constructor.
    pub fn ctor(&self, id: CtorId) -> Option<&CtorDecl> {
        self.ctors.get(id.index() as usize)
    }

    /// Replaces the fields and the result indices of a constructor, for the
    /// same reason and under the same duty as `set_type_con_telescopes`: the
    /// caller gives a telescope of the same length, and the type this
    /// constructor belongs to, its name and its number stay as they were.
    ///
    /// # Cost
    ///
    /// One lookup and a write, then [`Signature::forget_class_formulas`]: linear in
    /// the number of globals and type formers.
    ///
    /// # Called by
    ///
    /// [`crate::zonk::zonk_type_con`].
    pub fn set_ctor_telescopes(
        &mut self,
        id: CtorId,
        fields: TelescopeId,
        result_indices: Range<TermId>,
    ) -> Result<(), CoreError> {
        let decl = self
            .ctors
            .get_mut(id.index() as usize)
            .ok_or(CoreError::BadId)?;
        if id.index() < self.watch.ctors {
            self.undo.push(Undo::Ctor(id, *decl));
        }
        decl.fields = fields;
        decl.result_indices = result_indices;
        let owner = decl.type_con;
        self.forget_class_formulas(ClassFloor::type_con(owner));
        Ok(())
    }

    /// Says where a constructor is visible (`lang.md` 2.9).
    ///
    /// # Cost
    ///
    /// One lookup and a write. It leaves the caches as they are.
    pub fn set_ctor_visible(&mut self, id: CtorId, visible: Visible) -> Result<(), CoreError> {
        let decl = self
            .ctors
            .get_mut(id.index() as usize)
            .ok_or(CoreError::BadId)?;
        if id.index() < self.watch.ctors {
            self.undo.push(Undo::Ctor(id, *decl));
        }
        decl.visible = visible;
        Ok(())
    }

    /// How many constructors the signature holds, over every type.
    pub fn ctor_count(&self) -> u32 {
        count(self.ctors.len())
    }

    // ---- class formulas ----------------------------------------------------

    /// How many times the class formulas were forgotten: what a class reads
    /// of the signature is as it was while this stays the same.
    ///
    /// # Cost
    ///
    /// Constant.
    ///
    /// # Called by
    ///
    /// `crate::class::summarize`.
    pub fn class_epoch(&self) -> u64 {
        self.class_epoch
    }

    /// Whether a class read when [`Signature::class_epoch`] was `epoch`,
    /// with `globals` globals and `type_cons` type formers declared, still
    /// reads the same: every change since touched only globals and formers
    /// declared after it. A global or a former that did not exist then was
    /// not read. A read older than the last [`CHANGES_KEPT`] changes does
    /// not stand.
    ///
    /// # Cost
    ///
    /// Constant: one look at the floor of the first change after `epoch`.
    ///
    /// # Called by
    ///
    /// `crate::class::Summaries::get`.
    pub fn class_stands(&self, epoch: u64, globals: u32, type_cons: u32) -> bool {
        if epoch == self.class_epoch {
            return true;
        }
        let Some((first, _)) = self.class_changes.front() else {
            return false;
        };
        let after = epoch
            .checked_add(1)
            .and_then(|next| next.checked_sub(*first))
            .and_then(|at| usize::try_from(at).ok());
        after
            .and_then(|at| self.class_changes.get(at))
            .is_some_and(|(_, floor)| floor.globals >= globals && floor.type_cons >= type_cons)
    }

    /// The class formula of a type former, when one was computed since the
    /// last change to what it reads.
    pub fn class_formula(&self, id: TypeConId) -> Option<&ClassFormula> {
        Some(&self.formulas.get(id.index() as usize)?.get()?.formula)
    }

    /// Keeps the class formula of a type former. It takes a shared borrow, so
    /// that a class can be asked for where evaluation only reads; a formula
    /// that is already there stays.
    pub fn keep_class_formula(&self, id: TypeConId, formula: ClassFormula) {
        self.keep_formula(&self.formulas, id, formula);
    }

    /// The class formula of a type former as a value held `tracked` reads
    /// it, when one was computed since the last change to what it reads.
    pub fn held_formula(&self, id: TypeConId) -> Option<&ClassFormula> {
        Some(&self.held_formulas.get(id.index() as usize)?.get()?.formula)
    }

    /// Keeps the class formula of a type former as a value held `tracked`
    /// reads it, as [`Signature::keep_class_formula`] keeps the other.
    pub fn keep_held_formula(&self, id: TypeConId, formula: ClassFormula) {
        self.keep_formula(&self.held_formulas, id, formula);
    }

    /// The class formula of a type former with only what is known counted,
    /// when one was computed since the last change to what it reads.
    pub fn known_formula(&self, id: TypeConId) -> Option<&ClassFormula> {
        Some(&self.known_formulas.get(id.index() as usize)?.get()?.formula)
    }

    /// Keeps the class formula of a type former with only what is known
    /// counted, as [`Signature::keep_class_formula`] keeps the other.
    pub fn keep_known_formula(&self, id: TypeConId, formula: ClassFormula) {
        self.keep_formula(&self.known_formulas, id, formula);
    }

    /// Keeps a formula in `table`, with what the signature declares now.
    fn keep_formula(&self, table: &[OnceLock<KeptFormula>], id: TypeConId, formula: ClassFormula) {
        if let Some(cell) = table.get(id.index() as usize) {
            let _ = cell.set(KeptFormula {
                formula,
                globals: self.global_count(),
                type_cons: self.type_con_count(),
                epoch: self.class_epoch,
                checked: AtomicU64::new(self.class_epoch),
            });
        }
    }

    /// Whether the formula kept for `id`, as a value held `tracked` reads
    /// the fields when `held` is and with only what is known counted when
    /// `known` is, outlived a change of the signature and was not computed
    /// again since: a build with debug assertions computes it again then
    /// and compares. It notes that it is.
    ///
    /// # Cost
    ///
    /// Constant.
    ///
    /// # Called by
    ///
    /// `crate::class::kept_formula_holds`.
    pub fn formula_to_check(&self, id: TypeConId, held: bool, known: bool) -> bool {
        let table = match (held, known) {
            (true, _) => &self.held_formulas,
            (false, false) => &self.formulas,
            (false, true) => &self.known_formulas,
        };
        let Some(kept) = table.get(id.index() as usize).and_then(OnceLock::get) else {
            return false;
        };
        kept.epoch != self.class_epoch
            && kept.checked.swap(self.class_epoch, Ordering::Relaxed) != self.class_epoch
    }

    /// Forgets every class formula computed while something `floor` says
    /// the change touched was declared, and counts the change.
    fn forget_class_formulas(&mut self, floor: ClassFloor) {
        self.class_epoch = self.class_epoch.saturating_add(1);
        // Each entry holds the lowest floor of its change and of every later
        // one, so an entry this floor does not lower has every older entry
        // at or below it too.
        for (_, held) in self.class_changes.iter_mut().rev() {
            let both = held.lowest(floor);
            if both == *held {
                break;
            }
            *held = both;
        }
        if self.class_changes.len() >= CHANGES_KEPT {
            self.class_changes.pop_front();
        }
        self.class_changes.push_back((self.class_epoch, floor));
        // A formula computed before what the change touched was declared
        // read none of it.
        let type_cons = self.type_cons.len();
        for table in [
            &mut self.formulas,
            &mut self.held_formulas,
            &mut self.known_formulas,
        ] {
            for cell in table.iter_mut() {
                if cell.get().is_some_and(|kept| {
                    kept.globals > floor.globals || kept.type_cons > floor.type_cons
                }) {
                    cell.take();
                }
            }
            table.resize_with(type_cons, OnceLock::new);
        }
        self.forget_binder_classes();
    }

    /// Empties what is read off the class of the type of each binder of a
    /// global, one cell for each global.
    fn forget_binder_classes(&mut self) {
        // Whether a binder holds a code address is read off the class of
        // its type.
        self.code_binders.clear();
        self.code_binders
            .resize_with(self.globals.len(), OnceLock::new);
        // So is whether a binder holds its argument at `0`.
        self.erased_binders.clear();
        self.erased_binders
            .resize_with(self.globals.len(), OnceLock::new);
    }

    /// Empties every cached height, one cell for each global.
    fn forget_heights(&mut self) {
        self.heights.clear();
        self.heights.resize_with(self.globals.len(), OnceLock::new);
    }

    // ---- builtins ----------------------------------------------------------

    /// The names the checker treats specially.
    pub fn builtins(&self) -> &Builtins {
        &self.builtins
    }

    /// Writes each term, telescope, list and decided hole of the signature
    /// that stands past the mark of `tail` again from that mark: the store
    /// went back to the mark, and what a definition made that nothing reads
    /// is gone (`TermStore::cut_back`).
    ///
    /// # Cost
    ///
    /// One look at each global, cell, type, constructor and equation of the
    /// signature, and one copy of what each reaches past the mark.
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::compact_definition`.
    pub fn relocate(
        &mut self,
        store: &mut crate::store::TermStore,
        tail: &mut crate::store::Tail,
    ) -> Result<(), CoreError> {
        for decl in &mut self.globals {
            decl.ty = tail.term(store, decl.ty)?;
            if let Some(body) = decl.body {
                decl.body = Some(tail.term(store, body)?);
            }
        }
        for cell in self.statics.values_mut() {
            cell.ty = tail.term(store, cell.ty)?;
            cell.value = tail.term(store, cell.value)?;
        }
        for decl in &mut self.type_cons {
            decl.params = tail.telescope(store, decl.params)?;
            decl.indices = tail.telescope(store, decl.indices)?;
        }
        for decl in &mut self.ctors {
            decl.fields = tail.telescope(store, decl.fields)?;
            decl.result_indices = tail.list(store, decl.result_indices, 0)?;
        }
        let equations = &mut self.builtins.equations;
        for decided in [
            &mut equations.lt_yes,
            &mut equations.lt_no,
            &mut equations.eq_no,
        ]
        .into_iter()
        .chain(equations.misses.iter_mut())
        {
            if let Some(id) = *decided {
                *decided = Some(tail.decided(store, id)?);
            }
        }
        Ok(())
    }

    /// Says what the library declared for a name of the table, as
    /// [`Builtins::set`] does. A class read before what the name stands for
    /// was declared stands, a formula or a summary: it read nothing the name
    /// changes, since a rule the checker has for the name is about what it
    /// stands for. Every other one is forgotten, as
    /// [`Signature::builtins_mut`] forgets every one.
    ///
    /// # Cost
    ///
    /// One write, then [`Signature::forget_class_formulas`]: linear in the
    /// number of globals and type formers.
    ///
    /// # Called by
    ///
    /// `lus_elab::top::note_known`.
    pub fn set_builtin(&mut self, known: Known, found: Found) {
        let floor = match found {
            Found::Global(id) => ClassFloor::global(id),
            Found::Type(id) => ClassFloor::type_con(id),
            Found::Ctor(id) => match self.ctor(id) {
                Some(decl) => ClassFloor::type_con(decl.type_con),
                None => ClassFloor::ALL,
            },
        };
        self.builtins.set(known, found);
        self.forget_class_formulas(floor);
    }

    /// The names the checker treats specially, to set them as the prelude and
    /// `machine.lus` are read. It empties every class formula: `Str`
    /// decides a class.
    ///
    /// # Cost
    ///
    /// [`Signature::forget_class_formulas`] on every call, even if the caller
    /// changes nothing: linear in the number of globals and type formers.
    ///
    /// # Called by
    ///
    /// `lus_elab::top::note_known`, `lus_elab::top::declare_first_root`.
    pub fn builtins_mut(&mut self) -> &mut Builtins {
        self.forget_class_formulas(ClassFloor::ALL);
        &mut self.builtins
    }

    // ---- going back --------------------------------------------------------

    /// The point the signature stands at now, for [`Signature::rewind`]. From
    /// here on a change to an entry that is already there is written down, so
    /// that the rewind can put back what it was.
    ///
    /// # Cost
    ///
    /// Copies the table of builtins, one slot for each name of [`Known`], and reads
    /// a few lengths. Nothing else is copied and no table is walked.
    ///
    /// # Called by
    ///
    /// [`crate::eval::Cx::mark_signature`].
    pub fn mark(&mut self) -> SignatureMark {
        let mark = SignatureMark {
            globals: self.globals.len(),
            type_cons: self.type_cons.len(),
            ctors: self.ctors.len(),
            builtins: self.builtins,
            undo: self.undo.len(),
        };
        self.watch = Watch {
            globals: self.watch.globals.max(count(mark.globals)),
            type_cons: self.watch.type_cons.max(count(mark.type_cons)),
            ctors: self.watch.ctors.max(count(mark.ctors)),
        };
        mark
    }

    /// Whether an entry was added or changed since `mark`, or a builtin set.
    ///
    /// # Cost
    ///
    /// Reads a few lengths and compares the table of builtins.
    ///
    /// # Called by
    ///
    /// [`crate::eval::Cx::rewind_signature`].
    pub fn changed_since(&self, mark: &SignatureMark) -> bool {
        self.undo.len() != mark.undo
            || self.globals.len() != mark.globals
            || self.type_cons.len() != mark.type_cons
            || self.ctors.len() != mark.ctors
            || self.builtins != mark.builtins
    }

    /// Takes back every entry added since `mark` and every change to an older
    /// one, the newest first, and the builtins as they were. Every class
    /// formula is computed again, as after any change.
    ///
    /// # Cost
    ///
    /// Pops one entry of `undo` for each change since `mark`. Then it runs `retain`
    /// over every table keyed by global, a walk of the whole table even when nothing
    /// was added, and calls [`Signature::forget_class_formulas`], which walks the
    /// formulas of every type former and allocates two vectors with a cell for each
    /// global. A rewind therefore
    /// costs the size of the signature, not what was added since the mark, and it
    /// costs that on every call; the elaborator takes one at each backtrack. The
    /// heights are cut back, or all emptied if a body was put back.
    ///
    /// # Invariants
    ///
    /// Afterwards every cache is empty and every class formula is computed again on
    /// the next use.
    ///
    /// # Called by
    ///
    /// [`crate::eval::Cx::rewind_signature`].
    pub fn rewind(&mut self, mark: SignatureMark) {
        let mut bodies_changed = false;
        while self.undo.len() > mark.undo {
            let Some(undo) = self.undo.pop() else {
                break;
            };
            match undo {
                Undo::Global(id, decl) => {
                    if let Some(slot) = self.globals.get_mut(id.index() as usize) {
                        bodies_changed |= (slot.body, slot.unfold) != (decl.body, decl.unfold);
                        *slot = decl;
                    }
                }
                Undo::TypeCon(id, decl) => {
                    if let Some(slot) = self.type_cons.get_mut(id.index() as usize) {
                        *slot = decl;
                    }
                }
                Undo::Ctor(id, decl) => {
                    if let Some(slot) = self.ctors.get_mut(id.index() as usize) {
                        *slot = decl;
                    }
                }
            }
        }
        self.globals.truncate(mark.globals);
        self.ghosts
            .retain(|id| (id.index() as usize) < mark.globals);
        self.modules
            .retain(|id, _| (id.index() as usize) < mark.globals);
        self.checker_runs
            .retain(|id| (id.index() as usize) < mark.globals);
        self.variadic
            .retain(|id, _| (id.index() as usize) < mark.globals);
        self.c_symbols
            .retain(|id, _| (id.index() as usize) < mark.globals);
        self.actions.truncate(mark.globals);
        self.compiles.truncate(mark.globals);
        self.objective
            .retain(|id, _| (id.index() as usize) < mark.globals);
        self.statics
            .retain(|id, cell| id.index().max(cell.access.index()) < count(mark.globals));
        self.static_accesses
            .retain(|access, id| id.index().max(access.index()) < count(mark.globals));
        self.devices
            .retain(|value, device| value.index().max(device.index()) < count(mark.globals));
        self.device_values
            .retain(|device, value| value.index().max(device.index()) < count(mark.globals));
        self.type_cons.truncate(mark.type_cons);
        self.ctors.truncate(mark.ctors);
        self.builtins = mark.builtins;
        self.forget_class_formulas(ClassFloor::ALL);
        // A global that stays has a body that names only globals that stay,
        // so its height holds unless a body was put back.
        match bodies_changed {
            true => self.forget_heights(),
            false => self.heights.truncate(mark.globals),
        }
    }

    // ---- prefixes ----------------------------------------------------------

    /// True when `earlier` is a prefix of this signature: each of its
    /// entries stands here as it was, and each entry added since is about a
    /// global, a type former or a constructor `earlier` does not hold. A name
    /// of the library that `earlier` left unset may be set since, to
    /// something new: no term of `earlier` can mention it. What is computed
    /// on demand and kept is not compared.
    ///
    /// # Cost
    ///
    /// Compares the whole of `earlier` with this signature: the builtins, the
    /// vectors of globals, formers and constructors by equality, every global for
    /// `is_action`, and each table keyed by global. It is linear in the size of the
    /// signature, on every call. It reads no cache.
    ///
    /// # Called by
    ///
    /// `lus_cli::pipeline::Copy::module`, `lus_cli::pipeline::Copy::end`: once for
    /// each piece.
    pub fn extends(&self, earlier: &Signature) -> bool {
        self.extends_up_to(earlier, earlier.globals.len())
    }

    /// [`Signature::extends`], where only the first `globals` globals of
    /// `earlier` have to stand as they were: one past them may have been
    /// given its body, its type or its flags since, as a global declared
    /// ahead of its definition is, so long as no term of those first ones
    /// mentions it.
    ///
    /// # Cost
    ///
    /// As [`Signature::extends`].
    ///
    /// # Called by
    ///
    /// [`Signature::extends`], `lus_cli::pipeline::Copy::module`.
    pub fn extends_up_to(&self, earlier: &Signature, globals: usize) -> bool {
        let globals = globals.min(earlier.globals.len());
        let old_global = |id: &GlobalId| (id.index() as usize) < globals;
        let new = |found: Found| match found {
            Found::Global(id) => !old_global(&id),
            Found::Type(id) => id.index() as usize >= earlier.type_cons.len(),
            Found::Ctor(id) => id.index() as usize >= earlier.ctors.len(),
        };
        let (mine, theirs) = (&self.builtins, &earlier.builtins);
        let builtins = mine
            .found
            .iter()
            .zip(theirs.found.iter())
            .all(|(now, was)| set_since(*now, *was, new))
            && set_since(mine.first_root, theirs.first_root, |id| !old_global(&id))
            && set_since(mine.first_blocking, theirs.first_blocking, |id| {
                !old_global(&id)
            })
            && mine.some_value == theirs.some_value
            && equations_extend(&mine.equations, &theirs.equations);
        builtins
            && self.globals.get(..globals) == earlier.globals.get(..globals)
            && {
                let compiles = globals.min(earlier.compiles.len());
                self.compiles.get(..compiles) == earlier.compiles.get(..compiles)
            }
            && self.type_cons.get(..earlier.type_cons.len()) == Some(earlier.type_cons.as_slice())
            && self.ctors.get(..earlier.ctors.len()) == Some(earlier.ctors.as_slice())
            && (0..globals).all(|at| {
                let id = GlobalId::new(count(at));
                self.is_action(id) == earlier.is_action(id)
            })
            && same_below(&self.ghosts, &earlier.ghosts, old_global)
            && same_below(&self.checker_runs, &earlier.checker_runs, old_global)
            && same_keys_below(&self.variadic, &earlier.variadic, old_global)
            && same_keys_below(&self.c_symbols, &earlier.c_symbols, old_global)
            && same_keys_below(&self.modules, &earlier.modules, old_global)
            && same_keys_below(&self.statics, &earlier.statics, old_global)
            && same_keys_below(&self.static_accesses, &earlier.static_accesses, old_global)
            && same_keys_below(&self.devices, &earlier.devices, old_global)
            && same_keys_below(&self.device_values, &earlier.device_values, old_global)
            && same_keys_below(&self.objective, &earlier.objective, old_global)
    }
}

/// True when an entry that was set stands as it was, and one set since is
/// `new`.
fn set_since<T: PartialEq + Copy>(now: Option<T>, was: Option<T>, new: impl Fn(T) -> bool) -> bool {
    match (now, was) {
        (now, Some(_)) => now == was,
        (Some(found), None) => new(found),
        (None, None) => true,
    }
}

/// True when every proof `earlier` held is held here as it was.
fn equations_extend(now: &Equations, earlier: &Equations) -> bool {
    let kept = |now: Option<DecidedId>, was: Option<DecidedId>| was.is_none() || now == was;
    kept(now.lt_yes, earlier.lt_yes)
        && kept(now.lt_no, earlier.lt_no)
        && kept(now.eq_no, earlier.eq_no)
        && now
            .misses
            .iter()
            .zip(earlier.misses.iter())
            .all(|(now, was)| kept(*now, *was))
}

/// True when the two sets hold the same of the ids `old` says are old.
fn same_below(
    now: &BTreeSet<GlobalId>,
    earlier: &BTreeSet<GlobalId>,
    old: impl Fn(&GlobalId) -> bool,
) -> bool {
    now.iter()
        .filter(|id| old(id))
        .eq(earlier.iter().filter(|id| old(id)))
}

/// True when the two tables hold the same entries under the keys `old` says
/// are old.
fn same_keys_below<V: PartialEq>(
    now: &BTreeMap<GlobalId, V>,
    earlier: &BTreeMap<GlobalId, V>,
    old: impl Fn(&GlobalId) -> bool,
) -> bool {
    now.iter()
        .filter(|(id, _)| old(id))
        .eq(earlier.iter().filter(|(id, _)| old(id)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ids::Origin;
    use crate::store::TermStore;
    use crate::term::{SortClass, Term};

    fn a_term(store: &mut TermStore) -> TermId {
        store.add(Term::Sort(LevelId::new(0), SortClass::Any), Origin::CHECKER)
    }

    fn a_type(signature: &mut Signature, store: &mut TermStore, name: u32) -> TypeConId {
        let empty = store.add_telescope(&[]);
        signature.add_type_con(TypeConDecl {
            name: Name(name),
            params: empty,
            indices: empty,
            level: LevelId::new(0),
            class: None,
            ctors: Vec::new(),
            tagged: None,
        })
    }

    fn a_ctor(type_con: TypeConId, store: &mut TermStore, name: u32) -> CtorDecl {
        CtorDecl {
            name: Name(name),
            type_con,
            fields: store.add_telescope(&[]),
            result_indices: Range::empty(),
            // A wrong number on purpose: `add_ctor` sets the right one.
            number: 99,
            visible: Visible::Everywhere,
        }
    }

    #[test]
    fn setting_a_body_twice_is_an_error_and_not_a_panic() {
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        let ty = a_term(&mut store);
        let body = a_term(&mut store);
        let other = a_term(&mut store);
        let id = signature.add_global(GlobalDecl {
            name: Name(1),
            ty,
            body: None,
            unfold: Unfold::Transparent,
            kind: GlobalKind::Def,
        });
        assert_eq!(signature.set_global_body(id, body), Ok(()));
        assert_eq!(
            signature.set_global_body(id, other),
            Err(CoreError::BodyAlreadySet)
        );
        // The first body stays.
        assert_eq!(signature.global(id).and_then(|d| d.body), Some(body));
    }

    #[test]
    fn a_rewind_takes_back_what_was_declared_and_changed_since_the_mark() {
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        let ty = a_term(&mut store);
        let body = a_term(&mut store);
        let older = signature.add_global(GlobalDecl {
            name: Name(1),
            ty,
            body: None,
            unfold: Unfold::Transparent,
            kind: GlobalKind::Def,
        });
        let nat = a_type(&mut signature, &mut store, 2);
        let zero = signature.add_ctor(a_ctor(nat, &mut store, 3)).ok();
        let mark = signature.mark();
        assert_eq!(signature.set_global_body(older, body), Ok(()));
        assert_eq!(signature.set_global_ty(older, body), Ok(()));
        let _ = signature.add_ctor(a_ctor(nat, &mut store, 4));
        let _ = a_type(&mut signature, &mut store, 5);
        signature
            .builtins_mut()
            .set(Known::PreludeNat, Found::Type(nat));
        signature.rewind(mark);
        let decl = signature.global(older);
        assert_eq!(decl.map(|d| (d.ty, d.body)), Some((ty, None)));
        assert_eq!(
            signature.type_con(nat).map(|d| d.ctors.clone()),
            Some(zero.into_iter().collect())
        );
        assert_eq!(signature.type_con_count(), 1);
        assert_eq!(signature.ctor_count(), 1);
        assert_eq!(signature.global_count(), 1);
        assert_eq!(signature.builtins().type_con(Known::PreludeNat), None);
        // The body can be given again, as if nothing had happened.
        assert_eq!(signature.set_global_body(older, body), Ok(()));
    }

    #[test]
    fn a_body_for_a_global_that_is_not_there_is_an_error() {
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        let body = a_term(&mut store);
        assert_eq!(
            signature.set_global_body(GlobalId::new(0), body),
            Err(CoreError::BadId)
        );
    }

    #[test]
    fn a_type_former_collects_its_constructors_in_order() {
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        let nat = a_type(&mut signature, &mut store, 1);
        let zero = signature.add_ctor(a_ctor(nat, &mut store, 2)).ok();
        let succ = signature.add_ctor(a_ctor(nat, &mut store, 3)).ok();
        assert!(zero.is_some() && succ.is_some());
        let both: Vec<CtorId> = zero.into_iter().chain(succ).collect();
        assert_eq!(signature.type_con(nat).map(|d| d.ctors.clone()), Some(both));
        let number = |id: Option<CtorId>| id.and_then(|id| signature.ctor(id)).map(|c| c.number);
        assert_eq!(number(zero), Some(0));
        assert_eq!(number(succ), Some(1));
        assert_eq!(signature.ctor_count(), 2);
        assert_eq!(signature.type_con_count(), 1);
    }

    #[test]
    fn two_types_keep_their_own_constructors() {
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        let first = a_type(&mut signature, &mut store, 1);
        let second = a_type(&mut signature, &mut store, 2);
        let a = signature.add_ctor(a_ctor(first, &mut store, 3));
        let b = signature.add_ctor(a_ctor(second, &mut store, 4));
        assert_eq!(signature.type_con(first).map(|d| d.ctors.len()), Some(1));
        assert_eq!(signature.type_con(second).map(|d| d.ctors.len()), Some(1));
        // Each one is the first of its own type.
        assert_eq!(
            a.ok().and_then(|id| signature.ctor(id)).map(|c| c.number),
            Some(0)
        );
        assert_eq!(
            b.ok().and_then(|id| signature.ctor(id)).map(|c| c.number),
            Some(0)
        );
    }

    #[test]
    fn a_constructor_of_a_type_that_is_not_there_is_an_error() {
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        let decl = a_ctor(TypeConId::new(0), &mut store, 1);
        assert_eq!(signature.add_ctor(decl), Err(CoreError::BadId));
    }

    #[test]
    fn telescopes_for_a_declaration_that_is_not_there_are_an_error() {
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        let empty = store.add_telescope(&[]);
        assert_eq!(
            signature.set_type_con_telescopes(TypeConId::new(0), empty, empty),
            Err(CoreError::BadId)
        );
        assert_eq!(
            signature.set_ctor_telescopes(CtorId::new(0), empty, Range::empty()),
            Err(CoreError::BadId)
        );
    }

    #[test]
    fn a_class_formula_is_kept_until_a_former_changes() {
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        let nat = a_type(&mut signature, &mut store, 1);
        assert_eq!(signature.class_formula(nat), None);
        signature.keep_class_formula(nat, ClassFormula::Constant(Class::Many));
        assert_eq!(
            signature.class_formula(nat),
            Some(&ClassFormula::Constant(Class::Many))
        );
        // A formula that is there stays when another one is offered.
        signature.keep_class_formula(nat, ClassFormula::Constant(Class::One));
        assert_eq!(
            signature.class_formula(nat),
            Some(&ClassFormula::Constant(Class::Many))
        );
        // A new constructor may add a field of another class.
        let _ = signature.add_ctor(a_ctor(nat, &mut store, 2));
        assert_eq!(signature.class_formula(nat), None);
        // A former the signature does not hold keeps nothing.
        signature.keep_class_formula(TypeConId::new(7), ClassFormula::Constant(Class::Zero));
        assert_eq!(signature.class_formula(TypeConId::new(7)), None);
    }

    #[test]
    fn a_new_former_keeps_every_formula_computed_before_it() {
        // A formula is over the classes of the arguments: a former declared
        // later is read only at an instance, never by the formula itself.
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        let first = a_type(&mut signature, &mut store, 1);
        signature.keep_class_formula(first, ClassFormula::Constant(Class::Zero));
        let second = a_type(&mut signature, &mut store, 2);
        assert_eq!(
            signature.class_formula(first),
            Some(&ClassFormula::Constant(Class::Zero))
        );
        signature.keep_class_formula(second, ClassFormula::Constant(Class::One));
        assert_eq!(
            signature.class_formula(second),
            Some(&ClassFormula::Constant(Class::One))
        );
    }

    #[test]
    fn a_constructor_forgets_the_formulas_computed_since_its_former_was_declared() {
        // `first` was computed before `second` existed, and read nothing of
        // it; `third` was computed after, and may have read it.
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        let first = a_type(&mut signature, &mut store, 1);
        signature.keep_class_formula(first, ClassFormula::Constant(Class::Zero));
        let second = a_type(&mut signature, &mut store, 2);
        let third = a_type(&mut signature, &mut store, 3);
        signature.keep_class_formula(third, ClassFormula::Constant(Class::Many));
        let epoch = signature.class_epoch();
        let (globals, type_cons) = (signature.global_count(), signature.type_con_count());
        assert!(signature.add_ctor(a_ctor(second, &mut store, 4)).is_ok());
        assert_eq!(
            signature.class_formula(first),
            Some(&ClassFormula::Constant(Class::Zero))
        );
        assert_eq!(signature.class_formula(third), None);
        // So does a class read then.
        assert!(!signature.class_stands(epoch, globals, type_cons));
        assert!(signature.class_stands(epoch, globals, 1));
    }

    #[test]
    fn a_rewind_forgets_every_formula() {
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        let first = a_type(&mut signature, &mut store, 1);
        signature.keep_class_formula(first, ClassFormula::Constant(Class::Zero));
        let mark = signature.mark();
        let second = a_type(&mut signature, &mut store, 2);
        assert!(signature.add_ctor(a_ctor(second, &mut store, 3)).is_ok());
        assert!(signature.class_formula(first).is_some());
        signature.rewind(mark);
        assert_eq!(signature.class_formula(first), None);
    }

    #[test]
    fn a_type_or_the_builtins_forget_every_formula_and_a_first_body_the_binders() {
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        let nat = a_type(&mut signature, &mut store, 1);
        let ty = a_term(&mut store);
        let id = signature.add_global(GlobalDecl {
            name: Name(2),
            ty,
            body: None,
            unfold: Unfold::Transparent,
            kind: GlobalKind::Def,
        });
        let kept = ClassFormula::Constant(Class::One);
        signature.keep_class_formula(nat, kept.clone());
        signature.keep_code_binders(id, vec![true]);
        let body = a_term(&mut store);
        assert_eq!(signature.set_global_body(id, body), Ok(()));
        // A formula that read the global without its body was not kept.
        assert_eq!(signature.class_formula(nat), Some(&kept));
        assert_eq!(signature.code_binders(id), None);
        let other = a_term(&mut store);
        assert_eq!(signature.set_global_ty(id, other), Ok(()));
        assert_eq!(signature.class_formula(nat), None);
        signature.keep_class_formula(nat, kept.clone());
        signature
            .builtins_mut()
            .set(Known::EffectsStr, Found::Global(id));
        assert_eq!(signature.class_formula(nat), None);
        // A body refused keeps what is there.
        signature.keep_class_formula(nat, kept.clone());
        assert_eq!(
            signature.set_global_body(id, body),
            Err(CoreError::BodyAlreadySet)
        );
        assert_eq!(signature.class_formula(nat), Some(&kept));
    }

    #[test]
    fn a_variadic_declaration_is_marked_and_a_rewind_takes_the_mark_back() {
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        let ty = a_term(&mut store);
        let declare = |signature: &mut Signature| {
            signature.add_global(GlobalDecl {
                name: Name(1),
                ty,
                body: None,
                unfold: Unfold::Transparent,
                kind: GlobalKind::Extern,
            })
        };
        let plain = declare(&mut signature);
        let mark = signature.mark();
        let open = declare(&mut signature);
        assert_eq!(signature.set_variadic(open, 2), Ok(()));
        assert_eq!(signature.variadic(open), Some(2));
        assert_eq!(signature.variadic(plain), None);
        signature.rewind(mark);
        let again = declare(&mut signature);
        assert_eq!(again, open);
        assert_eq!(signature.variadic(again), None);
        assert_eq!(signature.set_c_symbol(again, Name(7)), Ok(()));
        assert_eq!(signature.c_symbol(again), Some(Name(7)));
        assert_eq!(signature.c_symbol(plain), None);
    }

    #[test]
    fn a_function_the_checker_runs_is_marked_and_a_rewind_takes_the_mark_back() {
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        let ty = a_term(&mut store);
        let declare = |signature: &mut Signature| {
            signature.add_global(GlobalDecl {
                name: Name(1),
                ty,
                body: None,
                unfold: Unfold::Transparent,
                kind: GlobalKind::Extern,
            })
        };
        let plain = declare(&mut signature);
        let mark = signature.mark();
        let runs = declare(&mut signature);
        assert_eq!(signature.set_runs_in_checker(runs), Ok(()));
        assert!(signature.runs_in_checker(runs));
        assert!(!signature.runs_in_checker(plain));
        signature.rewind(mark);
        // The next global takes the same number and starts unmarked.
        let again = declare(&mut signature);
        assert_eq!(again, runs);
        assert!(!signature.runs_in_checker(again));
    }

    #[test]
    fn marking_a_global_that_is_not_there_is_an_error_and_not_a_panic() {
        let mut signature = Signature::new();
        assert_eq!(
            signature.set_runs_in_checker(GlobalId::new(3)),
            Err(CoreError::BadId)
        );
        assert_eq!(
            signature.set_action(GlobalId::new(3)),
            Err(CoreError::BadId)
        );
    }

    #[test]
    fn an_action_is_marked_and_a_rewind_takes_the_mark_back() {
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        let ty = a_term(&mut store);
        let declare = |signature: &mut Signature| {
            signature.add_global(GlobalDecl {
                name: Name(1),
                ty,
                body: None,
                unfold: Unfold::Transparent,
                kind: GlobalKind::Extern,
            })
        };
        let plain = declare(&mut signature);
        assert!(!signature.has_actions());
        let mark = signature.mark();
        let acts = declare(&mut signature);
        assert_eq!(signature.set_action(acts), Ok(()));
        assert!(signature.is_action(acts));
        assert!(!signature.is_action(plain));
        assert!(signature.has_actions());
        signature.rewind(mark);
        let again = declare(&mut signature);
        assert_eq!(again, acts);
        assert!(!signature.is_action(again));
        assert!(!signature.has_actions());
    }

    #[test]
    fn a_type_former_takes_its_telescopes_again_and_keeps_the_rest() {
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        let nat = a_type(&mut signature, &mut store, 1);
        let ctor = signature.add_ctor(a_ctor(nat, &mut store, 2));
        // What zonking would give back: two other ids for the same binders.
        let params = store.add_telescope(&[]);
        let indices = store.add_telescope(&[]);
        assert_eq!(
            signature.set_type_con_telescopes(nat, params, indices),
            Ok(())
        );
        let decl = signature.type_con(nat);
        assert_eq!(decl.map(|d| d.params), Some(params));
        assert_eq!(decl.map(|d| d.indices), Some(indices));
        // The name, the level and the constructors are what they were.
        assert_eq!(decl.map(|d| d.name), Some(Name(1)));
        assert_eq!(decl.map(|d| d.level), Some(LevelId::new(0)));
        assert_eq!(
            decl.map(|d| d.ctors.clone()),
            Some(ctor.into_iter().collect())
        );
    }

    #[test]
    fn a_signature_extends_one_it_only_added_to() {
        let mut store = TermStore::new();
        let mut earlier = Signature::new();
        let ty = a_term(&mut store);
        let decl = GlobalDecl {
            name: Name(1),
            ty,
            body: None,
            unfold: Unfold::Transparent,
            kind: GlobalKind::Def,
        };
        let old = earlier.add_global(decl);
        let mut later = earlier.clone();
        let new = later.add_global(decl);
        assert_eq!(later.set_action(new), Ok(()));
        later
            .builtins_mut()
            .set(Known::PreludeNat, Found::Global(new));
        assert!(later.extends(&earlier));
        assert!(!earlier.extends(&later));

        // A change to an entry the earlier one held is no extension.
        let mut acted = later.clone();
        assert_eq!(acted.set_action(old), Ok(()));
        assert!(!acted.extends(&earlier));
        let mut retyped = later.clone();
        // Made apart, since an equal term would be the same id.
        let other = store.add_apart(Term::Sort(LevelId::new(0), SortClass::Any), Origin::CHECKER);
        assert_eq!(retyped.set_global_ty(old, other), Ok(()));
        assert!(!retyped.extends(&earlier));
        let mut objective = later.clone();
        objective.set_objective(old, true);
        assert!(!objective.extends(&earlier));
        // And so is a name of the library set to what the earlier one held.
        let mut named = earlier.clone();
        named
            .builtins_mut()
            .set(Known::PreludeNat, Found::Global(old));
        assert!(!named.extends(&earlier));
    }
}
