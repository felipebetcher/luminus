//! What the core knows about top-level things. The elaborator
//! fills it as it goes; evaluation only reads it.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, OnceLock};

use crate::count;
use crate::error::CoreError;
use crate::float::FloatOp;
use crate::ids::{Class, CtorId, DecidedId, GlobalId, LevelId, Name, TelescopeId, TermId};
use crate::ids::{ContextId, TypeConId};
use crate::integer::{Named, Operation};
use crate::level::LevelContext;
use crate::library::{Found, Known};
use crate::read_set::{Kept, Memo};
use crate::store::TermStore;
use crate::term::{Range, Step, Term, Unfold};

/// How many globals deep a height is read before a deeper one counts as
/// `ghost`: a bound on the walk, which only orders what conversion unfolds.
const HEIGHT_DEPTH: usize = 256;

/// The heights a query found that do not hold for good, each with the
/// reads that found it (`Signature::height_asking`).
type Unsettled = BTreeMap<GlobalId, (u32, Kept)>;

/// The class of a type former as a function of its arguments.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum ClassFormula {
    /// The same class at every instance.
    Constant(Class),
    /// The class of the argument at this parameter. `Option(T)` is `Param(0)`.
    Param(u32),
    /// The class of a whole that holds a part of each formula: used once
    /// when one is, in the program when one is.
    Max(Vec<ClassFormula>),
    /// `linear` when the inner formula is `tracked`, and its class otherwise: what
    /// a part that needs a tag adds to the type that holds it (`lang.md`
    /// 2.4).
    Tag(Box<ClassFormula>),
    /// `free` when the inner formula is a class that makes a function run, and
    /// `ghost` otherwise: the class of a function type with a fact for a result
    /// and a binder of that class (`lang.md` 1.2).
    Takes(Box<ClassFormula>),
    /// `ghost` when the inner formula is `ghost` and `free` otherwise: the class of a
    /// function type whose result waits on a parameter.
    Runs(Box<ClassFormula>),
    /// `free` when the argument at this parameter, a length, is the closed number
    /// `ghost`, and the class of the inner formula otherwise: the class of `[T; n]`
    /// (`lang.md` 2.10), which holds nothing when `n` is `ghost`.
    NonEmpty(u32, Box<ClassFormula>),
    /// The class of the field at `place`, from zero, of the constructor
    /// `ctor`, read at the arguments: its type waits on a parameter itself,
    /// as `D.Running(at)` does, and is a type only once the parameter is
    /// given (rule 2 of `lang.md` 1.3).
    Field {
        /// The constructor.
        ctor: CtorId,
        /// The place of the field among its fields.
        place: u32,
    },
}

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
///
/// Its body is read through [`GlobalDecl::body`], which notes the read
/// (`crate::read_set`), so a reader that depends on a body says so wherever
/// it reads it; [`GlobalDecl::has_body`] notes only that it asked whether
/// there is one.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct GlobalDecl {
    /// The name, for printing only.
    pub name: Name,
    /// Its type, closed.
    pub ty: TermId,
    /// Its body. `None` for an `external`, or a forward declaration whose
    /// definition has not come yet.
    body: Option<TermId>,
    /// `Opaque` for what may not end.
    pub unfold: Unfold,
    /// Which of the two it is.
    pub kind: GlobalKind,
    /// The global it is, once the signature holds it.
    id: Option<GlobalId>,
}

impl GlobalDecl {
    /// A declaration, before the signature holds it.
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn new(
        name: Name,
        ty: TermId,
        body: Option<TermId>,
        unfold: Unfold,
        kind: GlobalKind,
    ) -> GlobalDecl {
        GlobalDecl {
            name,
            ty,
            body,
            unfold,
            kind,
            id: None,
        }
    }

    /// The same declaration with another body.
    pub fn with_body(self, body: Option<TermId>) -> GlobalDecl {
        GlobalDecl { body, ..self }
    }

    /// The global this declaration is, or `None` before the signature
    /// holds it.
    pub fn id(&self) -> Option<GlobalId> {
        self.id
    }

    /// The body, noted as read.
    ///
    /// # Cost
    ///
    /// One load of the flag of the notes, and a note when reads are noted.
    #[inline]
    pub fn body(&self) -> Option<TermId> {
        if let Some(id) = self.id() {
            crate::read_set::body(id);
        }
        self.body
    }

    /// Whether there is a body, noted as read; the body itself is not.
    #[inline]
    pub fn has_body(&self) -> bool {
        self.presence().is_some()
    }

    /// Whether there is no body, noted as [`GlobalDecl::has_body`] is.
    #[inline]
    pub fn lacks_body(&self) -> bool {
        self.presence().is_none()
    }

    /// The body, for a reader that reads only whether there is one: noted
    /// as [`GlobalDecl::has_body`] is. A reader of this crate that goes on
    /// to read the body notes that read where it makes it, as evaluation
    /// does when it unfolds the global.
    ///
    /// # Cost
    ///
    /// As [`GlobalDecl::body`].
    #[inline]
    pub fn presence(&self) -> Option<TermId> {
        if let Some(id) = self.id() {
            crate::read_set::note(|| crate::read_set::Read::HasBody(id));
        }
        self.body
    }

    /// Whether the body is a function, a `Lam` or a `Fix`, noted as that
    /// read alone: a reader that asks only this depends on nothing else of
    /// the body. `None` when there is no body.
    ///
    /// # Cost
    ///
    /// One lookup in `store`, and a note when reads are noted.
    #[inline]
    pub fn body_is_function<S: crate::store::Terms>(&self, store: &S) -> Option<bool> {
        if let Some(id) = self.id() {
            crate::read_set::note(|| {
                crate::read_set::Read::Derived(crate::read_set::Derived::Function, id)
            });
        }
        let body = self.body?;
        Some(matches!(
            store.term(body),
            Some(Term::Lam(..) | Term::Fix(_))
        ))
    }

    /// The body, not noted: for what copies, writes or prints the
    /// signature, and reads no body to decide anything.
    #[inline]
    pub fn body_unnoted(&self) -> Option<TermId> {
        self.body
    }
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
/// `Pointer(T)`, a name with no body, since its address is a new one that only
/// its type speaks of (`lang.md` 2.15).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct StaticCell {
    /// `T`, the type of what the cell holds, closed.
    pub ty: TermId,
    /// The value the cell holds when the program starts, closed: a value
    /// form of `T`, or a `constant` with the value form it computes to.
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
/// `constructors` is in declaration order and only [`Signature::add_ctor`] fills it;
/// [`Signature::add_type_con`] empties it. The position of a constructor in it
/// is its `number`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct TypeConDecl {
    /// The name, for printing only.
    pub name: Name,
    /// The parameters: the same variable in every constructor's result.
    ///
    /// This and the other terms of a declaration stand at the levels of its
    /// own statement (`lang.md` 1.4). A reading at a mention takes them
    /// through `lus_core::eval::read_former` and `lus_core::eval::read_ctor`,
    /// which rename those levels to the mention's. As written they serve the
    /// check of the declaration itself, and what reads them without
    /// evaluating them at a mention: a count, a name, a walk of the store.
    pub own_params: TelescopeId,
    /// The indices, under the parameters.
    pub own_indices: TelescopeId,
    /// The universe level of the type.
    pub own_level: LevelId,
    /// The class written in front of `type`, when one was. With none, the
    /// class comes from the fields of the constructors (`lang.md` 2.4). A
    /// `proposition type` writes `ghost` here and sets `claim`.
    pub class: Option<Class>,
    /// True for a `proposition type`: its values are proofs, two of one claim are
    /// one value, and a `match` on one gives no data out of which
    /// constructor proved it (rule 4 of `lang.md` 1.3, 1.5).
    pub claim: bool,
    /// Its constructors, in declaration order. `add_ctor` fills this.
    pub ctors: Vec<CtorId>,
    /// The width in bytes of its tag when its definition says
    /// `#[tagged(W)]`: it then has the tag shape at that width, never the
    /// niche shape (`lang.md` 2.2, 5).
    pub tagged: Option<u32>,
    /// For a type with indices, the trace of the unification of the result
    /// types of each pair of its constructors `(i, j)`, `i < j`, in that
    /// order, with the parameters and the fields of both as variables
    /// (`lang.md` 3.3). A trace that ends in a `Clash` or a `Cycle` says the
    /// two are apart; any other says they may meet, and the type needs a
    /// tag. The checker fills it at the declaration, and the kernel checks
    /// it both ways. Empty for a type with no index, whose constructors all
    /// meet.
    pub tags: Vec<Vec<Step>>,
}

impl TypeConDecl {
    /// The trace of the pair of constructors at places `i < j`, from the
    /// table of [`TypeConDecl::tags`], and `None` where it holds none.
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn pair(&self, i: usize, j: usize) -> Option<&[Step]> {
        let c = self.ctors.len();
        if i >= j || j >= c {
            return None;
        }
        // The pairs before row `i` are (c-1) + (c-2) + ... + (c-i).
        let before = i * (2 * c - i - 1) / 2;
        self.tags.get(before + (j - i - 1)).map(Vec::as_slice)
    }

    /// Whether the constructors at places `i` and `j` may meet: no trace
    /// says they are apart (`lang.md` 3.3).
    ///
    /// # Cost
    ///
    /// Constant.
    pub fn may_meet(&self, i: usize, j: usize) -> bool {
        let (i, j) = (i.min(j), i.max(j));
        !self
            .pair(i, j)
            .and_then(<[Step]>::last)
            .is_some_and(|step| step.omits())
    }

    /// Whether the type needs a tag: two of its constructors may meet
    /// (`lang.md` 3.3).
    ///
    /// # Cost
    ///
    /// Quadratic in the constructors, at worst.
    pub fn needs_tag(&self) -> bool {
        let c = self.ctors.len();
        (0..c).any(|i| (i + 1..c).any(|j| self.may_meet(i, j)))
    }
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
    /// Its fields, under the parameters of the type, as written (see
    /// [`TypeConDecl::own_params`]).
    pub own_fields: TelescopeId,
    /// The indices of its result, under the parameters and the fields, as
    /// written.
    pub own_result_indices: Range<TermId>,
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
    /// In every module: the type and the constructor are `public`.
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
/// The signature and every [`SignatureMark`] taken while it stays the same
/// share one table, which a change copies first: the table is a slot for
/// each name, and a context that a checkpoint copies would copy it too.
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
    /// The proofs the equations of the machine externs give on literals,
    /// which no term of the program holds (`lang.md` 2.15).
    equations: Equations,
    /// The `Mask` of the first thread, which no name of a program
    /// reaches: it is in scope in `main` from its first statement, and
    /// `main` may leave it (`lang.md` 4.2 and 4.8).
    first_root: Option<GlobalId>,
    /// The `Blocking` of the first thread, which no name of a program
    /// reaches: it is in scope in `main` from its first statement, and
    /// `main` may leave it (`lang.md` 4.2).
    first_blocking: Option<GlobalId>,
}

impl Default for Builtins {
    fn default() -> Self {
        Builtins {
            found: [None; Known::COUNT],
            version: 0,
            equations: Equations::default(),
            first_root: None,
            first_blocking: None,
        }
    }
}

impl Builtins {
    /// The proofs the equations of the machine externs give on literals,
    /// noted as a read of the table `equations`.
    pub fn equations(&self) -> Equations {
        crate::read_set::note(|| crate::read_set::Read::Table(crate::read_set::Table::Equations));
        self.equations
    }

    /// The `Mask` of the first thread, noted as a read of the table
    /// `roots`.
    pub fn first_root(&self) -> Option<GlobalId> {
        crate::read_set::note(|| crate::read_set::Read::Table(crate::read_set::Table::Roots));
        self.first_root
    }

    /// The `Blocking` of the first thread, noted as a read of the table
    /// `roots`.
    pub fn first_blocking(&self) -> Option<GlobalId> {
        crate::read_set::note(|| crate::read_set::Read::Table(crate::read_set::Table::Roots));
        self.first_blocking
    }

    /// The three parts of the table past its names, noted as nothing: for
    /// what copies, writes or prints the table.
    pub fn parts_unnoted(&self) -> (Equations, Option<GlobalId>, Option<GlobalId>) {
        (self.equations, self.first_root, self.first_blocking)
    }

    /// The equations, to change.
    pub fn equations_mut(&mut self) -> &mut Equations {
        &mut self.equations
    }

    /// Sets the `Mask` of the first thread.
    pub fn set_first_root(&mut self, id: Option<GlobalId>) {
        self.first_root = id;
    }

    /// Sets the `Blocking` of the first thread.
    pub fn set_first_blocking(&mut self, id: Option<GlobalId>) {
        self.first_blocking = id;
    }

    /// What the library declared for a name of the table, noted as
    /// nothing: for what copies or compares the table.
    pub fn found_unnoted(&self, known: Known) -> Option<Found> {
        self.found[known as usize]
    }

    /// What the library declared for a name of the table, as the checker
    /// reads it. `None` where the library declared nothing for it. A run
    /// reads the names of the table whole (`crate::read_set::start`), so
    /// this notes nothing.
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
    /// match. It keeps nothing; `lus_core::eval::Cx::known_of` keeps a table by global
    /// and calls this once for each change of `version`.
    ///
    /// # Called by
    ///
    /// [`Builtins::computed`], `lus_core::eval::Cx::known_of`.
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

    /// The extern of `fixed_integers.lus` or of `floats.lus` that the checker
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
    /// `lus_core::strict::Run::has_rule`, `lus_core::strict::Run::keys_of_rule`,
    /// `lus_core::check::closed::no_equation`.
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
    /// [`Builtins::computed`], `lus_core::eval::machine_call`,
    /// `lus_core::eval::owes_what_fails`.
    pub fn computed_of(known: Known) -> Option<Computed> {
        let at = |group: &[Known]| group.iter().position(|one| *one == known);
        match known {
            Known::FixedIntegersNatural => return Some(Computed::Nat),
            Known::FixedIntegersInteger => return Some(Computed::Int),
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

/// An extern of `fixed_integers.lus` or of `floats.lus` that the checker computes
/// on literals (`lang.md` 2.11 and 2.15).
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Computed {
    /// `natural`, an integer of an unsigned type as a `Natural`.
    Nat,
    /// `integer`, an integer of either sign as an `Integer`.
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
    /// `bits_of`, the bits of a float as a `Natural`.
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
    /// a conversion. `natural` and `integer` read the keys off their literal, which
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

/// The proofs the equations of `lang.md` 2.15 put in a `Decision` or a `Result`
/// of a machine extern applied to literals. Each is a decided hole whose goal
/// is a function of the extern's parameters, so the proof at one call is it
/// applied to the literals: the equation is part of what the `external`
/// asserts, as its type is.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Equations {
    /// `less` of `a` and `b` is `.Yes` of this when `a < b`.
    pub lt_yes: Option<DecidedId>,
    /// `less` of `a` and `b` is `.No` of this when `a >= b`.
    pub lt_no: Option<DecidedId>,
    /// `less_or_equal` of `a` and `b` is `.Yes` of this when `a <= b`.
    pub le_yes: Option<DecidedId>,
    /// `less_or_equal` of `a` and `b` is `.No` of this when `a > b`.
    pub le_no: Option<DecidedId>,
    /// `equal` of `a` and `b` is `.No` of this when `a != b`.
    pub eq_no: Option<DecidedId>,
    /// `not_equal` of `a` and `b` is `.Yes` of this when `a != b`.
    pub ne_yes: Option<DecidedId>,
    /// `not_equal` of `a` and `b` is `.No` of this when `a == b`.
    pub ne_no: Option<DecidedId>,
    /// A checked form is `.Error` of its own when what its operator owes does
    /// not hold of the two literals, in the order of `Builtins::checked`
    /// (`lang.md` 2.11).
    pub misses: [Option<DecidedId>; 7],
    /// `less`, `less_equal`, `equal` and `not_equal` of `floats.lus` are
    /// `.Yes` of these, in that order, when the claim holds of two float
    /// literals.
    pub float_yes: [Option<DecidedId>; 4],
    /// A test or a comparison of `floats.lus` is `.No` of its own, in the
    /// order of `FloatOp::DECIDED`, when the claim does not hold of float
    /// literals.
    pub float_no: [Option<DecidedId>; 9],
}

impl Equations {
    /// Every slot of a proof, in a fixed order.
    ///
    /// # Cost
    ///
    /// Constant time to make: the iterator walks the twenty-seven slots.
    pub fn slots_mut(&mut self) -> impl Iterator<Item = &mut Option<DecidedId>> {
        [
            &mut self.lt_yes,
            &mut self.lt_no,
            &mut self.le_yes,
            &mut self.le_no,
            &mut self.eq_no,
            &mut self.ne_yes,
            &mut self.ne_no,
        ]
        .into_iter()
        .chain(self.misses.iter_mut())
        .chain(self.float_yes.iter_mut())
        .chain(self.float_no.iter_mut())
    }

    /// True where `id` is one of the proofs held.
    ///
    /// # Cost
    ///
    /// A copy of the table and a scan of its twenty-seven slots.
    pub fn holds(&self, id: DecidedId) -> bool {
        let mut copy = *self;
        copy.slots_mut().any(|slot| *slot == Some(id))
    }

    /// Every proof held, in the order of [`Equations::slots_mut`].
    pub fn holes(&self) -> Vec<DecidedId> {
        let mut copy = *self;
        copy.slots_mut().filter_map(|slot| *slot).collect()
    }
}

/// What an entry older than the newest mark was before a change, which a
/// rewind puts back.
#[derive(Clone)]
enum Undo {
    Global(GlobalId, GlobalDecl),
    TypeCon(TypeConId, TypeConDecl),
    Ctor(CtorId, CtorDecl),
}

/// An entry or a table of the signature a write touched.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Touched {
    /// A global, or a table of the signature by a global: its body, its
    /// type, its flags, its module, its cell or its device.
    Global(GlobalId),
    /// A type former.
    TypeCon(TypeConId),
    /// A constructor.
    Ctor(CtorId),
    /// The table of builtins.
    Builtins,
}

/// A point in the history of a [`Signature`], which it can be taken back to:
/// how many globals, formers and constructors it held, the builtins, and how
/// many changes to older entries it had written down.
///
/// # Invariants
///
/// `globals`, `type_cons` and `constructors` are the lengths of the three vectors at the
/// mark, `builtins` the table at the mark, and `undo` the length of the log. It
/// is valid for the signature it was taken from, while no rewind has gone
/// below it.
///
/// # Called by
///
/// [`Signature::mark`], [`Signature::rewind`].
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct SignatureMark {
    globals: usize,
    type_cons: usize,
    ctors: usize,
    contexts: usize,
    lowest: Option<LevelId>,
    builtins: Shared,
    some_value: Option<Name>,
    undo: usize,
}

/// The table of builtins as a signature and its marks hold it: one table
/// that each of them points to, copied by the first change while another
/// holds it. A signature made empty, as every context starts and as a
/// signature is taken out of its context for a moment, points to the one
/// empty table of the run and allocates nothing.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Shared(Arc<Builtins>);

impl Default for Shared {
    fn default() -> Shared {
        static EMPTY: OnceLock<Arc<Builtins>> = OnceLock::new();
        Shared(Arc::clone(EMPTY.get_or_init(Arc::default)))
    }
}

impl Shared {
    /// The table, to be changed: copied first where another holds it.
    fn make_mut(&mut self) -> &mut Builtins {
        Arc::make_mut(&mut self.0)
    }

    /// True when the two point to one table, which then reads the same.
    fn same(&self, other: &Shared) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl std::ops::Deref for Shared {
    type Target = Builtins;

    fn deref(&self) -> &Builtins {
        &self.0
    }
}

/// How many entries of each kind there were at the newest mark. A change to
/// an entry below it is written down; with no mark taken nothing is.
#[derive(Clone, Copy, Default)]
struct Watch {
    globals: u32,
    type_cons: u32,
    ctors: u32,
}

/// What the signature says of one global beside its declaration: one record,
/// which a rewind drops with the global and the cache saves whole.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct GlobalMarks {
    /// A definition written `ghost T`: a ghost constant, erased whatever the
    /// class of `T`, with no place in code (`lang.md` 1.2).
    pub ghost: bool,
    /// The module it is defined in, by its number in the run, for the
    /// constructors it sees (`lang.md` 2.9).
    pub module: Option<u32>,
    /// A function whose result is `constant U`: it runs in the checker at
    /// every call (`lang.md` 2.15).
    pub runs_in_checker: bool,
    /// A declared C function written with `...`, with how many of its
    /// binders stand before it (`lang.md` 5). Typing reads none of it.
    pub variadic: Option<u32>,
    /// The C symbol a declaration names after `=` (`lang.md` 2.2). Typing
    /// reads none of it.
    pub c_symbol: Option<Name>,
    /// An action: a call of one is no term, so evaluation never unfolds it
    /// (rule 6 of `lang.md` 1.3).
    pub action: bool,
    /// A lemma: its type ends, past its function types, in a claim.
    /// Evaluation never unfolds one (`lang.md` 1.5).
    pub lemma: bool,
    /// How it is compiled. Typing reads none of it (`lang.md` 2.2).
    pub compile: Compile,
    /// For a declared type of the library that `Objective` answers by name,
    /// its answer (`lang.md` 3.8). Any other declared type is answered by its
    /// class.
    pub objective: Option<bool>,
    /// The level context of its block, once the block is closed and when
    /// it is polymorphic in its levels (`lang.md` 1.4).
    pub context: Option<ContextId>,
}

/// Everything the core knows about the top level of a program.
///
/// # Invariants
///
/// `marks` holds one record for each global. `statics` and `devices` are
/// keyed by global, and every key is below the length of `globals`: a rewind
/// drops the keys and the records of a global it drops.
/// `undo` holds, oldest first, the entries below `watch` as they were before each
/// change, so a rewind puts back what a change took.
///
/// `formulas`, `held_formulas`, `code_binders` and `erased_binders` are caches
/// with one cell for each type former or global, and any change to a former, a
/// constructor, the type or the body of a global, or the builtins, empties them
/// all. `heights` is emptied only when a body is replaced or put back.
///
/// # Called by
///
/// `lus_core::eval::Cx`, `lus_elab::ctx::Ctx`.
#[derive(Clone, Default)]
pub struct Signature {
    /// What was written since [`Signature::open_journal`]: each entry and
    /// table touched, once or more, in order. `None` when no journal is
    /// open.
    journal: Option<Vec<Touched>>,
    globals: Vec<GlobalDecl>,
    type_cons: Vec<TypeConDecl>,
    ctors: Vec<CtorDecl>,
    /// Shared with every mark taken while it stays the same. It changes only
    /// where the library declares a name of the table, so a mark copies a
    /// pointer and not the table.
    builtins: Shared,
    /// The name of the value among the fields of a some-type, `self`
    /// (`lang.md` 2.3 and 2.13): a tuple type is one when its last field has
    /// this name. It is a name of the run, not a declaration of the library,
    /// so it sits beside the table: a context sets it where it is made, and
    /// the table it starts with stays the one empty table.
    some_value: Option<Name>,
    /// The entries older than the newest mark as they were before each change
    /// since, oldest change first.
    undo: Vec<Undo>,
    watch: Watch,
    /// The class formula of each type former, one for each, computed the
    /// first time a class asks for it. Any change to a former, a constructor,
    /// the type or the body of a global, or the builtins empties every one: a
    /// formula reads all of those through the types of its fields.
    formulas: Vec<Memo<ClassFormula>>,
    /// The same, as a value held `tracked` reads its fields: there a
    /// `ghost type` has the class its fields give (`lang.md` 2.4).
    held_formulas: Vec<Memo<ClassFormula>>,
    /// The same, with only what is known counted: a field whose class only
    /// counts as one, by the sort of a variable or of a field, adds nothing
    /// (rule 2 of `lang.md` 1.3).
    known_formulas: Vec<Memo<ClassFormula>>,
    /// What the signature says of each global beside its declaration, one
    /// record for each global.
    marks: Vec<GlobalMarks>,
    /// The rules of computation, by the head of their left side (`lang.md`
    /// 1.5): a cache read off the types and bodies of the globals, emptied
    /// with the class formulas.
    rules: crate::rewrite::Index,
    /// The cells of static memory, each with what its definition gave
    /// (`lang.md` 2.2).
    statics: BTreeMap<GlobalId, StaticCell>,
    /// The cell each access to a cell of static memory is the access to.
    static_accesses: BTreeMap<GlobalId, GlobalId>,
    /// The declared values whose type is a `Pointer(T)`, each with its `Device`
    /// (`lang.md` 4.2).
    devices: BTreeMap<GlobalId, GlobalId>,
    /// The declared value each such `Device` is the `Device` of.
    device_values: BTreeMap<GlobalId, GlobalId>,
    /// For each global whose type is a function type, which of its binders
    /// may hold a code address: the arguments a call is read at to know
    /// whether it is a term. Computed the first time a call asks, and
    /// emptied with the class formulas, which it reads.
    code_binders: Vec<Memo<Vec<bool>>>,
    /// For each global whose type is a function type, which of the binders
    /// of its first `Pi` hold their argument at `ghost`: the arguments of a call
    /// that stand in an erased position. Computed the first time a call
    /// asks, and emptied with the class formulas, which it reads.
    erased_binders: Vec<Memo<Vec<bool>>>,
    /// The definitional height of each global, computed the first time a
    /// conversion asks for it. A height reads the bodies and nothing else
    /// of the signature, so it is kept until a body is replaced or put
    /// back.
    heights: Vec<Memo<u32>>,
    /// The same of each type former, which its constructors share, with
    /// the global of its statement and the context of its block.
    formers: BTreeMap<TypeConId, (GlobalId, ContextId)>,
    /// The level context of each closed block, by id (`lang.md` 1.4). A
    /// rewind drops the contexts added since its mark.
    contexts: Vec<LevelContext>,
    /// The lowest level (`lang.md` 1.4), once the checker made it.
    lowest: Option<LevelId>,
}

impl Signature {
    /// Starts writing down what each write touches, from nothing.
    pub fn open_journal(&mut self) {
        self.journal = Some(Vec::new());
    }

    /// What the writes since [`Signature::open_journal`] touched, and closes
    /// the journal.
    pub fn take_journal(&mut self) -> Vec<Touched> {
        self.journal.take().unwrap_or_default()
    }

    /// Writes down that a write touched `what`, when a journal is open.
    fn touch(&mut self, what: Touched) {
        if let Some(journal) = &mut self.journal {
            journal.push(what);
        }
    }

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
        self.touch(Touched::Global(id));
        self.globals.push(GlobalDecl {
            id: Some(id),
            ..decl
        });
        self.marks.push(GlobalMarks::default());
        self.code_binders.push(Memo::default());
        self.erased_binders.push(Memo::default());
        self.heights.push(Memo::default());
        id
    }

    /// The record of what the signature says of `id` beside its declaration.
    ///
    /// # Cost
    ///
    /// Constant time: one index.
    pub fn marks_of(&self, id: GlobalId) -> Option<&GlobalMarks> {
        self.marks.get(id.index() as usize)
    }

    /// Puts back the whole record of `id`, as a statement taken from the
    /// cache made it.
    ///
    /// # Cost
    ///
    /// One write.
    ///
    /// # Called by
    ///
    /// `lus_elab::cache::apply_whole`.
    pub fn set_marks(&mut self, id: GlobalId, marks: GlobalMarks) -> Result<(), CoreError> {
        *self.marks_mut(id)? = marks;
        Ok(())
    }

    /// The record of `id` to write, with the write noted.
    fn marks_mut(&mut self, id: GlobalId) -> Result<&mut GlobalMarks, CoreError> {
        self.touch(Touched::Global(id));
        self.marks
            .get_mut(id.index() as usize)
            .ok_or(CoreError::BadId)
    }

    /// The definitional height of a global: `ghost` for one that does not unfold,
    /// an `external` or an opaque definition, and one more than the highest
    /// global its body names for any other. A global met again while its
    /// own height is asked counts as `ghost`. Conversion unfolds the higher of two
    /// calls first, so that the two meet at one head before either unfolds
    /// past it.
    ///
    /// # Cost
    ///
    /// Reads the height from the cache when it is there. Otherwise it walks the whole
    /// body of the global once, node by node, through [`crate::children::children`],
    /// and asks itself the height of each other global the body names, so it walks
    /// the bodies of every global the body reaches, down to `HEIGHT_DEPTH` deep. A
    /// global met again while it is asked counts `ghost`. A height is kept only when no
    /// definition it read was missing a body; one that is not kept is walked again at
    /// the next call, once in that call whatever names it, so the walk takes the size
    /// of the bodies it reaches.
    ///
    /// # Mirrors
    ///
    /// `lus_kernel::eval::height` checks this again: the definitional height of
    /// a global (`lang.md` 2.2).
    ///
    /// # Called by
    ///
    /// `lus_core::conv::Conversion::higher`, where two glued calls are compared: it asks the height of
    /// each of the two heads.
    pub fn height(&self, store: &TermStore, id: GlobalId) -> u32 {
        let mut asking = Vec::new();
        let mut unsettled = BTreeMap::new();
        self.height_asking(store, id, (&mut asking, &mut unsettled))
            .0
    }

    /// The same, with the globals whose height is being asked, and whether
    /// the height holds for good: it reads no definition whose body has not
    /// come yet. Only such a height is kept, with the reads that found it:
    /// the declaration and the body of each global it reaches. So giving a
    /// body forgets none. One that does not hold is kept in `unsettled` for
    /// the rest of the call, with its reads too: a definition that reaches
    /// one with no body, as one whose body failed, would otherwise be walked
    /// again for each global that names it, which is a number of walks
    /// exponential in the depth of the bodies.
    fn height_asking(
        &self,
        store: &TermStore,
        id: GlobalId,
        (asking, unsettled): (&mut Vec<GlobalId>, &mut Unsettled),
    ) -> (u32, bool) {
        let cell = self.heights.get(id.index() as usize);
        if let Some(known) = cell.and_then(Memo::get) {
            return (*known, true);
        }
        if let Some((known, reads)) = unsettled.get(&id)
            && reads.as_ref().is_none_or(crate::read_set::rest_on)
        {
            return (*known, false);
        }
        let ((height, holds), reads) =
            crate::read_set::capture(|| self.height_of(store, id, (&mut *asking, &mut *unsettled)));
        match (holds, cell) {
            (true, Some(cell)) => cell.keep(height, reads),
            (true, None) => {}
            (false, _) => {
                unsettled.insert(id, (height, reads));
            }
        }
        (height, holds)
    }

    /// The height of `id` found by a walk of its body, and whether it holds
    /// for good, as [`Signature::height_asking`] gives them.
    fn height_of(
        &self,
        store: &TermStore,
        id: GlobalId,
        (asking, unsettled): (&mut Vec<GlobalId>, &mut Unsettled),
    ) -> (u32, bool) {
        let Some(decl) = self.global(id) else {
            return (0, true);
        };
        let body = match (decl.body(), decl.unfold, decl.kind) {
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
            if let Term::Global(named, ..) = node
                && named != id
            {
                let (height, held) = self.height_asking(store, named, (asking, unsettled));
                highest = highest.max(height);
                holds &= held;
            }
            if let Ok(parts) = crate::children::children(store, self, node) {
                stack.extend(parts.into_iter().map(|part| part.term));
            }
        }
        asking.pop();
        (highest.saturating_add(1), holds)
    }

    /// What is known about a global, or `None` when there is no such global.
    ///
    /// # Cost
    ///
    /// One lookup, and a note of the read when the reads of a statement are
    /// noted. A place that reads the body notes that read itself.
    pub fn global(&self, id: GlobalId) -> Option<&GlobalDecl> {
        crate::read_set::note(|| crate::read_set::Read::Decl(id));
        self.globals.get(id.index() as usize)
    }

    /// Whether the body of the global is a function, as
    /// [`GlobalDecl::body_is_function`] says, with nothing else of the
    /// global noted. `None` when there is no such global or no body.
    ///
    /// # Cost
    ///
    /// Two lookups, and a note when reads are noted.
    pub fn body_is_function<S: crate::store::Terms>(
        &self,
        store: &S,
        id: GlobalId,
    ) -> Option<bool> {
        self.globals
            .get(id.index() as usize)?
            .body_is_function(store)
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
    /// global, which clears every class formula too. So it is linear in the
    /// number of globals on every call, and the elaborator calls it once for
    /// each definition: a file of `n` definitions costs the square of `n` in
    /// these calls.
    ///
    /// # Called by
    ///
    /// `lus_elab::top::define`, `lus_elab::inductive::type_body`.
    pub fn set_global_body(&mut self, id: GlobalId, body: TermId) -> Result<(), CoreError> {
        self.touch(Touched::Global(id));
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
            self.forget_class_formulas();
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
        self.forget_class_formulas();
        self.forget_heights();
        Ok(())
    }

    /// Puts back the type and the body of `id` as the same terms with fewer
    /// levels: the end of its statement found some of its levels equal to
    /// others, and the terms name each such level by the one it equals
    /// (`lang.md` 1.4).
    ///
    /// # Cost
    ///
    /// One write, then [`Signature::forget_class_formulas`] and
    /// [`Signature::forget_heights`]: linear in the number of globals and type
    /// formers.
    ///
    /// # Called by
    ///
    /// `lus_elab::generalize::close`.
    pub fn set_global_terms(
        &mut self,
        id: GlobalId,
        ty: TermId,
        body: Option<TermId>,
    ) -> Result<(), CoreError> {
        self.touch(Touched::Global(id));
        let decl = self
            .globals
            .get_mut(id.index() as usize)
            .ok_or(CoreError::BadId)?;
        if id.index() < self.watch.globals {
            self.undo.push(Undo::Global(id, *decl));
        }
        decl.ty = ty;
        if body.is_some() {
            decl.body = body;
        }
        self.forget_class_formulas();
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
        self.touch(Touched::Global(id));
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
        self.forget_class_formulas();
        Ok(())
    }

    /// Takes a definition by its declared type alone: it loses its body and
    /// becomes a declaration. The kernel is given a signature changed so on
    /// a run with errors, for every definition that failed, so that what
    /// mentions one reads its type and never the body it was left with
    /// (`docs/compiler.md` 3.5). Such a run compiles nothing.
    ///
    /// # Cost
    ///
    /// One write, then [`Signature::forget_class_formulas`]: linear in the
    /// number of globals and type formers.
    ///
    /// # Called by
    ///
    /// `lus_elab::kernel::check_with_errors`.
    pub fn declare_only(&mut self, id: GlobalId) -> Result<(), CoreError> {
        self.touch(Touched::Global(id));
        let decl = self
            .globals
            .get_mut(id.index() as usize)
            .ok_or(CoreError::BadId)?;
        if id.index() < self.watch.globals {
            self.undo.push(Undo::Global(id, *decl));
        }
        decl.body = None;
        decl.kind = GlobalKind::Extern;
        self.forget_class_formulas();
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
        self.touch(Touched::Global(id));
        let decl = self
            .globals
            .get_mut(id.index() as usize)
            .ok_or(CoreError::BadId)?;
        if id.index() < self.watch.globals {
            self.undo.push(Undo::Global(id, *decl));
        }
        decl.ty = ty;
        // A declared former has the class of the sort that ends its type.
        self.forget_class_formulas();
        Ok(())
    }

    /// Makes a definition a ghost constant: it was written `ghost T`, so it is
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
        self.touch(Touched::Global(id));
        if self.globals.get(id.index() as usize).is_none() {
            return Err(CoreError::BadId);
        }
        self.marks_mut(id)?.ghost = true;
        Ok(())
    }

    /// True when the global is a definition written `ghost T`, a ghost constant.
    pub fn is_ghost(&self, id: GlobalId) -> bool {
        crate::read_set::note(|| crate::read_set::Read::Decl(id));
        self.marks_of(id).is_some_and(|marks| marks.ghost)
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
        self.touch(Touched::Global(id));
        if self.globals.get(id.index() as usize).is_none() {
            return Err(CoreError::BadId);
        }
        self.marks_mut(id)?.module = Some(module);
        Ok(())
    }

    /// The module the global is defined in, when the run said one.
    pub fn module(&self, id: GlobalId) -> Option<u32> {
        crate::read_set::note(|| crate::read_set::Read::Decl(id));
        self.marks_of(id).and_then(|marks| marks.module)
    }

    /// Marks a function as one the checker runs, because its result is
    /// written `constant U` (`lang.md` 2.15). The elaborator says so as it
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
        self.touch(Touched::Global(id));
        if self.globals.get(id.index() as usize).is_none() {
            return Err(CoreError::BadId);
        }
        self.marks_mut(id)?.runs_in_checker = true;
        Ok(())
    }

    /// True when the global is a function whose result is `constant U`.
    pub fn runs_in_checker(&self, id: GlobalId) -> bool {
        crate::read_set::note(|| crate::read_set::Read::Decl(id));
        self.marks_of(id).is_some_and(|marks| marks.runs_in_checker)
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
        self.touch(Touched::Global(id));
        if self.globals.get(id.index() as usize).is_none() {
            return Err(CoreError::BadId);
        }
        self.marks_mut(id)?.variadic = Some(fixed);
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
        self.touch(Touched::Global(id));
        if self.globals.get(id.index() as usize).is_none() {
            return Err(CoreError::BadId);
        }
        self.marks_mut(id)?.c_symbol = Some(symbol);
        Ok(())
    }

    /// The C symbol a declaration names after `=`, or `None` when it names
    /// none and its symbol is its name.
    pub fn c_symbol(&self, id: GlobalId) -> Option<Name> {
        crate::read_set::note(|| crate::read_set::Read::Decl(id));
        self.marks_of(id).and_then(|marks| marks.c_symbol)
    }

    /// How many binders of a declared C function stand before its `...`, or
    /// `None` when it was written with none.
    pub fn variadic(&self, id: GlobalId) -> Option<u32> {
        crate::read_set::note(|| crate::read_set::Read::Decl(id));
        self.marks_of(id).and_then(|marks| marks.variadic)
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
        self.touch(Touched::Global(id));
        self.touch(Touched::Global(cell.access));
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
        crate::read_set::note(|| crate::read_set::Read::Decl(id));
        self.statics.get(&id)
    }

    /// The cell of static memory that the global `id` is the access to.
    pub fn static_of_access(&self, id: GlobalId) -> Option<GlobalId> {
        crate::read_set::note(|| crate::read_set::Read::Decl(id));
        self.static_accesses.get(&id).copied()
    }

    /// Every cell of static memory, in the order they were declared.
    pub fn statics(&self) -> impl Iterator<Item = (GlobalId, &StaticCell)> {
        crate::read_set::note(|| crate::read_set::Read::Table(crate::read_set::Table::Statics));
        self.statics.iter().map(|(id, cell)| (*id, cell))
    }

    /// Gives a declared value whose type is a `Pointer(T)` its `Device`, a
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
        self.touch(Touched::Global(value));
        self.touch(Touched::Global(device));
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
        crate::read_set::note(|| crate::read_set::Read::Decl(value));
        self.devices.get(&value).copied()
    }

    /// The declared value that the global `device` is the `Device` of.
    pub fn value_of_device(&self, device: GlobalId) -> Option<GlobalId> {
        crate::read_set::note(|| crate::read_set::Read::Decl(device));
        self.device_values.get(&device).copied()
    }

    /// Every declared value that has a `Device`, with it, in the order the
    /// values were declared.
    pub fn devices(&self) -> impl Iterator<Item = (GlobalId, GlobalId)> {
        crate::read_set::note(|| crate::read_set::Read::Table(crate::read_set::Table::Devices));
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
    /// `lus_core::check::action::fill_actions`, `lus_elab::ctx::Ctx::declare_global`.
    pub fn set_action(&mut self, id: GlobalId) -> Result<(), CoreError> {
        self.touch(Touched::Global(id));
        self.marks_mut(id)?.action = true;
        Ok(())
    }

    /// Says whether a global is a lemma: its type ends, past its function
    /// types, in a claim, so evaluation never unfolds it (`lang.md` 1.5).
    /// Whoever writes the type of a global says so here.
    ///
    /// # Cost
    ///
    /// One write; the table grows to the global, so linear in the gap the
    /// first time it reaches a new global and constant after.
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::declare_global`, `lus_elab::top::zonk_global_ty`.
    pub fn set_lemma(&mut self, id: GlobalId, lemma: bool) -> Result<(), CoreError> {
        self.marks_mut(id)?.lemma = lemma;
        Ok(())
    }

    /// The rules of computation whose left side calls `head` (`lang.md`
    /// 1.5).
    ///
    /// # Cost
    ///
    /// A read of each global added since the last question, and of each
    /// that stated a rule and waited for its body; then one look in a table.
    pub fn rules_at(
        &self,
        store: &crate::store::TermStore,
        head: GlobalId,
    ) -> Vec<crate::rewrite::Rule> {
        self.rules.at(self, store, head)
    }

    /// True when the global is a lemma (`lang.md` 1.5).
    ///
    /// # Cost
    ///
    /// Constant time: one index.
    pub fn is_lemma(&self, id: GlobalId) -> bool {
        self.marks_of(id).is_some_and(|marks| marks.lemma)
    }

    /// Takes the global `id` out of the table of actions.
    ///
    /// # Cost
    ///
    /// Constant: one write.
    pub fn unset_action(&mut self, id: GlobalId) {
        self.touch(Touched::Global(id));
        if let Ok(marks) = self.marks_mut(id) {
            marks.action = false;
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
        self.touch(Touched::Global(id));
        self.marks_mut(id)?.compile = compile;
        Ok(())
    }

    /// How a global is compiled. A global no attribute was written on, and
    /// an id the signature does not hold, gives the default.
    ///
    /// # Cost
    ///
    /// Constant time: one index.
    pub fn compile(&self, id: GlobalId) -> Compile {
        crate::read_set::note(|| crate::read_set::Read::Decl(id));
        self.marks_of(id)
            .map(|marks| marks.compile)
            .unwrap_or_default()
    }

    /// Says whether a declared type of the library is objective, where its
    /// class alone does not say it (`lang.md` 3.8).
    pub fn set_objective(&mut self, id: GlobalId, objective: bool) {
        if let Ok(marks) = self.marks_mut(id) {
            marks.objective = Some(objective);
        }
    }

    /// Whether a declared type is objective, when the library says it by
    /// name.
    pub fn objective_by_name(&self, id: GlobalId) -> Option<bool> {
        crate::read_set::note(|| crate::read_set::Read::Decl(id));
        self.marks_of(id).and_then(|marks| marks.objective)
    }

    /// True when the global is an action.
    ///
    /// # Cost
    ///
    /// Constant time: one index.
    pub fn is_action(&self, id: GlobalId) -> bool {
        crate::read_set::note(|| crate::read_set::Read::Decl(id));
        self.marks_of(id).is_some_and(|marks| marks.action)
    }

    /// True when the signature holds an action. With none, every call of a
    /// definition whose arguments are closed is a term.
    ///
    /// # Cost
    ///
    /// Scans the whole table of actions: linear in the number of globals, on every
    /// call.
    pub fn has_actions(&self) -> bool {
        crate::read_set::note(|| crate::read_set::Read::Table(crate::read_set::Table::Actions));
        self.marks.iter().any(|marks| marks.action)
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
    /// `lus_core::eval::code_given_by`.
    pub fn code_binders(&self, id: GlobalId) -> Option<&[bool]> {
        crate::read_set::note(|| crate::read_set::Read::Decl(id));
        Some(
            self.code_binders
                .get(id.index() as usize)?
                .get()?
                .as_slice(),
        )
    }

    /// Keeps which binders of a global may hold a code address, with the
    /// reads that found it. It takes a shared borrow, as
    /// [`Signature::keep_class_formula`] does.
    pub fn keep_code_binders(&self, id: GlobalId, binders: Vec<bool>, reads: Kept) {
        if let Some(cell) = self.code_binders.get(id.index() as usize) {
            cell.keep(binders, reads);
        }
    }

    /// Which binders of a global hold their argument at `ghost`, when a call
    /// asked since the last change to the declarations.
    ///
    /// # Cost
    ///
    /// Constant time: one index and a read of the cell. It gives the slice and copies
    /// nothing.
    ///
    /// # Called by
    ///
    /// `lus_core::check::action::erased_part`.
    pub fn erased_binders(&self, id: GlobalId) -> Option<&[bool]> {
        crate::read_set::note(|| crate::read_set::Read::Decl(id));
        Some(
            self.erased_binders
                .get(id.index() as usize)?
                .get()?
                .as_slice(),
        )
    }

    /// Keeps which binders of a global hold their argument at `ghost`, as
    /// [`Signature::keep_code_binders`] keeps the others.
    pub fn keep_erased_binders(&self, id: GlobalId, binders: Vec<bool>, reads: Kept) {
        if let Some(cell) = self.erased_binders.get(id.index() as usize) {
            cell.keep(binders, reads);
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
        self.touch(Touched::TypeCon(id));
        self.type_cons.push(decl);
        self.forget_class_formulas();
        id
    }

    /// What is known about a type former.
    pub fn type_con(&self, id: TypeConId) -> Option<&TypeConDecl> {
        crate::read_set::note(|| crate::read_set::Read::TypeCon(id));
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
    /// `lus_core::zonk::zonk_type_con`.
    pub fn set_type_con_telescopes(
        &mut self,
        id: TypeConId,
        params: TelescopeId,
        indices: TelescopeId,
    ) -> Result<(), CoreError> {
        self.touch(Touched::TypeCon(id));
        let decl = self
            .type_cons
            .get_mut(id.index() as usize)
            .ok_or(CoreError::BadId)?;
        if id.index() < self.watch.type_cons {
            self.undo.push(Undo::TypeCon(id, decl.clone()));
        }
        decl.own_params = params;
        decl.own_indices = indices;
        self.forget_class_formulas();
        Ok(())
    }

    /// Gives a type former the level of its sort, once the end of its
    /// statement named the levels it made at the least they can be
    /// (`lang.md` 1.4).
    ///
    /// # Cost
    ///
    /// One lookup, and a clone of the declaration when it is older than the
    /// last mark.
    ///
    /// # Called by
    ///
    /// `lus_elab::generalize::close`.
    pub fn set_type_con_level(&mut self, id: TypeConId, level: LevelId) -> Result<(), CoreError> {
        self.touch(Touched::TypeCon(id));
        let decl = self
            .type_cons
            .get_mut(id.index() as usize)
            .ok_or(CoreError::BadId)?;
        if id.index() < self.watch.type_cons {
            self.undo.push(Undo::TypeCon(id, decl.clone()));
        }
        decl.own_level = level;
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
        self.touch(Touched::TypeCon(id));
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

    /// Sets the traces of the pairs of constructors of a type former
    /// (`lang.md` 3.3), which the checker finds once its constructors are
    /// added.
    ///
    /// # Cost
    ///
    /// As [`Signature::set_type_con_tagged`], and a move of the table.
    pub fn set_type_con_tags(
        &mut self,
        id: TypeConId,
        tags: Vec<Vec<Step>>,
    ) -> Result<(), CoreError> {
        self.touch(Touched::TypeCon(id));
        let decl = self
            .type_cons
            .get_mut(id.index() as usize)
            .ok_or(CoreError::BadId)?;
        if id.index() < self.watch.type_cons {
            self.undo.push(Undo::TypeCon(id, decl.clone()));
        }
        decl.tags = tags;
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
        self.touch(Touched::TypeCon(decl.type_con));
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
        self.touch(Touched::Ctor(id));
        self.forget_class_formulas();
        Ok(id)
    }

    /// What is known about a constructor.
    pub fn ctor(&self, id: CtorId) -> Option<&CtorDecl> {
        crate::read_set::note(|| crate::read_set::Read::Ctor(id));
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
    /// `lus_core::zonk::zonk_type_con`.
    pub fn set_ctor_telescopes(
        &mut self,
        id: CtorId,
        fields: TelescopeId,
        result_indices: Range<TermId>,
    ) -> Result<(), CoreError> {
        self.touch(Touched::Ctor(id));
        let decl = self
            .ctors
            .get_mut(id.index() as usize)
            .ok_or(CoreError::BadId)?;
        if id.index() < self.watch.ctors {
            self.undo.push(Undo::Ctor(id, *decl));
        }
        decl.own_fields = fields;
        decl.own_result_indices = result_indices;
        self.forget_class_formulas();
        Ok(())
    }

    /// Says where a constructor is visible (`lang.md` 2.9).
    ///
    /// # Cost
    ///
    /// One lookup and a write. It leaves the caches as they are.
    pub fn set_ctor_visible(&mut self, id: CtorId, visible: Visible) -> Result<(), CoreError> {
        self.touch(Touched::Ctor(id));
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

    /// The class formula of a type former, when one was computed since the
    /// last change to the formers.
    pub fn class_formula(&self, id: TypeConId) -> Option<&ClassFormula> {
        crate::read_set::note(|| crate::read_set::Read::TypeCon(id));
        self.formulas.get(id.index() as usize)?.get()
    }

    /// Keeps the class formula of a type former, with the reads that found
    /// it. It takes a shared borrow, so that a class can be asked for where
    /// evaluation only reads; a formula that is already there stays.
    pub fn keep_class_formula(&self, id: TypeConId, formula: ClassFormula, reads: Kept) {
        if let Some(cell) = self.formulas.get(id.index() as usize) {
            cell.keep(formula, reads);
        }
    }

    /// The class formula of a type former as a value held `tracked` reads
    /// it, when one was computed since the last change to the formers.
    pub fn held_formula(&self, id: TypeConId) -> Option<&ClassFormula> {
        crate::read_set::note(|| crate::read_set::Read::TypeCon(id));
        self.held_formulas.get(id.index() as usize)?.get()
    }

    /// Keeps the class formula of a type former as a value held `tracked`
    /// reads it, as [`Signature::keep_class_formula`] keeps the other.
    pub fn keep_held_formula(&self, id: TypeConId, formula: ClassFormula, reads: Kept) {
        if let Some(cell) = self.held_formulas.get(id.index() as usize) {
            cell.keep(formula, reads);
        }
    }

    /// The class formula of a type former with only what is known counted,
    /// when one was computed since the last change to the formers.
    pub fn known_formula(&self, id: TypeConId) -> Option<&ClassFormula> {
        crate::read_set::note(|| crate::read_set::Read::TypeCon(id));
        self.known_formulas.get(id.index() as usize)?.get()
    }

    /// Keeps the class formula of a type former with only what is known
    /// counted, as [`Signature::keep_class_formula`] keeps the other.
    pub fn keep_known_formula(&self, id: TypeConId, formula: ClassFormula, reads: Kept) {
        if let Some(cell) = self.known_formulas.get(id.index() as usize) {
            cell.keep(formula, reads);
        }
    }

    /// Empties every cached class formula, one cell for each type former.
    fn forget_class_formulas(&mut self) {
        self.rules.forget();
        self.formulas.clear();
        self.formulas
            .resize_with(self.type_cons.len(), Memo::default);
        self.held_formulas.clear();
        self.held_formulas
            .resize_with(self.type_cons.len(), Memo::default);
        self.known_formulas.clear();
        self.known_formulas
            .resize_with(self.type_cons.len(), Memo::default);
        self.forget_binder_classes();
    }

    /// Empties what is read off the class of the type of each binder of a
    /// global, one cell for each global.
    fn forget_binder_classes(&mut self) {
        // Whether a binder holds a code address is read off the class of
        // its type.
        self.code_binders.clear();
        self.code_binders
            .resize_with(self.globals.len(), Memo::default);
        // So is whether a binder holds its argument at `ghost`.
        self.erased_binders.clear();
        self.erased_binders
            .resize_with(self.globals.len(), Memo::default);
    }

    /// Empties every cached height, one cell for each global.
    fn forget_heights(&mut self) {
        self.heights.clear();
        self.heights.resize_with(self.globals.len(), Memo::default);
    }

    // ---- builtins ----------------------------------------------------------

    /// The names the checker treats specially.
    pub fn builtins(&self) -> &Builtins {
        &self.builtins
    }

    /// Writes each term, telescope, list and decided hole of the signature
    /// that stands past the mark of `tail` again from that mark: the store
    /// went back to the mark, and what a definition made that nothing reads
    /// is gone (`TermStore::cut_back`). The journal is not touched: the ids
    /// move and every term holds what it held, which is all a read sees.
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
            decl.own_params = tail.telescope(store, decl.own_params)?;
            decl.own_indices = tail.telescope(store, decl.own_indices)?;
        }
        for decl in &mut self.ctors {
            decl.own_fields = tail.telescope(store, decl.own_fields)?;
            decl.own_result_indices = tail.list(store, decl.own_result_indices, 0)?;
        }
        let mut equations = self.builtins.equations;
        for decided in equations.slots_mut() {
            if let Some(id) = *decided {
                *decided = Some(tail.decided(store, id)?);
            }
        }
        // Written back only where an id moved: a table a mark shares is
        // copied by the write, and most definitions move none of these.
        if equations != self.builtins.equations {
            self.builtins.make_mut().equations = equations;
        }
        Ok(())
    }

    /// The names the checker treats specially, to set them as the prelude and
    /// `fixed_integers.lus` are read. It empties every class formula: `Text`
    /// decides a class.
    ///
    /// # Cost
    ///
    /// [`Signature::forget_class_formulas`] on every call, even if the caller
    /// changes nothing: linear in the number of globals and type formers.
    /// A table a mark still shares is copied first, one slot for each name
    /// of [`Known`].
    ///
    /// # Called by
    ///
    /// `lus_elab::top::note_known`, `lus_elab::top::declare_first_root`.
    pub fn builtins_mut(&mut self) -> &mut Builtins {
        self.touch(Touched::Builtins);
        self.forget_class_formulas();
        self.builtins.make_mut()
    }

    /// The name of the value among the fields of a some-type, `self`
    /// (`lang.md` 2.3 and 2.13), once it is set, noted as a read of the table
    /// `some value`.
    pub fn some_value(&self) -> Option<Name> {
        crate::read_set::note(|| crate::read_set::Read::Table(crate::read_set::Table::SomeValue));
        self.some_value
    }

    /// Sets the name of the value among the fields of a some-type. It
    /// empties every class formula, as a change of the builtins does: a
    /// tuple type is told a some-type by this name.
    ///
    /// # Cost
    ///
    /// [`Signature::forget_class_formulas`]: linear in the number of globals
    /// and type formers.
    ///
    /// # Called by
    ///
    /// `lus_elab::ctx::Ctx::new`.
    pub fn set_some_value(&mut self, name: Name) {
        self.touch(Touched::Builtins);
        self.forget_class_formulas();
        self.some_value = Some(name);
    }

    // ---- going back --------------------------------------------------------

    /// The point the signature stands at now, for [`Signature::rewind`]. From
    /// here on a change to an entry that is already there is written down, so
    /// that the rewind can put back what it was.
    ///
    /// # Cost
    ///
    /// Shares the table of builtins, one count up, and reads a few lengths.
    /// Nothing is copied and no table is walked.
    ///
    /// # Called by
    ///
    /// `lus_core::eval::Cx::mark_signature`.
    pub fn mark(&mut self) -> SignatureMark {
        let mark = SignatureMark {
            globals: self.globals.len(),
            type_cons: self.type_cons.len(),
            ctors: self.ctors.len(),
            contexts: self.contexts.len(),
            lowest: self.lowest,
            builtins: self.builtins.clone(),
            some_value: self.some_value,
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
    /// Reads a few lengths, and compares the table of builtins only where the
    /// mark does not share it.
    ///
    /// # Called by
    ///
    /// `lus_core::eval::Cx::rewind_signature`.
    pub fn changed_since(&self, mark: &SignatureMark) -> bool {
        self.undo.len() != mark.undo
            || self.globals.len() != mark.globals
            || self.type_cons.len() != mark.type_cons
            || self.ctors.len() != mark.ctors
            || (!self.builtins.same(&mark.builtins) && self.builtins != mark.builtins)
            || self.some_value != mark.some_value
    }

    /// Takes back every entry added since `mark` and every change to an older
    /// one, the newest first, and the builtins as they were. Every class
    /// formula is computed again, as after any change.
    ///
    /// # Cost
    ///
    /// Pops one entry of `undo` for each change since `mark`. Then it runs `retain`
    /// over every table keyed by global, a walk of the whole table even when nothing
    /// was added, and calls [`Signature::forget_class_formulas`], which allocates
    /// four vectors with a cell for each global and type former. A rewind therefore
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
    /// `lus_core::eval::Cx::rewind_signature`.
    pub fn rewind(&mut self, mark: SignatureMark) {
        let mut bodies_changed = false;
        while self.undo.len() > mark.undo {
            let Some(undo) = self.undo.pop() else {
                break;
            };
            // What a rewind puts back is a write too: a mark taken before
            // the journal was opened takes back entries no write since
            // touched.
            self.touch(match &undo {
                Undo::Global(id, _) => Touched::Global(*id),
                Undo::TypeCon(id, _) => Touched::TypeCon(*id),
                Undo::Ctor(id, _) => Touched::Ctor(*id),
            });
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
        self.marks.truncate(mark.globals);
        self.rules.forget();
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
        self.formers
            .retain(|id, _| (id.index() as usize) < mark.type_cons);
        self.contexts.truncate(mark.contexts);
        self.lowest = mark.lowest;
        if !self.builtins.same(&mark.builtins) || self.some_value != mark.some_value {
            self.touch(Touched::Builtins);
        }
        self.builtins = mark.builtins;
        self.some_value = mark.some_value;
        self.forget_class_formulas();
        // A global that stays has a body that names only globals that stay,
        // so its height holds unless a body was put back.
        match bodies_changed {
            true => self.forget_heights(),
            false => self.heights.truncate(mark.globals),
        }
    }

    // ---- levels ------------------------------------------------------------

    /// Says which level is the lowest one (`lang.md` 1.4).
    pub fn set_lowest(&mut self, level: LevelId) {
        self.lowest = Some(level);
    }

    /// The lowest level, once the checker made it (`lang.md` 1.4).
    pub fn lowest(&self) -> Option<LevelId> {
        self.lowest
    }

    /// Keeps the level context of a block, and names it.
    ///
    /// # Cost
    ///
    /// Amortized constant time.
    pub fn add_context(&mut self, context: LevelContext) -> ContextId {
        self.contexts.push(context);
        ContextId::new(crate::count(self.contexts.len()).saturating_sub(1))
    }

    /// The first context of the block of the context `id` (`lang.md` 1.4):
    /// the contexts of the members of one block name one first context.
    ///
    /// # Cost
    ///
    /// Constant time.
    pub fn block_of(&self, id: ContextId) -> ContextId {
        self.context(id)
            .and_then(|context| context.block)
            .unwrap_or(id)
    }

    /// True where the contexts `one` and `other` are of members of one
    /// block: a mention of one inside the other stands at the block's own
    /// levels.
    ///
    /// # Cost
    ///
    /// Constant time.
    pub fn same_block(&self, one: ContextId, other: ContextId) -> bool {
        self.block_of(one) == self.block_of(other)
    }

    /// How many level contexts the signature holds.
    pub fn context_count(&self) -> u32 {
        crate::count(self.contexts.len())
    }

    /// The level context `id` names.
    ///
    /// # Cost
    ///
    /// Constant time.
    pub fn context(&self, id: ContextId) -> Option<&LevelContext> {
        self.contexts.get(id.index() as usize)
    }

    /// Says that the global `id` stands at the levels of the context
    /// `context`, the context of its block.
    pub fn set_context(&mut self, id: GlobalId, context: ContextId) {
        if let Ok(marks) = self.marks_mut(id) {
            marks.context = Some(context);
        }
    }

    /// The context of the block of the global `id`, when it is polymorphic
    /// in its levels.
    pub fn context_id(&self, id: GlobalId) -> Option<ContextId> {
        crate::read_set::note(|| crate::read_set::Read::Decl(id));
        self.marks_of(id).and_then(|marks| marks.context)
    }

    /// The level context of the global `id`, when it is polymorphic in its
    /// levels (`lang.md` 1.4).
    pub fn level_context(&self, id: GlobalId) -> Option<&LevelContext> {
        self.context(self.context_id(id)?)
    }

    /// Says that the former `id`, and its constructors, stand at the levels
    /// of the context `context`, the context of the block of `global`, the
    /// global of its statement.
    pub fn set_former_context(&mut self, id: TypeConId, global: GlobalId, context: ContextId) {
        self.formers.insert(id, (global, context));
    }

    /// The context of the block of the former `id`, when it has one.
    pub fn former_context_id(&self, id: TypeConId) -> Option<ContextId> {
        crate::read_set::note(|| crate::read_set::Read::TypeCon(id));
        self.formers.get(&id).map(|&(_, context)| context)
    }

    /// The level context a mention of the former `id`, or of one of its
    /// constructors, is read under, if it has one (`lang.md` 1.4).
    pub fn former_context(&self, id: TypeConId) -> Option<&LevelContext> {
        self.context(self.former_context_id(id)?)
    }

    /// The global of the statement of the former `id`, whose scheme a
    /// mention of the former is read under, if it has one: what a mark of
    /// such a mention marks a mention of (`lang.md` 1.4).
    pub fn former_global(&self, id: TypeConId) -> Option<GlobalId> {
        crate::read_set::note(|| crate::read_set::Read::TypeCon(id));
        self.formers.get(&id).map(|&(global, _)| global)
    }

    /// The formers whose statement is the global `global`, whose context
    /// they share.
    ///
    /// # Cost
    ///
    /// Linear in the formers that have a context.
    pub fn formers_of(&self, global: GlobalId) -> impl Iterator<Item = TypeConId> + '_ {
        self.formers
            .iter()
            .filter(move |(_, (of, _))| *of == global)
            .map(|(id, _)| *id)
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
        let globals = earlier.globals.len();
        let old_global = |id: &GlobalId| (id.index() as usize) < globals;
        let new = |found: Found| match found {
            Found::Global(id) => !old_global(&id),
            Found::Type(id) => id.index() as usize >= earlier.type_cons.len(),
            Found::Ctor(id) => id.index() as usize >= earlier.ctors.len(),
        };
        let (mine, theirs) = (&*self.builtins, &*earlier.builtins);
        let builtins = mine
            .found
            .iter()
            .zip(theirs.found.iter())
            .all(|(now, was)| set_since(*now, *was, new))
            && set_since(mine.first_root, theirs.first_root, |id| !old_global(&id))
            && set_since(mine.first_blocking, theirs.first_blocking, |id| {
                !old_global(&id)
            })
            && self.some_value == earlier.some_value
            && equations_extend(&mine.equations, &theirs.equations);
        builtins
            && self.globals.get(..globals) == Some(earlier.globals.as_slice())
            && self.marks.get(..globals) == Some(earlier.marks.as_slice())
            && self.type_cons.get(..earlier.type_cons.len()) == Some(earlier.type_cons.as_slice())
            && self.ctors.get(..earlier.ctors.len()) == Some(earlier.ctors.as_slice())
            && self.contexts.get(..earlier.contexts.len()) == Some(earlier.contexts.as_slice())
            && (earlier.lowest.is_none() || self.lowest == earlier.lowest)
            && same_keys_below(&self.statics, &earlier.statics, old_global)
            && same_keys_below(&self.static_accesses, &earlier.static_accesses, old_global)
            && same_keys_below(&self.devices, &earlier.devices, old_global)
            && same_keys_below(&self.device_values, &earlier.device_values, old_global)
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
    let (mut now, mut earlier) = (*now, *earlier);
    now.slots_mut()
        .zip(earlier.slots_mut())
        .all(|(now, was)| was.is_none() || now == was)
}

/// True when the two tables hold the same entries under the keys `old` says
/// are old.
fn same_keys_below<V: PartialEq>(
    now: &BTreeMap<GlobalId, V>,
    earlier: &BTreeMap<GlobalId, V>,
    old: impl Fn(&GlobalId) -> bool,
) -> bool {
    now.iter().filter(|(id, _)| old(id)).eq(earlier.iter())
}

lus_image::image_struct!(Compile { inline, cold });
lus_image::image_struct!(CtorDecl {
    name,
    type_con,
    own_fields,
    own_result_indices,
    number,
    visible
});
lus_image::image_struct!(GlobalDecl {
    name,
    ty,
    body,
    unfold,
    kind,
    id
});
lus_image::image_struct!(StaticCell { ty, value, access });
lus_image::image_struct!(TypeConDecl {
    name,
    own_params,
    own_indices,
    own_level,
    class,
    ctors,
    tagged,
    claim,
    tags
});
lus_image::image_enum!(GlobalKind { 0 = Def, 1 = Extern });
lus_image::image_enum!(Inlining { 0 = Default, 1 = Always, 2 = Never });
lus_image::image_enum!(Visible { 0 = Everywhere, 1 = Module(a0) });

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
            tags: Vec::new(),
            name: Name(name),
            own_params: empty,
            own_indices: empty,
            own_level: LevelId::new(0),
            class: None,
            claim: false,
            ctors: Vec::new(),
            tagged: None,
        })
    }

    fn a_ctor(type_con: TypeConId, store: &mut TermStore, name: u32) -> CtorDecl {
        CtorDecl {
            name: Name(name),
            type_con,
            own_fields: store.add_telescope(&[]),
            own_result_indices: Range::empty(),
            // A wrong number on purpose: `add_ctor` sets the right one.
            number: 99,
            visible: Visible::Everywhere,
        }
    }

    #[test]
    fn asking_whether_a_body_is_a_function_reads_that_alone() {
        use crate::read_set::{self, Derived, Read, Table};
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        let ty = a_term(&mut store);
        let inner = a_term(&mut store);
        let empty = store.add_telescope(&[]);
        let function = store.add(Term::Lam(empty, inner), Origin::CHECKER);
        let global = |signature: &mut Signature, body| {
            signature.add_global(GlobalDecl::new(
                Name(1),
                ty,
                body,
                Unfold::Transparent,
                GlobalKind::Def,
            ))
        };
        let lam = global(&mut signature, Some(function));
        let sort = global(&mut signature, Some(inner));
        let none = global(&mut signature, None);
        read_set::start();
        assert_eq!(signature.body_is_function(&store, lam), Some(true));
        assert_eq!(
            read_set::finish(),
            vec![
                Read::Table(Table::Names),
                Read::Derived(Derived::Function, lam)
            ]
        );
        assert_eq!(signature.body_is_function(&store, sort), Some(false));
        assert_eq!(signature.body_is_function(&store, none), None);
    }

    #[test]
    fn setting_a_body_twice_is_an_error_and_not_a_panic() {
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        let ty = a_term(&mut store);
        let body = a_term(&mut store);
        let other = a_term(&mut store);
        let id = signature.add_global(GlobalDecl::new(
            Name(1),
            ty,
            None,
            Unfold::Transparent,
            GlobalKind::Def,
        ));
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
        let older = signature.add_global(GlobalDecl::new(
            Name(1),
            ty,
            None,
            Unfold::Transparent,
            GlobalKind::Def,
        ));
        let nat = a_type(&mut signature, &mut store, 2);
        let zero = signature.add_ctor(a_ctor(nat, &mut store, 3)).ok();
        let mark = signature.mark();
        assert_eq!(signature.set_global_body(older, body), Ok(()));
        assert_eq!(signature.set_global_ty(older, body), Ok(()));
        let _ = signature.add_ctor(a_ctor(nat, &mut store, 4));
        let _ = a_type(&mut signature, &mut store, 5);
        signature
            .builtins_mut()
            .set(Known::PreludeNatural, Found::Type(nat));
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
        assert_eq!(signature.builtins().type_con(Known::PreludeNatural), None);
        // The body can be given again, as if nothing had happened.
        assert_eq!(signature.set_global_body(older, body), Ok(()));
    }

    #[test]
    fn the_journal_holds_every_entry_a_write_or_a_rewind_changed() {
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        let nat = a_type(&mut signature, &mut store, 1);
        let zero = signature
            .add_ctor(a_ctor(nat, &mut store, 2))
            .expect("the type is there");
        let empty = store.add_telescope(&[]);
        // A mark older than the journal: what the rewind puts back was
        // changed by writes the journal did not see.
        let mark = signature.mark();
        signature
            .builtins_mut()
            .set(Known::PreludeNatural, Found::Type(nat));
        assert_eq!(signature.set_type_con_tagged(nat, 1), Ok(()));
        signature.open_journal();
        assert_eq!(signature.set_type_con_telescopes(nat, empty, empty), Ok(()));
        assert_eq!(
            signature.set_ctor_telescopes(zero, empty, Range::empty()),
            Ok(())
        );
        assert_eq!(
            signature.take_journal(),
            vec![Touched::TypeCon(nat), Touched::Ctor(zero)]
        );
        signature.open_journal();
        signature.rewind(mark);
        assert_eq!(
            signature.take_journal(),
            vec![
                Touched::Ctor(zero),
                Touched::TypeCon(nat),
                Touched::TypeCon(nat),
                Touched::Builtins
            ]
        );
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
        signature.keep_class_formula(nat, ClassFormula::Constant(Class::Many), None);
        assert_eq!(
            signature.class_formula(nat),
            Some(&ClassFormula::Constant(Class::Many))
        );
        // A formula that is there stays when another one is offered.
        signature.keep_class_formula(nat, ClassFormula::Constant(Class::One), None);
        assert_eq!(
            signature.class_formula(nat),
            Some(&ClassFormula::Constant(Class::Many))
        );
        // A new constructor may add a field of another class.
        let _ = signature.add_ctor(a_ctor(nat, &mut store, 2));
        assert_eq!(signature.class_formula(nat), None);
        // A former the signature does not hold keeps nothing.
        signature.keep_class_formula(TypeConId::new(7), ClassFormula::Constant(Class::Zero), None);
        assert_eq!(signature.class_formula(TypeConId::new(7)), None);
    }

    #[test]
    fn a_new_former_forgets_every_formula() {
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        let first = a_type(&mut signature, &mut store, 1);
        signature.keep_class_formula(first, ClassFormula::Constant(Class::Zero), None);
        let second = a_type(&mut signature, &mut store, 2);
        // The first may mention the second through a parameter, and nothing
        // tells the signature it does not.
        assert_eq!(signature.class_formula(first), None);
        signature.keep_class_formula(second, ClassFormula::Constant(Class::One), None);
        assert_eq!(
            signature.class_formula(second),
            Some(&ClassFormula::Constant(Class::One))
        );
    }

    #[test]
    fn a_type_or_the_builtins_forget_every_formula_and_a_first_body_the_binders() {
        let mut store = TermStore::new();
        let mut signature = Signature::new();
        let nat = a_type(&mut signature, &mut store, 1);
        let ty = a_term(&mut store);
        let id = signature.add_global(GlobalDecl::new(
            Name(2),
            ty,
            None,
            Unfold::Transparent,
            GlobalKind::Def,
        ));
        let kept = ClassFormula::Constant(Class::One);
        signature.keep_class_formula(nat, kept.clone(), None);
        signature.keep_code_binders(id, vec![true], None);
        let body = a_term(&mut store);
        assert_eq!(signature.set_global_body(id, body), Ok(()));
        // A formula that read the global without its body was not kept.
        assert_eq!(signature.class_formula(nat), Some(&kept));
        assert_eq!(signature.code_binders(id), None);
        let other = a_term(&mut store);
        assert_eq!(signature.set_global_ty(id, other), Ok(()));
        assert_eq!(signature.class_formula(nat), None);
        signature.keep_class_formula(nat, kept.clone(), None);
        signature
            .builtins_mut()
            .set(Known::EffectsText, Found::Global(id));
        assert_eq!(signature.class_formula(nat), None);
        // A body refused keeps what is there.
        signature.keep_class_formula(nat, kept.clone(), None);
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
            signature.add_global(GlobalDecl::new(
                Name(1),
                ty,
                None,
                Unfold::Transparent,
                GlobalKind::Extern,
            ))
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
            signature.add_global(GlobalDecl::new(
                Name(1),
                ty,
                None,
                Unfold::Transparent,
                GlobalKind::Extern,
            ))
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
            signature.add_global(GlobalDecl::new(
                Name(1),
                ty,
                None,
                Unfold::Transparent,
                GlobalKind::Extern,
            ))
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
        assert_eq!(decl.map(|d| d.own_params), Some(params));
        assert_eq!(decl.map(|d| d.own_indices), Some(indices));
        // The name, the level and the constructors are what they were.
        assert_eq!(decl.map(|d| d.name), Some(Name(1)));
        assert_eq!(decl.map(|d| d.own_level), Some(LevelId::new(0)));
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
        let decl = GlobalDecl::new(Name(1), ty, None, Unfold::Transparent, GlobalKind::Def);
        let old = earlier.add_global(decl);
        let mut later = earlier.clone();
        let new = later.add_global(decl);
        assert_eq!(later.set_action(new), Ok(()));
        later
            .builtins_mut()
            .set(Known::PreludeNatural, Found::Global(new));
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
            .set(Known::PreludeNatural, Found::Global(old));
        assert!(!named.extends(&earlier));
    }
}
