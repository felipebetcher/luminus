//! The kernel: a second checker over the core. It takes the core terms and
//! the answers the checker gave about them (the kind of each definition,
//! what may not end, the actions, positive parameters, the branches of every
//! `match`, the evidence of every decided hole) and says yes or no. It
//! infers nothing.
//!
//! It is trusted after the checker, and it shares no code with the checker's
//! evaluation, conversion or passes: it reads the core as data only. Where
//! a rule gives a goal to the arithmetic of 3.1 and no hole stands for it,
//! the decision procedure proposes a certificate and the kernel's own
//! checker of certificates runs it. A
//! definition the checker accepted and the kernel refuses is a bug in the
//! compiler, never an error of the program.

#![forbid(unsafe_code)]

pub mod action;
pub mod arith;
pub mod atomic;
pub mod cells;
pub mod class;
pub mod contents;
pub mod conv;
pub mod depth;
pub mod ending;
pub mod eval;
pub mod forms;
pub mod lends;
pub mod level;
pub mod marks;
pub mod matching;
pub mod objective;
pub mod positivity;
pub mod size;
pub mod strict;
pub mod typing;
pub mod value;

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use lus_core::check::CheckInfo;
use lus_core::ids::{CtorId, GlobalId, LetId, Lvl, MatchId, Name, Origin, TermId, TypeConId};
use lus_core::signature::Signature;
use lus_core::store::TermStore;
use lus_core::term::SortClass;

/// Why the kernel refused a definition: the term it stopped at, the global
/// that term belongs to, and the reason.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Refusal {
    /// The term the kernel stopped at, as the elaborator numbered its place.
    pub origin: Origin,
    /// The global whose check stopped.
    pub global: GlobalId,
    /// Why it stopped.
    pub why: Why,
}

/// The reason of a refusal. There is one case for each rule the kernel checks,
/// so a refusal says which rule a definition broke.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Why {
    /// The rule this refusal comes from is not checked by the kernel yet.
    NotBuilt,
    /// A limit of depth, of steps or of size was reached. A program the kernel
    /// cannot finish is not one it said yes to.
    Limit,
    /// A term that cannot be: an id the store does not hold, a variable out of
    /// scope, a list of the wrong length.
    Malformed,
    /// A metavariable reached the kernel; the core it reads is fully explicit.
    Meta,
    /// A definition is mentioned before it has a body, and it is not an
    /// `extern` or an `axiom`.
    NoBody,
    /// A call gives a function a number of arguments other than its binders.
    Arity,
    /// A type does not convert with the type its place asks for.
    Mismatch,
    /// A `match` evaluated on a constructor that none of its branches takes.
    NoBranch,
    /// The branches of a `match` are not exactly the constructors that fit
    /// (`lang.md` 2.6), in constructor order. It names the constructor.
    Coverage(CtorId),
    /// A decided hole carries no evidence (`lang.md` section 3).
    Unproved,
    /// The evidence of a decided hole does not prove its goal: a certificate
    /// that does not refute the negation (`lang.md` 3.1), a `Lex` case that
    /// does not owe what it says, or a `NoSize` goal whose type has a size
    /// (3.3).
    Evidence,
    /// The universe levels form a cycle through a strict step (`lang.md` 1.4).
    Universe,
    /// A type former is mentioned where it is not strictly positive, or a
    /// parameter is used against its entry in the table of positive
    /// parameters (`lang.md` 2.4). It names the constructor and its field.
    Positivity {
        /// The constructor whose field breaks the rule.
        ctor: CtorId,
        /// The number of the field in the constructor's telescope.
        field: u32,
    },
    /// A recursive call is not on a piece of a parameter, a self name is used
    /// as a value, or a loop calls its name where the rules of `lang.md` 2.8
    /// and 2.14 do not let it.
    Recursion,
    /// The table of what may not end is wrong at this entry, or an opaque
    /// loop stands in a definition the table says ends, or a tracked function
    /// may not end (`lang.md` 2.8).
    Ending(GlobalId),
    /// A call that is no term stands where no code is: in a type, in a
    /// binding written `0`, as an argument held at `0`, in an erased
    /// function; or a call of what runs, or an operation on a cell, stands
    /// in a tracked function, which emits no code (rule 6 of `lang.md` 1.3,
    /// 2.5).
    Action,
    /// The table of actions is wrong at this entry: it names a definition
    /// that neither its type nor its body makes an action, or leaves out one
    /// that they do (rule 6 of `lang.md` 1.3).
    Actions(GlobalId),
    /// The uses of a binder do not fit the class of its type (`lang.md` 1.1,
    /// 2.10).
    Marks,
    /// An erased definition, or a `0 function` that runtime code may not call,
    /// is mentioned in a runtime position, or a `0 function` stands there as a
    /// value (`lang.md` 1.2, 2.2). A `0` binder used at
    /// runtime is `Why::Marks`.
    ErasedUse,
    /// A `match` at runtime takes apart an erased value, and rule 5 of
    /// `lang.md` 1.3 does not allow it.
    ErasedMatch,
    /// The table of kinds does not follow the type: it calls erased a
    /// definition whose type says it runs or that may not end, it says a
    /// definition runs whose type says it is erased (a result of class `0` or
    /// a type, or a `0 function`) and that ends, or it and the type disagree
    /// on whether a function is tracked (`lang.md` 1.2, 2.8).
    Erased,
    /// A class written in the core does not fit the type it stands on: `1 T`
    /// on a type of class `0` or `1`, `tracked T` on a type of class `*` or
    /// `tracked`, a binder of a `0 function` whose type is used once and
    /// that does not write its `0`, `* type` over an owned field, a tuple
    /// type written other than `0`, a type given for `c Type` that is not of
    /// class `c` (the body of a lambda included), a `Ptr` into static memory
    /// over a content that is not copyable, or a function type said to run
    /// with no `mut` parameter (`lang.md` 1.2, 1.3, 2.4, 2.5, 2.10, 2.13).
    Class,
    /// A lambda or a local function mentions at runtime a variable of class
    /// `1` or `*` bound outside it (`lang.md` 2.5).
    Capture,
    /// A key is given, at a call that runs, a term that mentions a runtime
    /// variable (`lang.md` 2.3, 2.15).
    Key,
    /// A `const` whose term is not closed, is stuck, or does not compute to
    /// the value form it carries; or a key given, at a call that runs, a
    /// closed term that is neither a value form nor such a `const`
    /// (`lang.md` 2.15).
    Const,
    /// A place names no cell where one is needed, a read or a write goes to
    /// a place that only names an allocation, or a twin keyed by an index is
    /// made where nothing decides that index apart from the index of another
    /// twin of the same array (`lang.md` 2.10, 3.1).
    Cell,
    /// A write, or a twin, gives a cell a type of another layout than the one
    /// it has: the same type once the erased indices are removed, with the
    /// lengths of arrays decided equal (`lang.md` 4.6).
    Layout,
    /// A cell is written, or lent to be written, while a live value cites it
    /// or a cell that overlaps it (`lang.md` 4.6, "The rule").
    LendWrite,
    /// A cell is read, or lent to be read, while a live writer cites it or a
    /// cell that overlaps it (`lang.md` 4.6, "The rule").
    LendRead,
    /// A cell is moved or consumed while a live value cites it or a cell that
    /// overlaps it (`lang.md` 4.6, "The rule").
    LendMove,
    /// The allocation behind a pointer is given away, and may be freed, while
    /// a live value cites it or a cell that overlaps it (`lang.md` 4.6, "The
    /// rule").
    LendFree,
    /// The arguments of one call lend a cell, or a cell that overlaps it, to
    /// more than one of them and one is a writer, or one reads what another
    /// writes (`lang.md` 4.6, "The rule").
    LendAlias,
    /// A lend of a local is returned, stored in what leaves the block, or
    /// passed on to the next turn of a loop, and outlives the local; or a
    /// field of a record that moves lends a cell an earlier field holds
    /// inline (`lang.md` 4.6, "Alive", "A lend into the same value").
    LendScope,
    /// A cell is written, lent to be written, or moved out of through a
    /// reader (`lang.md` 4.6, "The body").
    LendReader,
    /// A writer is used whole, stored, returned or passed on, more than once
    /// on a path (`lang.md` 4.6, "The types").
    LendUnique,
    /// The cell a `Mut` parameter lends is freed or stored by the body: it is
    /// the caller's (`lang.md` 4.6, "The body").
    LendCaller,
    /// A twin is bound to what no operation beside it prescribes, or an
    /// operation on a cell is not followed by the twin it prescribes
    /// (`lang.md` 2.10).
    Twin,
    /// A cell is read while its content is not decided full, written while
    /// a linear content is not decided empty, or a field of it is written
    /// while the record is not decided full (`lang.md` 2.10).
    Content,
    /// A cell dies at its `}` holding a linear content (`lang.md` 2.10).
    Dies,
    /// A `Ptr(T, stack)` leaves its frame: stored, returned, made a loop
    /// state or passed to a tail call (`lang.md` 4.2).
    Frame,
    /// The frame mark of the cell of a local stands where no end of that
    /// cell takes it, the binder of the cell is used other than through its
    /// fields, or an end takes what no binding of a cell gave (`lang.md`
    /// 2.10).
    FrameMark,
    /// The cell of a local ends, or a record is mended to another content
    /// than its shell has, with an access that is not whole (`lang.md`
    /// 2.10).
    Whole,
    /// An access is cut by field that is to no record, or whose content is
    /// neither `.Uninit` nor `.Init` (`lang.md` 2.10).
    Cut,
    /// A mend is given a content that is neither `.Uninit` nor `.Init`, or a
    /// piece that is not what the cut of its content gives for that field:
    /// another address, another part, another content, or another token
    /// (`lang.md` 2.10).
    Mend,
    /// An access below part 1 is cut or mended whose content holds a token
    /// with no part (`lang.md` 2.10, 3.7).
    NoPart,
    /// Something that runs stands while the `Opened` of an `.Atomic` or a
    /// `.Sequential` invariant is held, other than one atomic instruction:
    /// a second instruction, another call that runs, a `match` on a value in
    /// the program, a loop, a read or a write of a cell, or the frame of a
    /// local cell (`lang.md` 4.8).
    Atomic,
}

impl fmt::Display for Why {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        let text = match self {
            Why::NotBuilt => "the kernel does not check this rule yet",
            Why::Limit => "the kernel reached one of its limits of depth, steps or size",
            Why::Malformed => "this term is malformed",
            Why::Meta => "an unknown of the elaborator reached the kernel",
            Why::NoBody => "a definition is used before it has a body",
            Why::Arity => "a call gives a function the wrong number of arguments",
            Why::Mismatch => "the type of this term is not the type its place asks for",
            Why::NoBranch => "a match has no branch for the constructor it is given",
            Why::Coverage(_) => "the branches of a match are not exactly the constructors that fit",
            Why::Unproved => "a decided hole carries no evidence",
            Why::Evidence => "the evidence of a decided hole does not prove its goal",
            Why::Universe => "the universe levels form a cycle",
            Why::Positivity { .. } => "a type is mentioned where it is not strictly positive",
            Why::Recursion => "a recursive call or a loop call breaks the rules of recursion",
            Why::Ending(_) => "the table of what may not end is wrong for this definition",
            Why::Action => "a call that is no term stands where no code is",
            Why::Actions(_) => "the table of actions is wrong for this definition",
            Why::Marks => "the uses of a binder do not fit the class of its type",
            Why::ErasedUse => "something erased is used at runtime",
            Why::ErasedMatch => "a match at runtime takes apart an erased value",
            Why::Erased => "the table of kinds does not follow the type of this definition",
            Why::Class => "a class written on a type does not fit the type",
            Why::Capture => "a function mentions a runtime variable from outside it",
            Why::Key => "a key is given a term that is not closed",
            Why::Const => "a constant is not a value form its term computes to",
            Why::Cell => "a place names no cell, or a twin of a cell cannot be told apart",
            Why::Layout => "a cell is given a type of another layout",
            Why::LendWrite => "a cell is written while a lend of it is still alive",
            Why::LendRead => "a cell is read while a writer of it is still alive",
            Why::LendMove => "a cell is moved while a lend of it is still alive",
            Why::LendFree => "an allocation is given away while a lend of it is still alive",
            Why::LendAlias => "the arguments of one call lend a cell to a writer and to another",
            Why::LendScope => "a lend of a local outlives it",
            Why::LendReader => "a cell is written or moved out of through a reader",
            Why::LendUnique => "a writer is used whole more than once",
            Why::LendCaller => "the caller's cell of a writer parameter is freed or stored",
            Why::Twin => "a twin holds what no operation on its cell prescribes",
            Why::Content => {
                "a cell is read empty, written full, or a field of it written while empty"
            }
            Why::Dies => "a cell dies holding a linear content",
            Why::Frame => "a stack address leaves its frame",
            Why::FrameMark => "the frame mark of a cell is used other than by the end of that cell",
            Why::Whole => "a cell ends or a record changes with an access that is not whole",
            Why::Cut => "an access is cut that is to no record, or whose content is not known",
            Why::Mend => "a mend is given a piece that the cut of its content does not give",
            Why::NoPart => "a content that holds a token with no part is cut below part 1",
            Why::Atomic => "more than one instruction runs while an atomic invariant is open",
        };
        out.write_str(text)
    }
}

/// What one run of the kernel reads and keeps: the core, the checker's
/// answers, the level graph over the whole program, and the state of the one
/// global being checked.
pub struct Kernel<'a> {
    /// Every term of the program.
    pub store: &'a TermStore,
    /// The top level of the program.
    pub signature: &'a Signature,
    /// The answers of the checker that the kernel checks.
    pub info: &'a CheckInfo,
    /// The kernel's own level graph. It spans the whole program, since a
    /// global's levels are the same at every use.
    pub levels: level::Graph,
    /// What `whnf` has computed, for the global being checked only.
    pub cache: eval::Cache,
    /// The global being checked, which every refusal names.
    pub global: GlobalId,
    /// The class of each type former as a formula over its parameters, for
    /// the formers asked about so far. It reads the signature only, which the
    /// kernel never changes, so it holds for the whole run.
    pub formulas: class::Formulas,
    /// What typing learned in each branch of a `match`: the locals the
    /// branch defines, by the body of the branch and the depth of the context
    /// it stands in. The rules of recursion read it, since an equation of
    /// indices can make a variable a piece (`lang.md` 2.6, 2.8).
    pub refinements: Refinements,
    /// The tracked functions typing met, each with the global it stands in
    /// and the context it was typed in. The check of uses counts the body of
    /// each, wherever it stands (`lang.md` 2.5).
    pub tracked_functions: Vec<(GlobalId, TermId, typing::Context)>,
    /// The bindings with nothing written whose value typing found to be a
    /// call that is no term: each stands in code whatever the class of what
    /// it gives (rule 6 of `lang.md` 1.3).
    pub code_bindings: BTreeSet<LetId>,
    /// The `match`es being checked where a sort with a class is expected,
    /// each with that class: every branch of one is checked against the
    /// sort (`lang.md` 1.3, rule 2). An entry stands while its `match` is
    /// checked.
    pub sorts_asked: BTreeMap<MatchId, SortClass>,
    /// The equations about the length of a list that the library was asked
    /// for so far, each with whether it states it (`lang.md` 2.10). It reads
    /// the signature only, so it holds for the whole run.
    pub laws: BTreeMap<cells::Law, bool>,
    /// True of the name of the value among the fields of a some-type, `self`
    /// (`lang.md` 2.3, 2.13). The core carries a name as a number, and what
    /// made the terms knows its text.
    pub some_value: &'a dyn Fn(Name) -> bool,
    /// The declarations of the library the kernel reads and the signature
    /// has no entry for.
    pub named: Named,
}

/// The declarations of the library that a rule of the kernel reads and the
/// signature has no entry for. Each is told to the kernel by what made the
/// terms, as the name of `self` is, and a rule that needs one that is not
/// told does not fire: the length of a `take` that is not decided to fit is
/// the length of any list, and `align(T)` and the size of an integer of
/// another width than that of `u64` are atoms.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Named {
    /// `length_take_any` of the prelude: the length of a `take`, with no
    /// premise (`lang.md` 2.10).
    pub length_take_any: Option<GlobalId>,
    /// `align` of `memory.lus`, the alignment of a type in bytes
    /// (`lang.md` 2.10).
    pub align: Option<GlobalId>,
    /// `Integer` of `machine.lus`, the former of the type of a sign and a
    /// width (`lang.md` 2.11).
    pub integer: Option<GlobalId>,
    /// The four widths of `machine.lus`, in order: 8, 16, 32 and 64 bits.
    pub widths: [Option<CtorId>; 4],
    /// `Byte` of `bytes.lus`, one byte (`lang.md` 2.10).
    pub byte: Option<GlobalId>,
    /// `Unaligned` of `bytes.lus`: a type at alignment 1 (`lang.md`
    /// section 5).
    pub unaligned: Option<GlobalId>,
}

/// The answer of a kernel that was told no name: no field is the value of a
/// some-type, so every tuple type in a cell is a record. It is what a kernel
/// made to ask one rule of a term starts with; a program is checked by
/// [`check_named`], which is told the name.
fn no_name(_: Name) -> bool {
    false
}

/// The locals each branch of a `match` defines, as typing found them: by the
/// body of the branch and the depth of its context, each local by level with
/// the value it is defined to.
pub type Refinements = BTreeMap<(TermId, Lvl), Vec<(Lvl, value::Value)>>;

impl<'a> Kernel<'a> {
    /// A kernel over this program, before any global is checked.
    pub fn new(store: &'a TermStore, signature: &'a Signature, info: &'a CheckInfo) -> Self {
        Kernel {
            store,
            signature,
            info,
            levels: level::Graph::new(),
            cache: eval::Cache::new(),
            global: GlobalId::new(0),
            formulas: BTreeMap::new(),
            refinements: BTreeMap::new(),
            tracked_functions: Vec::new(),
            code_bindings: BTreeSet::new(),
            sorts_asked: BTreeMap::new(),
            laws: BTreeMap::new(),
            some_value: &no_name,
            named: Named::default(),
        }
    }

    /// The same kernel, told the declarations of the library the signature
    /// has no entry for.
    #[must_use]
    pub fn knowing(mut self, named: Named) -> Self {
        self.named = named;
        self
    }

    /// The same kernel, told which name is `self`, the value among the
    /// fields of a some-type (`lang.md` 2.3).
    #[must_use]
    pub fn naming(mut self, some_value: &'a dyn Fn(Name) -> bool) -> Self {
        self.some_value = some_value;
        self
    }

    /// A refusal of the global being checked, at `origin`.
    pub fn refuse(&self, origin: Origin, why: Why) -> Refusal {
        Refusal {
            origin,
            global: self.global,
            why,
        }
    }

    /// A refusal of the global being checked, at the place of `term`. A term
    /// the store does not hold stands at no place.
    pub fn refuse_at(&self, term: TermId, why: Why) -> Refusal {
        let origin = self.store.origin(term).unwrap_or(Origin::CHECKER);
        self.refuse(origin, why)
    }
}

/// Checks the globals of a program, in the order the elaborator checked them,
/// against the core and the answers of the checker. It gives every refusal,
/// at most one for each global and in the order of `globals`, or nothing when
/// the kernel says yes.
///
/// Each global goes through typing (with its `match`es, holes and joins, and
/// the type former it is bound to, whose class is checked there), then
/// positivity and ending, its entry in the table of actions, then the uses of
/// every binder by class, the rule of an atomic invariant and the rule of
/// lends, and stops at its first refusal. Typing runs over every global before the
/// rest, since the rules of recursion of a cycle read what typing learned in
/// the branches of each of its members. The levels of the whole program are
/// checked once, after every global, since a cycle of levels may pass
/// through several definitions (`lang.md` 1.4).
///
/// `some_value` says which name is `self`: a tuple type whose last field has
/// that name and whose other fields are erased is a some-type, and any other
/// tuple type is a record (`lang.md` 2.3, 2.10, 2.13). No field of the
/// source has that name, and the core carries a name as a number, so what
/// made the terms says which number it is. It is the one way in: a kernel
/// that was told no name would read a some-type as a record.
pub fn check_named(
    store: &TermStore,
    signature: &Signature,
    info: &CheckInfo,
    globals: &[GlobalId],
    some_value: &dyn Fn(Name) -> bool,
) -> Result<(), Vec<Refusal>> {
    check_knowing(
        store,
        signature,
        info,
        globals,
        some_value,
        Named::default(),
    )
}

/// [`check_named`], by a kernel told the declarations of the library the
/// signature has no entry for ([`Named`]).
pub fn check_knowing(
    store: &TermStore,
    signature: &Signature,
    info: &CheckInfo,
    globals: &[GlobalId],
    some_value: &dyn Fn(Name) -> bool,
    named: Named,
) -> Result<(), Vec<Refusal>> {
    let mut kernel = Kernel::new(store, signature, info)
        .naming(some_value)
        .knowing(named);
    let mut refusals: Vec<Refusal> = Vec::new();
    let refused = |refusals: &[Refusal], id: GlobalId| refusals.iter().any(|r| r.global == id);
    // Typing comes first for every global: the rules of recursion of a cycle
    // read what typing learned in the branches of every member of it.
    for &id in globals {
        if refused(&refusals, id) {
            continue;
        }
        if let Err(refusal) = check_types(&mut kernel, id) {
            refusals.push(refusal);
        }
    }
    let cycles = cycles_of(&kernel, globals, &mut refusals);
    for &id in globals {
        if refused(&refusals, id) {
            continue;
        }
        if let Err(refusal) = check_rest(&mut kernel, &cycles, id) {
            refusals.push(refusal);
        }
    }
    for refusal in check_unreached(&mut kernel, globals) {
        if !refused(&refusals, refusal.global) {
            refusals.push(refusal);
        }
    }
    kernel.cache.clear();
    if let Err(refusal) = level::check_levels(&kernel)
        && !refused(&refusals, refusal.global)
    {
        refusals.push(refusal);
    }
    if refusals.is_empty() {
        return Ok(());
    }
    // A refusal of the levels is found last, so the list is put back in the
    // order of `globals`; the sort is stable, and a global given twice
    // counts at its first place.
    let place = |id: GlobalId| globals.iter().position(|g| *g == id).unwrap_or(usize::MAX);
    refusals.sort_by_key(|refusal| place(refusal.global));
    Err(refusals)
}

/// The cycles of the globals, found once. A global whose body the store does
/// not hold is refused here and left out, so that the others are still
/// checked.
fn cycles_of(kernel: &Kernel, globals: &[GlobalId], refusals: &mut Vec<Refusal>) -> ending::Cycles {
    let mut kept: Vec<GlobalId> = globals.to_vec();
    loop {
        match ending::Cycles::of(kernel, &kept) {
            Ok(cycles) => return cycles,
            Err(refusal) => {
                let before = kept.len();
                kept.retain(|id| *id != refusal.global);
                refusals.push(refusal);
                if kept.len() == before {
                    // The refusal named no global of the list: nothing more
                    // can be left out, and no cycle is known.
                    return ending::Cycles::default();
                }
            }
        }
    }
}

/// Typing of one global (its `match`es, holes and joins included), and of the type
/// former it is bound to with its constructors.
fn check_types(kernel: &mut Kernel, id: GlobalId) -> Result<(), Refusal> {
    typing::check_global(kernel, id)?;
    let Some(type_con) = bound_type_con(kernel, id) else {
        return Ok(());
    };
    kernel.global = id;
    typing::check_type_con(kernel, type_con)?;
    let ctors = kernel
        .signature
        .type_con(type_con)
        .map(|decl| decl.ctors.clone())
        .unwrap_or_default();
    for ctor in ctors {
        typing::check_ctor(kernel, ctor)?;
    }
    Ok(())
}

/// Positivity, recursion and ending, the table of actions, then marks, what
/// stands while an atomic invariant is open, then lends, of one global that
/// typing accepted. It stops at the first refusal.
fn check_rest(kernel: &mut Kernel, cycles: &ending::Cycles, id: GlobalId) -> Result<(), Refusal> {
    kernel.global = id;
    kernel.cache.clear();
    if let Some(type_con) = bound_type_con(kernel, id) {
        let checked = positivity::check_positivity(kernel, type_con);
        kernel.cache.clear();
        checked?;
    }
    let ended = ending::check_ending(kernel, cycles, id);
    kernel.cache.clear();
    ended?;
    ending::check_declared(kernel, id)?;
    if let Some(type_con) = bound_type_con(kernel, id) {
        ending::check_former_ending(kernel, type_con)?;
    }
    let acted = action::check_action(kernel, cycles, id);
    kernel.cache.clear();
    acted?;
    marks::check_marks(kernel, id)?;
    atomic::check_atomic(kernel, id)?;
    lends::check_lends(kernel, id, cycles.cycle(id))?;
    contents::check_contents(kernel, id, cycles.cycle(id))
}

/// Checks every type former that no global is bound to, in id order, as a
/// bound one is checked: its telescopes, its constructors and its positivity.
/// A `type` with no self name that is not the value of a definition has no
/// global of its own. Each refusal names the first global of `globals` whose
/// type or body mentions the former, or the first global when none does.
///
/// A former that belongs to a definition left out of `globals` is left out
/// with it: one bound to such a global, or one that only such globals
/// mention. A definition with an error is not given to the kernel, and its
/// types are part of it (`lang.md` section 8: one definition, one error).
/// With no global there is nothing to name, and nothing is checked.
fn check_unreached(kernel: &mut Kernel, globals: &[GlobalId]) -> Vec<Refusal> {
    let Some(&first) = globals.first() else {
        return Vec::new();
    };
    let signature = kernel.signature;
    let all: Vec<GlobalId> = (0..signature.global_count()).map(GlobalId::new).collect();
    let bound: BTreeSet<TypeConId> = all
        .iter()
        .filter_map(|id| bound_type_con(kernel, *id))
        .collect();
    let unbound: Vec<TypeConId> = (0..signature.type_con_count())
        .map(TypeConId::new)
        .filter(|id| !bound.contains(id))
        .collect();
    if unbound.is_empty() {
        return Vec::new();
    }
    let given: BTreeSet<GlobalId> = globals.iter().copied().collect();
    let mentioned: Vec<(GlobalId, BTreeSet<TypeConId>)> = all
        .iter()
        .map(|id| (*id, mentions(kernel.store, signature, *id).formers))
        .collect();
    let mut refusals = Vec::new();
    for type_con in unbound {
        let by_given = globals.iter().find(|id| {
            mentioned
                .iter()
                .any(|(other, formers)| other == *id && formers.contains(&type_con))
        });
        let by_other = mentioned
            .iter()
            .any(|(id, formers)| !given.contains(id) && formers.contains(&type_con));
        let named = match (by_given, by_other) {
            (Some(id), _) => *id,
            (None, true) => continue,
            (None, false) => first,
        };
        if let Err(refusal) = check_former(kernel, named, type_con) {
            refusals.push(refusal);
        }
    }
    refusals
}

/// The telescopes, the constructors and the positivity of one type former,
/// with `global` as the global its refusals name.
fn check_former(kernel: &mut Kernel, global: GlobalId, type_con: TypeConId) -> Result<(), Refusal> {
    kernel.global = global;
    typing::check_type_con(kernel, type_con)?;
    let ctors = kernel
        .signature
        .type_con(type_con)
        .map(|decl| decl.ctors.clone())
        .unwrap_or_default();
    for ctor in ctors {
        typing::check_ctor(kernel, ctor)?;
    }
    kernel.global = global;
    kernel.cache.clear();
    let checked = positivity::check_positivity(kernel, type_con);
    kernel.cache.clear();
    checked?;
    ending::check_former_ending(kernel, type_con)
}

/// What the type and the body of a global mention: the globals, and the type
/// formers, each itself or through one of its constructors.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Mentions {
    /// The globals mentioned.
    pub globals: BTreeSet<GlobalId>,
    /// The type formers mentioned.
    pub formers: BTreeSet<TypeConId>,
}

/// What the type and the body of the global `id` mention. A term the store
/// does not hold mentions nothing.
pub fn mentions(store: &TermStore, signature: &Signature, id: GlobalId) -> Mentions {
    let Some(decl) = signature.global(id) else {
        return Mentions::default();
    };
    let terms: Vec<TermId> = [Some(decl.ty), decl.body].into_iter().flatten().collect();
    mentions_of(store, signature, terms)
}

/// What the type former `id` mentions: in the types of its parameters and
/// indices, and in the types of the fields and the indices of each of its
/// constructors. A telescope the store does not hold mentions nothing.
pub fn former_mentions(store: &TermStore, signature: &Signature, id: TypeConId) -> Mentions {
    let Some(decl) = signature.type_con(id) else {
        return Mentions::default();
    };
    let mut terms = Vec::new();
    let mut telescopes = vec![decl.params, decl.indices];
    for ctor in &decl.ctors {
        if let Some(ctor) = signature.ctor(*ctor) {
            telescopes.push(ctor.fields);
            terms.extend(store.terms(ctor.result_indices).iter().copied());
        }
    }
    for telescope in telescopes {
        if let Some(binders) = store.telescope(telescope) {
            terms.extend(binders.iter().map(|binder| binder.ty));
        }
    }
    mentions_of(store, signature, terms)
}

/// What the terms `terms` mention, each part of each of them.
fn mentions_of(store: &TermStore, signature: &Signature, terms: Vec<TermId>) -> Mentions {
    use lus_core::term::Term;
    let mut found = Mentions::default();
    let mut seen: BTreeSet<TermId> = BTreeSet::new();
    let mut todo = terms;
    while let Some(at) = todo.pop() {
        if !seen.insert(at) {
            continue;
        }
        let Some(term) = store.term(at) else {
            continue;
        };
        match term {
            Term::Global(global) => {
                found.globals.insert(global);
            }
            Term::TypeCon(type_con) => {
                found.formers.insert(type_con);
            }
            Term::Ctor(ctor) => {
                if let Some(ctor) = signature.ctor(ctor) {
                    found.formers.insert(ctor.type_con);
                }
            }
            _ => {}
        }
        if let Some(parts) = ending::parts(store, signature, term) {
            todo.extend(parts.iter().map(|part| part.term));
        }
    }
    found
}

/// The type former a global is bound to: its body is the former itself, or a
/// function over the former's parameters that gives the former applied to
/// them, as a `type` expression elaborates (`lang.md` 2.4).
fn bound_type_con(kernel: &Kernel, id: GlobalId) -> Option<TypeConId> {
    use lus_core::term::Term;
    let store = kernel.store;
    let body = kernel.signature.global(id)?.body?;
    let head = match store.term(body)? {
        Term::Lam(_, inner) => match store.term(inner)? {
            Term::App(head, _) => head,
            _ => return None,
        },
        _ => body,
    };
    match store.term(head)? {
        Term::TypeCon(type_con) => Some(type_con),
        _ => None,
    }
}

/// What the unit tests build a kernel over.
#[cfg(test)]
mod testing {
    use super::*;

    /// A program with nothing in it, which a test fills by hand.
    pub(crate) struct Program {
        pub(crate) store: TermStore,
        pub(crate) signature: Signature,
        pub(crate) info: CheckInfo,
    }

    impl Program {
        /// The empty program.
        pub(crate) fn new() -> Self {
            Program {
                store: TermStore::new(),
                signature: Signature::new(),
                info: CheckInfo::default(),
            }
        }

        /// A kernel over this program.
        pub(crate) fn kernel(&self) -> Kernel<'_> {
            Kernel::new(&self.store, &self.signature, &self.info)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testing::Program;

    /// Every case of `Why`. The match below has no catch-all, so a new case
    /// cannot be left out of this list without the test failing to build.
    fn every_why() -> Vec<Why> {
        let all = vec![
            Why::NotBuilt,
            Why::Limit,
            Why::Malformed,
            Why::Meta,
            Why::NoBody,
            Why::Arity,
            Why::Mismatch,
            Why::NoBranch,
            Why::Coverage(CtorId::new(0)),
            Why::Unproved,
            Why::Evidence,
            Why::Universe,
            Why::Positivity {
                ctor: CtorId::new(0),
                field: 0,
            },
            Why::Recursion,
            Why::Ending(GlobalId::new(0)),
            Why::Action,
            Why::Actions(GlobalId::new(0)),
            Why::Marks,
            Why::ErasedUse,
            Why::ErasedMatch,
            Why::Erased,
            Why::Class,
            Why::Capture,
            Why::Key,
            Why::Const,
            Why::Cell,
            Why::Layout,
            Why::LendWrite,
            Why::LendRead,
            Why::LendMove,
            Why::LendFree,
            Why::LendAlias,
            Why::LendScope,
            Why::LendReader,
            Why::LendUnique,
            Why::LendCaller,
            Why::Twin,
            Why::Content,
            Why::Dies,
            Why::Frame,
            Why::FrameMark,
            Why::Whole,
            Why::Cut,
            Why::Mend,
            Why::NoPart,
            Why::Atomic,
        ];
        let mut counted = 0;
        for why in &all {
            counted += match why {
                Why::NotBuilt
                | Why::Limit
                | Why::Malformed
                | Why::Meta
                | Why::NoBody
                | Why::Arity
                | Why::Mismatch
                | Why::NoBranch
                | Why::Coverage(_)
                | Why::Unproved
                | Why::Evidence
                | Why::Universe
                | Why::Positivity { .. }
                | Why::Recursion
                | Why::Ending(_)
                | Why::Action
                | Why::Actions(_)
                | Why::Marks
                | Why::ErasedUse
                | Why::ErasedMatch
                | Why::Erased
                | Why::Class
                | Why::Capture
                | Why::Key
                | Why::Const
                | Why::Cell
                | Why::Layout
                | Why::LendWrite
                | Why::LendRead
                | Why::LendMove
                | Why::LendFree
                | Why::LendAlias
                | Why::LendScope
                | Why::LendReader
                | Why::LendUnique
                | Why::LendCaller
                | Why::Twin
                | Why::Content
                | Why::Dies
                | Why::Frame
                | Why::FrameMark
                | Why::Whole
                | Why::Cut
                | Why::Mend
                | Why::NoPart
                | Why::Atomic => 1,
            };
        }
        assert_eq!(counted, 46);
        all
    }

    #[test]
    fn an_empty_program_passes() {
        let program = Program::new();
        assert_eq!(
            check_named(
                &program.store,
                &program.signature,
                &program.info,
                &[],
                &no_name
            ),
            Ok(())
        );
    }

    #[test]
    fn every_reason_is_one_sentence() {
        for why in every_why() {
            let text = why.to_string();
            assert!(!text.is_empty(), "{why:?}");
            // A diagnostic's message is one lowercase line with no full stop,
            // so the sentence has to be one on its own.
            assert!(
                text.starts_with(|c: char| c.is_ascii_lowercase()),
                "{why:?}: {text}"
            );
            assert!(!text.contains('.'), "{why:?}: {text}");
            assert!(!text.contains('\n'), "{why:?}: {text}");
            assert!(!text.contains(';'), "{why:?}: {text}");
        }
    }

    #[test]
    fn two_reasons_never_read_the_same() {
        let texts: Vec<String> = every_why().iter().map(Why::to_string).collect();
        for (at, text) in texts.iter().enumerate() {
            for other in texts.iter().skip(at + 1) {
                assert_ne!(text, other);
            }
        }
    }

    #[test]
    fn a_refusal_names_the_global_being_checked() {
        let program = Program::new();
        let mut kernel = program.kernel();
        kernel.global = GlobalId::new(3);
        let refusal = kernel.refuse(Origin(7), Why::Marks);
        assert_eq!(refusal.global, GlobalId::new(3));
        assert_eq!(refusal.origin, Origin(7));
        // A term the store does not hold is at no place, and still refused.
        let lost = kernel.refuse_at(TermId::new(99), Why::Malformed);
        assert!(lost.origin.is_checker());
        assert_eq!(lost.why, Why::Malformed);
    }
}
