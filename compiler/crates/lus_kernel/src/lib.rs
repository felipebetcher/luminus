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
pub mod conv;
pub mod depth;
pub mod ending;
pub mod eval;
pub mod floats;
pub mod formation;
pub mod forms;
pub mod fx;
pub mod held;
pub mod integers;
pub mod level;
pub mod marks;
pub mod matching;
pub mod memory;
pub mod objective;
pub mod order;
pub mod positivity;
pub mod reading;
pub mod running;
pub mod size;
pub mod statics;
pub mod strict;
pub mod typing;
pub mod value;

use lus_core::store::Terms;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use lus_core::check::CheckInfo;
use lus_core::ids::{
    CtorId, FixId, GlobalId, LetId, Lvl, MatchId, Name, Origin, TermId, TypeConId,
};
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
    /// The problem the kernel reads from the goal and the hypotheses of a
    /// decided hole is not the one its certificate came with, and where the
    /// two first differ (`lang.md` 3.1). The certificate is not run.
    Reading(reading::Differs),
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
    /// function; or a call of what runs, the cell of a local or a literal
    /// of an array stands in a tracked function, which emits no code (rule
    /// 6 of `lang.md` 1.3, 2.5).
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
    /// type written other than `0`, or a type given for `c Type` that is not
    /// of class `c`, the body of a lambda included (`lang.md` 1.2, 1.3, 2.4,
    /// 2.5, 2.13).
    Class,
    /// A lambda or a local function mentions at runtime a variable of class
    /// `1` or `*` bound outside it (`lang.md` 2.5).
    Capture,
    /// A key is given, at a call that runs, a term that mentions a runtime
    /// variable (`lang.md` 2.3, 2.15).
    Key,
    /// What is chosen at compile time stands out of a definition at the top
    /// level: a lambda or a local function that runs with a key, a `Type`
    /// binder or a binder of a family of types, or a binder, a binding or a
    /// result in the program of a type that holds a function type with one
    /// (`lang.md` 2.15).
    Chosen,
    /// A `const` whose term is not closed, is stuck, or does not compute to
    /// the value form it carries; or a key given, at a call that runs, a
    /// closed term that is neither a value form nor such a `const`
    /// (`lang.md` 2.15).
    Const,
    /// The cell of a local is made of a type that is not in the program, or
    /// the address of a field is asked of what is no record, of a
    /// constructor of what is no variant, or of a field that is not in the
    /// program (`lang.md` 2.10).
    Cell,
    /// A cell dies at its `}` holding a linear content (`lang.md` 2.10).
    Dies,
    /// The frame mark of the cell of a local stands where no end of that
    /// cell takes it, the binder of the cell is used other than through its
    /// fields, or an end takes what no binding of a cell gave (`lang.md`
    /// 2.10).
    FrameMark,
    /// The cell of a local ends, or a record is mended to another content
    /// than its shell has, with an access that is not whole (`lang.md`
    /// 2.10).
    Whole,
    /// An access is cut by field that is to no record, whose content is
    /// neither `.Uninit` nor `.Init`, or that is to a variant whose content
    /// states no constructor (`lang.md` 2.10).
    Cut,
    /// A mend is given a content that is neither `.Uninit` nor `.Init`, or a
    /// piece that is not what the cut of its content gives for that field:
    /// another address, another part, another content, or another token;
    /// or a variant is mended to another constructor than its shell keeps
    /// (`lang.md` 2.10).
    Mend,
    /// An access below part 1 is cut or mended whose content holds a token
    /// with no part (`lang.md` 2.10, 3.7).
    NoPart,
    /// An atomic instruction is given an order it does not admit, at the
    /// call or at an instance of the definition the call stands in, whose
    /// key the order rests on (`lang.md` 2.15, 4.10).
    Order,
    /// Something that runs stands while the `Opened` of an `.Atomic` or a
    /// `.Sequential` invariant is held, other than one atomic instruction:
    /// a second instruction, another call that runs, a `match` on a value in
    /// the program, a loop, or the frame of a local cell (`lang.md` 4.8).
    Atomic,
    /// The one instruction that runs while the `Opened` of a
    /// `.Sequential(cells)` invariant is held is not an instruction over a
    /// sequential cell at an address that `cells` lists (`lang.md` 4.8).
    Sequential,
    /// The `Mask` of the first thread is mentioned other than as the
    /// value of the binding around the body of `main` (`lang.md` 4.2, 4.8).
    Root,
    /// The `Blocking` of the first thread is mentioned other than as the
    /// value of the binding around the body of `main` (`lang.md` 4.2).
    Blocking,
    /// A cell of static memory is not a declared address of what it holds,
    /// starts with what is no value form of that type, or has an access
    /// that is not whole with that content; or `memory.static` is called,
    /// or the access to a cell is mentioned, other than as the value of a
    /// binding at the start of `main` (`lang.md` 2.2, 2.15, 4.2).
    Static,
    /// The `Device` of a declared value is not whole, or is at what is no
    /// declared address; or it is mentioned other than as the value of a
    /// binding at the start of `main` (`lang.md` 2.2, 4.2).
    Device,
    /// A declared type or former of class `*` or `1` is not one whose layout
    /// the backend's table gives (`lang.md` 2.2, section 5; LUS6009).
    Table,
    /// A field of a `type` has a type that mentions a `Mask` or an
    /// `Opened`: one is stored (`lang.md` 4.8, LUS4025).
    Stored,
    /// A lambda or a local function mentions a variable of the scope around
    /// it whose type is of class `0` or of a class not known, and is not
    /// objective (`lang.md` 2.5, 3.8, LUS4028).
    Subjective,
    /// A record is cut, mended or reached by a path where its constructor
    /// is not visible, or a constructor makes a value there (`lang.md` 2.9,
    /// 2.10, 4.1, LUS4022).
    Hidden,
    /// The tag width a `type` fixes by `#[tagged(W)]` is no width of a tag,
    /// or does not hold the number of its last constructor (`lang.md` 2.2,
    /// section 5, LUS1015).
    Tagged,
}

impl fmt::Display for Why {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        let text = match self {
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
            Why::Reading(_) => {
                "the kernel reads another problem for a decided hole than its certificate was \
                 found for"
            }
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
            Why::Chosen => {
                "what is chosen at compile time stands out of a definition at the top level"
            }
            Why::Const => "a constant is not a value form its term computes to",
            Why::Cell => "a cell is made, or a field addressed, of what is not in the program",
            Why::Dies => "a cell dies holding a linear content",
            Why::FrameMark => "the frame mark of a cell is used other than by the end of that cell",
            Why::Whole => "a cell ends or a record changes with an access that is not whole",
            Why::Cut => "an access is cut that is to no record, or whose content is not known",
            Why::Mend => "a mend is given a piece that the cut of its content does not give",
            Why::NoPart => "a content that holds a token with no part is cut below part 1",
            Why::Order => "an atomic instruction is given an order it does not admit",
            Why::Atomic => "more than one instruction runs while an atomic invariant is open",
            Why::Sequential => {
                "an instruction runs while a sequential invariant is open that is not over one of its cells"
            }
            Why::Root => "the root mask of the first thread is mentioned outside the start of main",
            Why::Blocking => {
                "the blocking of the first thread is mentioned outside the start of main"
            }
            Why::Static => {
                "a cell of static memory or its access is not what a definition at the top level makes"
            }
            Why::Device => {
                "the device of a declared value is not whole at its address, or is mentioned outside the start of main"
            }
            Why::Table => "a declared type of class `*` or `1` is not in the backend's table",
            Why::Stored => "a field of a type holds a mask or an open invariant",
            Why::Subjective => "a lambda captures a fact that is not objective",
            Why::Hidden => {
                "a record is opened, or a value is made, where its constructor is not visible"
            }
            Why::Tagged => {
                "the tag width a type fixes is no width of a tag or does not hold its constructors"
            }
        };
        out.write_str(text)
    }
}

/// What one run of the kernel reads and keeps: the core, the checker's
/// answers, the level graph over the whole program, and the state of the one
/// global being checked. `S` is the store it reads: the one a run built, or
/// a copy that holds what the kernel reaches.
///
/// # Invariants
///
/// The store, the signature and the answers of the checker are only read.
///
/// The memo tables of the whole run, `levels`, `formulas`, `function_kinds`,
/// `declared_types`, `global_values`, `closed_classes` and `terms`, read the
/// store and the signature only, which never change, so [`Checking::module`] hands them on
/// from one module to the next and each entry is made once. `cache` holds the
/// values of the global being checked only: [`check_rest`] clears it before and
/// after the passes that fill it. `sizing` is back to empty after each
/// [`size::closed_laid`].
pub struct Kernel<'a, S: Terms = TermStore> {
    /// Every term of the program.
    pub store: &'a S,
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
    /// The kind of the type of each global called so far: whether it is
    /// erased, tracked or runs (`lang.md` 1.2, 2.5). The type of a global
    /// is closed and the signature never changes, so it holds for the whole
    /// run.
    pub function_kinds: BTreeMap<GlobalId, Option<lus_core::check::Kind>>,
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
    /// The globals whose body typing found to call, where it runs, through
    /// a function value of a type that takes or gives a value used once:
    /// each such call is a mention of an action (rule 6 of `lang.md` 1.3).
    /// Only the types of the locals tell it, so the table of actions reads
    /// it after typing.
    pub(crate) calls_through_once: BTreeSet<GlobalId>,
    /// The calls of globals with keys that typing met where they run, by
    /// the global they stand in, each with the values of its keys: the
    /// orders of the atomic instructions are judged at each instance they
    /// reach (`lang.md` 2.15, 4.10).
    pub(crate) key_calls: BTreeMap<GlobalId, Vec<order::KeyCall>>,
    /// The globals typing ran over in this run, whose calls with keys are
    /// in `key_calls`.
    pub(crate) typed: BTreeSet<GlobalId>,
    /// The values that calls that are no term gave, in the global being
    /// checked, each with the type a binding gave it: each is a value the
    /// program has in hand (`lang.md` 2.10).
    pub given: BTreeMap<lus_core::ids::Lvl, Option<value::Value>>,
    /// What the body of each loop asked about says of it whatever the loop
    /// closes over: whether it mentions an action where it runs or binds a
    /// local with an address, and the locals of the scope it names there. A
    /// loop that is an
    /// action never unfolds (rule 6 of `lang.md` 1.3, 2.14). It is read off
    /// the term when first asked, so no order of typing changes it.
    pub(crate) loop_bodies: BTreeMap<FixId, (bool, Vec<u32>)>,
    /// The declared type of each global asked so far, evaluated, by the
    /// index of the global. It is a closed term of a signature that never
    /// changes, so its value is the same at every mention, and is kept for
    /// the whole run.
    pub(crate) declared_types: Vec<Option<value::Value>>,
    /// The value of the name of each global met so far, with nothing
    /// applied, by the index of the global. A value never changes, so one
    /// value stands for every mention, and what `whnf` found of it is found
    /// once for the whole run.
    pub(crate) global_values: Vec<Option<value::Value>>,
    /// Whether each global is an action, by its index: the signature's
    /// table, which never changes, read at every call evaluation meets.
    actions: Vec<bool>,
    /// The globals a rule of evaluation computes, with what it reads of
    /// each, by the signature's table of the names of the library: read at
    /// every call evaluation unfolds.
    pub(crate) specials: fx::FxMap<GlobalId, eval::Special>,
    /// How many terms of the checker's evidence are being typed around the
    /// term at hand: the proof of the length of a list given for an array,
    /// and the hypotheses a decided hole holds. A decided hole mentions what
    /// its goal and its hypotheses mention, and nothing else of the scope,
    /// so a lambda in one of these terms is part of the hole and no lambda
    /// of the program: it is read for no capture of its own (`lang.md` 2.5,
    /// 2.10, 3).
    pub in_evidence: u32,
    /// The `match`es being checked where a sort with a class is expected,
    /// each with that class: every branch of one is checked against the
    /// sort (`lang.md` 1.3, rule 2). An entry stands while its `match` is
    /// checked.
    pub sorts_asked: BTreeMap<MatchId, SortClass>,
    /// True of the name of the value among the fields of a some-type, `self`
    /// (`lang.md` 2.3, 2.13). The core carries a name as a number, and what
    /// made the terms knows its text.
    pub some_value: &'a dyn Fn(Name) -> bool,
    /// The globals that are `main`: one for each program among the globals,
    /// and none for a library. `main` alone starts with the `Mask` of the
    /// first thread and the access to each cell of static memory (`lang.md`
    /// 4.2). The core carries a name as a number, and what made the terms
    /// knows which definition has that name.
    pub mains: &'a [GlobalId],
    /// The declared types whose `size` or `align` is being computed. One
    /// that is asked again inside its own layout holds itself, and has no
    /// layout (`lang.md` section 5).
    pub sizing: Vec<TypeConId>,
    /// When set, the problem read for each certificate, in the order the
    /// evidence is walked, and no certificate is run: what [`arith::read`]
    /// fills a hand-built evidence with.
    pub(crate) readings: Option<Vec<Option<lus_core::arith::problem::Problem>>>,
    /// The decided holes whose evidence was checked, each once, over the
    /// binders of its own goal (`lang.md` 3): a hole stands applied to many
    /// arguments, and each instance proves its goal by substitution.
    pub(crate) decided: BTreeSet<lus_core::ids::DecidedId>,
    /// The decided holes whose goal was found a type once, over its own
    /// binders (`lang.md` 3): a goal that is one there is one at every site.
    pub(crate) goals: BTreeSet<lus_core::ids::DecidedId>,
    /// The scopes of goals opened in the check of the global at hand.
    pub(crate) scopes: typing::Scopes,
    /// The facts of the locals of the global at hand, as lambdas asked.
    pub(crate) local_facts: typing::LocalFacts,
    /// The classes [`class::class_of`] found last, each with the type and
    /// the context it was asked of, the latest used first. The values they
    /// hold keep their addresses.
    pub(crate) last_classes: Vec<(value::Value, typing::Context, class::Class4)>,
    /// The class [`class::class_of`] found of each type that mentions no
    /// variable, by the address of the type, which the entry keeps alive.
    /// Such a type reads nothing of its context, so its class is the same in
    /// every context, and it holds for the whole run.
    pub(crate) closed_classes: fx::FxMap<usize, (value::Value, class::Class4)>,
    /// What evaluation learned of each term of the store it met: which
    /// variables it names, whether it makes a closure, and the value of one
    /// whose value is the same under any environment. Terms never change,
    /// so it holds for the whole run.
    pub(crate) terms: fx::FxMap<TermId, eval::TermFacts>,
}

/// The answer of a kernel that was told no name: no field is the value of a
/// some-type, so every tuple type in a cell is a record. It is what a kernel
/// made to ask one rule of a term starts with; a program is checked by
/// [`check_program`], which is told the name.
fn no_name(_: Name) -> bool {
    false
}

/// The locals each branch of a `match` defines, as typing found them: by the
/// body of the branch and the depth of its context, each local by level with
/// the value it is defined to.
pub type Refinements = BTreeMap<(TermId, Lvl), Vec<(Lvl, value::Value)>>;

/// What a kernel keeps from one part of a program to the next: everything
/// but what it reads, which [`Kernel::resume`] is given again.
struct Kept {
    levels: level::Graph,
    cache: eval::Cache,
    global: GlobalId,
    formulas: class::Formulas,
    function_kinds: BTreeMap<GlobalId, Option<lus_core::check::Kind>>,
    refinements: Refinements,
    tracked_functions: Vec<(GlobalId, TermId, typing::Context)>,
    code_bindings: BTreeSet<LetId>,
    calls_through_once: BTreeSet<GlobalId>,
    key_calls: BTreeMap<GlobalId, Vec<order::KeyCall>>,
    typed: BTreeSet<GlobalId>,
    given: BTreeMap<lus_core::ids::Lvl, Option<value::Value>>,
    loop_bodies: BTreeMap<FixId, (bool, Vec<u32>)>,
    declared_types: Vec<Option<value::Value>>,
    global_values: Vec<Option<value::Value>>,
    in_evidence: u32,
    sorts_asked: BTreeMap<MatchId, SortClass>,
    sizing: Vec<TypeConId>,
    readings: Option<Vec<Option<lus_core::arith::problem::Problem>>>,
    decided: BTreeSet<lus_core::ids::DecidedId>,
    goals: BTreeSet<lus_core::ids::DecidedId>,
    scopes: typing::Scopes,
    local_facts: typing::LocalFacts,
    last_classes: Vec<(value::Value, typing::Context, class::Class4)>,
    closed_classes: fx::FxMap<usize, (value::Value, class::Class4)>,
    terms: fx::FxMap<TermId, eval::TermFacts>,
}

impl Kept {
    /// What a kernel holds before any global is checked.
    fn new() -> Kept {
        Kept {
            levels: level::Graph::new(),
            cache: eval::Cache::new(),
            global: GlobalId::new(0),
            formulas: BTreeMap::new(),
            function_kinds: BTreeMap::new(),
            refinements: BTreeMap::new(),
            tracked_functions: Vec::new(),
            code_bindings: BTreeSet::new(),
            calls_through_once: BTreeSet::new(),
            key_calls: BTreeMap::new(),
            typed: BTreeSet::new(),
            given: BTreeMap::new(),
            loop_bodies: BTreeMap::new(),
            declared_types: Vec::new(),
            global_values: Vec::new(),
            in_evidence: 0,
            sorts_asked: BTreeMap::new(),
            sizing: Vec::new(),
            readings: None,
            decided: BTreeSet::new(),
            goals: BTreeSet::new(),
            scopes: typing::Scopes::default(),
            local_facts: typing::LocalFacts::default(),
            last_classes: Vec::new(),
            closed_classes: fx::FxMap::default(),
            terms: fx::FxMap::default(),
        }
    }
}

impl<'a, S: Terms> Kernel<'a, S> {
    /// A kernel over this program, before any global is checked.
    ///
    /// # Cost
    ///
    /// Builds the table of actions with one
    /// [`lus_core::signature::Signature::is_action`] for each global of the
    /// signature, linear in the number of globals, and the table of the
    /// globals a rule of evaluation computes ([`eval::specials`]), a few
    /// thousand comparisons. Everything else starts empty.
    ///
    /// # Called by
    ///
    /// [`layouts`].
    pub fn new(store: &'a S, signature: &'a Signature, info: &'a CheckInfo) -> Self {
        Kernel::resume(store, signature, info, Kept::new())
    }

    /// A kernel over this program that holds what an earlier one kept. The
    /// program may have grown since, but what the earlier one read stands
    /// as it was: every value it computed holds here too.
    fn resume(store: &'a S, signature: &'a Signature, info: &'a CheckInfo, kept: Kept) -> Self {
        Kernel {
            store,
            signature,
            info,
            actions: (0..signature.global_count())
                .map(|at| signature.is_action(GlobalId::new(at)))
                .collect(),
            specials: eval::specials(signature.builtins()),
            some_value: &no_name,
            mains: &[],
            levels: kept.levels,
            cache: kept.cache,
            global: kept.global,
            formulas: kept.formulas,
            function_kinds: kept.function_kinds,
            refinements: kept.refinements,
            tracked_functions: kept.tracked_functions,
            code_bindings: kept.code_bindings,
            calls_through_once: kept.calls_through_once,
            key_calls: kept.key_calls,
            typed: kept.typed,
            given: kept.given,
            loop_bodies: kept.loop_bodies,
            declared_types: kept.declared_types,
            global_values: kept.global_values,
            in_evidence: kept.in_evidence,
            sorts_asked: kept.sorts_asked,
            sizing: kept.sizing,
            readings: kept.readings,
            decided: kept.decided,
            goals: kept.goals,
            scopes: kept.scopes,
            local_facts: kept.local_facts,
            last_classes: kept.last_classes,
            closed_classes: kept.closed_classes,
            terms: kept.terms,
        }
    }

    /// What this kernel keeps for the next part of the program.
    fn keep(self) -> Kept {
        Kept {
            levels: self.levels,
            cache: self.cache,
            global: self.global,
            formulas: self.formulas,
            function_kinds: self.function_kinds,
            refinements: self.refinements,
            tracked_functions: self.tracked_functions,
            code_bindings: self.code_bindings,
            calls_through_once: self.calls_through_once,
            key_calls: self.key_calls,
            typed: self.typed,
            given: self.given,
            loop_bodies: self.loop_bodies,
            declared_types: self.declared_types,
            global_values: self.global_values,
            in_evidence: self.in_evidence,
            sorts_asked: self.sorts_asked,
            sizing: self.sizing,
            readings: self.readings,
            decided: self.decided,
            goals: self.goals,
            scopes: self.scopes,
            local_facts: self.local_facts,
            last_classes: self.last_classes,
            closed_classes: self.closed_classes,
            terms: self.terms,
        }
    }

    /// True when the global `id` is `main`: it is one of the globals the
    /// kernel was told. A kernel made by [`Kernel::new`] was told none.
    ///
    /// # Cost
    ///
    /// A scan of `mains`: linear in their number, one for each program.
    ///
    /// # Called by
    ///
    /// `crate::held::start_of_main`.
    pub fn is_main(&self, id: GlobalId) -> bool {
        self.mains.contains(&id)
    }

    /// True when the global `id` is an action: a call of it is no term
    /// (rule 6 of `lang.md` 1.3).
    pub fn is_action(&self, id: GlobalId) -> bool {
        self.actions.get(id.index() as usize) == Some(&true)
    }

    /// A refusal of the global being checked, at `origin`.
    ///
    /// # Cost
    ///
    /// Constant time.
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
/// positivity and ending, its entry in the table of actions, the mentions of
/// the `Mask` of the first thread, then the uses of
/// every binder by class and the rule of an atomic invariant, and stops at
/// its first refusal. Typing runs over every global before the rest, since
/// the rules of recursion of a cycle read what typing learned in the
/// branches of each of its members. The levels of the whole program are
/// checked once, after every global, since a cycle of levels may pass
/// through several definitions (`lang.md` 1.4).
///
/// `some_value` says which name is `self`: a tuple type whose last field has
/// that name and whose other fields are erased is a some-type, and any other
/// tuple type is a record (`lang.md` 2.3, 2.10, 2.13). No field of the
/// source has that name, and the core carries a name as a number, so what
/// made the terms says which number it is.
///
/// `mains` are the globals that are `main` (`lang.md` 4.2): the definition
/// of that name in each program among `globals`, and none for a library.
/// The `Mask` of the first thread and the access to each cell of static
/// memory are bound at the head of those globals and of no other, so a
/// second function of the type of `main` that began with the same bindings
/// is refused.
///
/// # Cost
///
/// One [`Checking::new`], one [`Checking::module`] over every global and one
/// [`Checking::finish`]: one pass over the program, typing first. Each part
/// says what it costs.
pub fn check_program<S: Terms>(
    store: &S,
    signature: &Signature,
    info: &CheckInfo,
    globals: &[GlobalId],
    some_value: &dyn Fn(Name) -> bool,
    mains: &[GlobalId],
) -> Result<(), Vec<Refusal>> {
    let mut checking = Checking::new();
    checking.module(store, signature, info, globals, some_value, mains);
    checking.finish(store, signature, info, some_value, mains)
}

/// The check of a program given a module at a time, in the order the
/// elaborator left them, each with the core as it stood then. A global
/// mentions only the globals of its module and of the modules before it, and
/// a cycle stays inside one module, so each global is checked against what
/// [`check_program`] would read at the end. What the kernel computed of the
/// earlier modules is kept, so each of their values is computed once.
///
/// Each later core has to extend the earlier one: its terms and its
/// signature hold every entry of the earlier one as it was. A caller that
/// cannot say so checks the whole program at the end instead.
///
/// # Invariants
///
/// `kept` is `None` only while [`Checking::module`] runs: it takes the kept
/// state and puts it back. `globals` holds the globals given so far, in the
/// order given.
pub struct Checking {
    /// What the kernel computed so far.
    kept: Option<Kept>,
    /// The globals checked so far, in order.
    globals: Vec<GlobalId>,
    /// The refusals so far, at most one for each global.
    refusals: Vec<Refusal>,
}

impl Default for Checking {
    fn default() -> Self {
        Checking::new()
    }
}

impl Checking {
    /// A check that has read nothing.
    ///
    /// # Cost
    ///
    /// Constant time: it builds empty collections and the empty kept state.
    pub fn new() -> Checking {
        Checking {
            kept: Some(Kept::new()),
            globals: Vec::new(),
            refusals: Vec::new(),
        }
    }

    /// Checks the globals of one module, typing first for each of them and
    /// then the rest, as [`check_program`] does for a whole program.
    ///
    /// # Cost
    ///
    /// Builds a kernel with [`Kernel::resume`], whose table of actions costs
    /// one lookup for every global of the signature, and whose table of the
    /// globals a rule of evaluation computes costs a few thousand
    /// comparisons: a program given in `m` modules pays both `m` times. Then one [`check_types`] for each global,
    /// one [`cycles_of`] over the globals of the module, which is repeated,
    /// with one global left out, for each global it refuses, and one
    /// [`check_rest`] for each global. Before each of these it scans the
    /// refusals so far to see whether the global was refused: `globals` times
    /// `refusals`.
    ///
    /// # Invariants
    ///
    /// Puts the kept state back, so the next module reads what this one
    /// computed.
    ///
    /// # Called by
    ///
    /// [`check_program`].
    pub fn module<S: Terms>(
        &mut self,
        store: &S,
        signature: &Signature,
        info: &CheckInfo,
        globals: &[GlobalId],
        some_value: &dyn Fn(Name) -> bool,
        mains: &[GlobalId],
    ) {
        let kept = self.kept.take().unwrap_or_else(Kept::new);
        let mut kernel = Kernel::resume(store, signature, info, kept);
        kernel.some_value = some_value;
        kernel.mains = mains;
        let refusals = &mut self.refusals;
        let refused = |refusals: &[Refusal], id: GlobalId| refusals.iter().any(|r| r.global == id);
        // Typing comes first for every global: the rules of recursion of a
        // cycle read what typing learned in the branches of every member of
        // it.
        for &id in globals {
            if refused(refusals, id) {
                continue;
            }
            if let Err(refusal) = check_types(&mut kernel, id) {
                refusals.push(refusal);
            }
        }
        let cycles = cycles_of(&kernel, globals, refusals);
        for &id in globals {
            if refused(refusals, id) {
                continue;
            }
            if let Err(refusal) = check_rest(&mut kernel, &cycles, id) {
                refusals.push(refusal);
            }
        }
        self.globals.extend_from_slice(globals);
        self.kept = Some(kernel.keep());
    }

    /// True once a global of a module checked so far was refused.
    pub fn refused(&self) -> bool {
        !self.refusals.is_empty()
    }

    /// The checks of the whole program, once every module is checked: what
    /// no global reaches, and the universe levels. It gives every refusal,
    /// at most one for each global and in the order the globals were given,
    /// or nothing when the kernel says yes.
    ///
    /// # Cost
    ///
    /// Builds a kernel with [`Kernel::resume`], linear in the globals of the
    /// signature. Then one [`check_unreached`], one
    /// [`crate::level::check_levels`] over the levels of the whole program, and
    /// a sort of the refusals by the place of each global in `globals`, a scan
    /// for each key: the refusals times their logarithm times `globals`.
    ///
    /// # Called by
    ///
    /// [`check_program`].
    pub fn finish<S: Terms>(
        self,
        store: &S,
        signature: &Signature,
        info: &CheckInfo,
        some_value: &dyn Fn(Name) -> bool,
        mains: &[GlobalId],
    ) -> Result<(), Vec<Refusal>> {
        let Checking {
            kept,
            globals,
            mut refusals,
        } = self;
        let mut kernel = Kernel::resume(store, signature, info, kept.unwrap_or_else(Kept::new));
        kernel.some_value = some_value;
        kernel.mains = mains;
        let refused = |refusals: &[Refusal], id: GlobalId| refusals.iter().any(|r| r.global == id);
        for refusal in check_unreached(&mut kernel, &globals) {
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
        // A refusal of the levels is found last, so the list is put back in
        // the order of the globals; the sort is stable, and a global given
        // twice counts at its first place.
        let place = |id: GlobalId| globals.iter().position(|g| *g == id).unwrap_or(usize::MAX);
        refusals.sort_by_key(|refusal| place(refusal.global));
        Err(refusals)
    }
}

/// How the globals of a program are dealt to several kernels, each on a
/// thread of its own, as its modules come: the estimated cost each kernel
/// was given so far.
///
/// The globals of a module go a cycle at a time, so the members of a cycle
/// go to one kernel, which reads what typing learned of each of them. The
/// cycles of a module are dealt from the costliest down, each to the kernel
/// given the least so far, the first of them on a tie. The cost of a cycle
/// is, for each member, one more than the terms of its body that the walk
/// finding the cycles reads, each once ([`ending::Cycles::read`]).
/// So the deal is a function of the core and the count alone, and one
/// program is checked alike on every machine; every kernel computes the same
/// deal from the same modules.
///
/// # Invariants
///
/// `given` holds one entry for each kernel, and only grows.
#[derive(Clone, Debug)]
pub struct Deal {
    /// The estimated cost given to each kernel so far.
    given: Vec<u64>,
}

impl Deal {
    /// A deal to `count` kernels, at least one, that has dealt nothing.
    pub fn new(count: usize) -> Deal {
        Deal {
            given: vec![0; count.max(1)],
        }
    }

    /// The kernel that checks each global of `globals`, the globals of the
    /// next module, in their order. A module whose cycles cannot be read goes
    /// whole to the first kernel, which refuses it there.
    ///
    /// # Cost
    ///
    /// One [`Kernel::new`] and one [`ending::Cycles::of`] over `globals`, then a
    /// sort of the cycles and a scan of the kernels for each: linear in the
    /// terms of the bodies, plus the cycles times the kernels.
    pub fn module<S: Terms>(
        &mut self,
        store: &S,
        signature: &Signature,
        info: &CheckInfo,
        globals: &[GlobalId],
    ) -> Vec<usize> {
        let kernel = Kernel::new(store, signature, info);
        let Ok(cycles) = ending::Cycles::of(&kernel, globals) else {
            return vec![0; globals.len()];
        };
        // Each cycle by its first member, with its cost and its first place.
        let mut costs: BTreeMap<GlobalId, (u64, usize)> = BTreeMap::new();
        for (place, &id) in globals.iter().enumerate() {
            let first = cycles.cycle(id).first().copied().unwrap_or(id);
            let entry = costs.entry(first).or_insert((0, place));
            // A global given twice counts once.
            if globals[..place].contains(&id) {
                continue;
            }
            // One more for each global, so a global of no body still weighs.
            entry.0 = entry.0.saturating_add(cycles.read(id)).saturating_add(1);
        }
        let mut order: Vec<(GlobalId, u64, usize)> = costs
            .iter()
            .map(|(first, (cost, place))| (*first, *cost, *place))
            .collect();
        order.sort_by_key(|(_, cost, place)| (std::cmp::Reverse(*cost), *place));
        let mut kernel_of: BTreeMap<GlobalId, usize> = BTreeMap::new();
        for (first, cost, _) in order {
            let (least, _) = self
                .given
                .iter()
                .enumerate()
                .min_by_key(|(at, given)| (**given, *at))
                .unwrap_or((0, &0));
            if let Some(given) = self.given.get_mut(least) {
                *given = given.saturating_add(cost);
            }
            kernel_of.insert(first, least);
        }
        globals
            .iter()
            .map(|id| {
                let first = cycles.cycle(*id).first().copied().unwrap_or(*id);
                kernel_of.get(&first).copied().unwrap_or(0)
            })
            .collect()
    }
}

/// The share of `globals` that kernel `index` checks, by the owners a
/// [`Deal`] gave them, in the order given.
///
/// # Cost
///
/// One pass over `globals`.
pub fn share_of(globals: &[GlobalId], owners: &[usize], index: usize) -> Vec<GlobalId> {
    globals
        .iter()
        .zip(owners)
        .filter(|(_, owner)| **owner == index)
        .map(|(id, _)| *id)
        .collect()
}

/// How many kernels check a program at once, each on a thread of its own,
/// and the size of the stack of each thread, in bytes.
#[derive(Clone, Copy, Debug)]
pub struct Threads {
    /// How many kernels, the thread that calls among them.
    pub count: usize,
    /// The stack of each thread the kernels start.
    pub stack: usize,
}

/// [`check_program`], with the globals dealt to `threads.count` kernels by
/// a [`Deal`], each on a thread of its own; one of them is the thread that
/// calls. The level graphs of every kernel are
/// read as one at the end. A refusal anywhere leaves the answer to
/// [`check_program`] on one thread, so the refusals and their places are
/// the same either way, and a yes is a yes of every kernel on its share.
///
/// # Cost
///
/// One [`Deal::module`] over `globals`, then what [`check_program`] costs
/// on each share, the shares at once; then [`check_program`] whole when a
/// kernel refused.
pub fn check_program_dealt<S: Terms + Sync>(
    store: &S,
    signature: &Signature,
    info: &CheckInfo,
    globals: &[GlobalId],
    some_value: &(dyn Fn(Name) -> bool + Sync),
    mains: &[GlobalId],
    threads: Threads,
) -> Result<(), Vec<Refusal>> {
    let Threads { count, stack } = threads;
    if count <= 1 {
        return check_program(store, signature, info, globals, some_value, mains);
    }
    let owners = Deal::new(count).module(store, signature, info, globals);
    let answer = std::thread::scope(|scope| {
        let mut helpers = Vec::new();
        for index in 1..count {
            let mine = share_of(globals, &owners, index);
            let helper =
                std::thread::Builder::new()
                    .stack_size(stack)
                    .spawn_scoped(scope, move || {
                        let mut checking = Checking::new();
                        checking.module(store, signature, info, &mine, some_value, mains);
                        checking.hand_over()
                    });
            helpers.push(helper);
        }
        let mut checking = Checking::new();
        checking.module(
            store,
            signature,
            info,
            &share_of(globals, &owners, 0),
            some_value,
            mains,
        );
        for helper in helpers {
            match helper.map(|started| started.join()) {
                Ok(Ok(handed)) => checking.take_in(handed),
                // A thread that could not start or did not end leaves the
                // answer to one kernel.
                _ => return None,
            }
        }
        if checking.refused() {
            return None;
        }
        checking.set_globals(globals.to_vec());
        Some(checking.finish(store, signature, info, some_value, mains))
    });
    match answer {
        Some(Ok(())) => Ok(()),
        _ => check_program(store, signature, info, globals, some_value, mains),
    }
}

/// What one of several kernels hands over at the end of a program: its
/// levels and its refusals.
pub struct Handed {
    /// The levels its typing found.
    pub levels: level::Graph,
    /// Its refusals, at most one for each global.
    pub refusals: Vec<Refusal>,
}

impl Checking {
    /// What this check hands over to the one that finishes the program.
    ///
    /// # Cost
    ///
    /// Constant: the levels and the refusals are moved, not copied.
    pub fn hand_over(self) -> Handed {
        Handed {
            levels: self.kept.map(|kept| kept.levels).unwrap_or_default(),
            refusals: self.refusals,
        }
    }

    /// Takes in what another check of the same program handed over.
    ///
    /// # Cost
    ///
    /// One [`level::Graph::absorb`] of its levels, and a move of each of its
    /// refusals.
    pub fn take_in(&mut self, handed: Handed) {
        self.refusals.extend(handed.refusals);
        if let Some(kept) = self.kept.as_mut() {
            kept.levels.absorb(handed.levels);
        }
    }

    /// Says which globals the program holds, in order, where several
    /// checks shared them.
    pub fn set_globals(&mut self, globals: Vec<GlobalId>) {
        self.globals = globals;
    }
}

/// The layout of each type of `types`, as `layout` computes it whole
/// (`lang.md` 2.10): what the backend compares its own layouts with
/// (section 5). Each type is a term under one binder, which stands for a
/// variable; `None` where `layout` is stuck at the type, or the kernel
/// refused to read it.
///
/// # Cost
///
/// One [`Kernel::new`], then for each type one [`crate::eval::eval`] and one
/// [`size::closed_laid`], each with the budget that gives. A refusal gives
/// `None` for that type and costs the rest nothing.
pub fn layouts<S: Terms>(
    store: &S,
    signature: &Signature,
    info: &CheckInfo,
    types: &[TermId],
) -> Vec<Option<size::Laid>> {
    let mut kernel = Kernel::new(store, signature, info);
    let under = value::Env::new().extend(&[value::Value::var(Lvl(0))]);
    types
        .iter()
        .map(|&ty| {
            eval::eval(&mut kernel, &under, ty)
                .and_then(|ty| size::closed_laid(&mut kernel, &ty))
                .ok()
                .flatten()
        })
        .collect()
}

/// The cycles of the globals, found once. A global whose body the store does
/// not hold is refused here and left out, so that the others are still
/// checked.
fn cycles_of<S: Terms>(
    kernel: &Kernel<'_, S>,
    globals: &[GlobalId],
    refusals: &mut Vec<Refusal>,
) -> ending::Cycles {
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
fn check_types<S: Terms>(kernel: &mut Kernel<'_, S>, id: GlobalId) -> Result<(), Refusal> {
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

/// Positivity, recursion and ending, the table of actions, the mentions of
/// the `Mask` of the first thread, then marks, then
/// what stands while an atomic invariant is open, then the orders of the
/// atomic instructions its calls reach, of one global that typing
/// accepted. It stops at the first refusal.
fn check_rest<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    cycles: &ending::Cycles,
    id: GlobalId,
) -> Result<(), Refusal> {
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
    size::check_table(kernel, id)?;
    if let Some(type_con) = bound_type_con(kernel, id) {
        ending::check_former_ending(kernel, type_con)?;
        let checked = ending::check_code_only(kernel, type_con);
        kernel.cache.clear();
        checked?;
        formation::check_former_stored(kernel, type_con)?;
    }
    let acted = action::check_action(kernel, cycles, id);
    kernel.cache.clear();
    acted?;
    let former = bound_type_con(kernel, id);
    held::check_held(kernel, id, former)?;
    marks::check_marks(kernel, id)?;
    atomic::check_atomic(kernel, id)?;
    order::check_orders(kernel, id)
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
fn check_unreached<S: Terms>(kernel: &mut Kernel<'_, S>, globals: &[GlobalId]) -> Vec<Refusal> {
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
    // Each former is named by the first of `globals` that mentions it; one
    // that only a global left out of them mentions is checked with that
    // global, so not here; one that no global mentions is named by the
    // first. What a global mentions is read only while some former has no
    // answer yet.
    let mut answers: BTreeMap<TypeConId, Option<GlobalId>> = BTreeMap::new();
    let mut open: BTreeSet<TypeConId> = unbound.iter().copied().collect();
    let given: BTreeSet<GlobalId> = globals.iter().copied().collect();
    let others = all.iter().filter(|id| !given.contains(id));
    let read = globals.iter().map(|id| (id, true));
    for (id, named) in read.chain(others.map(|id| (id, false))) {
        if open.is_empty() {
            break;
        }
        let formers = mentions(kernel.store, signature, *id).formers;
        open.retain(|type_con| {
            let mentioned = formers.contains(type_con);
            if mentioned {
                answers.insert(*type_con, named.then_some(*id));
            }
            !mentioned
        });
    }
    let mut refusals = Vec::new();
    for type_con in unbound {
        let named = match answers.get(&type_con) {
            Some(Some(id)) => *id,
            Some(None) => continue,
            None => first,
        };
        if let Err(refusal) = check_former(kernel, named, type_con) {
            refusals.push(refusal);
        }
    }
    refusals
}

/// The telescopes, the constructors and the positivity of one type former,
/// with `global` as the global its refusals name.
fn check_former<S: Terms>(
    kernel: &mut Kernel<'_, S>,
    global: GlobalId,
    type_con: TypeConId,
) -> Result<(), Refusal> {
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
    ending::check_former_ending(kernel, type_con)?;
    let checked = ending::check_code_only(kernel, type_con);
    kernel.cache.clear();
    checked?;
    formation::check_former_stored(kernel, type_con)?;
    held::check_former_held(kernel, type_con)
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
///
/// # Cost
///
/// Walks each term the type and the body reach once. A set of the terms seen
/// keeps a shared term from being read twice, so it is linear in the distinct
/// terms, times the logarithm of their number.
///
/// # Called by
///
/// [`check_unreached`].
pub fn mentions<S: Terms>(store: &S, signature: &Signature, id: GlobalId) -> Mentions {
    let Some(decl) = signature.global(id) else {
        return Mentions::default();
    };
    let terms: Vec<TermId> = [Some(decl.ty), decl.body].into_iter().flatten().collect();
    mentions_of(store, signature, terms)
}

/// What the type former `id` mentions: in the types of its parameters and
/// indices, and in the types of the fields and the indices of each of its
/// constructors. A telescope the store does not hold mentions nothing.
///
/// # Cost
///
/// One [`crate::ending::former_terms`], then the walk of [`mentions`] over the
/// terms of the former: linear in the distinct terms.
pub fn former_mentions<S: Terms>(store: &S, signature: &Signature, id: TypeConId) -> Mentions {
    let Some(found) = ending::former_terms(store, signature, id) else {
        return Mentions::default();
    };
    let terms = found
        .into_iter()
        .filter_map(|found| match found {
            ending::FormerTerm::Term { term, default, .. } => (!default).then_some(term),
            ending::FormerTerm::NoTelescope(_) | ending::FormerTerm::NoCtor => None,
        })
        .collect();
    mentions_of(store, signature, terms)
}

/// What the terms `terms` mention, each part of each of them.
fn mentions_of<S: Terms>(store: &S, signature: &Signature, terms: Vec<TermId>) -> Mentions {
    use lus_core::term::Term;
    let mut found = Mentions::default();
    let mut seen: BTreeSet<TermId> = BTreeSet::new();
    let mut todo = terms;
    let mut parts = Vec::new();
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
        if ending::parts_into(store, signature, term, &mut parts).is_some() {
            todo.extend(parts.iter().map(|part| part.term));
        }
    }
    found
}

/// The type former a global is bound to: its body is the former itself, or a
/// function over the former's parameters that gives the former applied to
/// them, as a `type` expression elaborates (`lang.md` 2.4).
fn bound_type_con<S: Terms>(kernel: &Kernel<'_, S>, id: GlobalId) -> Option<TypeConId> {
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
            Why::Reading(reading::Differs {
                statement: reading::Statement::Fact,
                number: 0,
                from: reading::From::Goal,
                stated: 0,
                read: 0,
            }),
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
            Why::Chosen,
            Why::Const,
            Why::Cell,
            Why::Dies,
            Why::FrameMark,
            Why::Whole,
            Why::Cut,
            Why::Mend,
            Why::NoPart,
            Why::Order,
            Why::Atomic,
            Why::Sequential,
            Why::Root,
            Why::Blocking,
            Why::Static,
            Why::Device,
            Why::Table,
            Why::Stored,
            Why::Subjective,
            Why::Hidden,
            Why::Tagged,
        ];
        let mut counted = 0;
        for why in &all {
            counted += match why {
                Why::Limit
                | Why::Malformed
                | Why::Meta
                | Why::NoBody
                | Why::Arity
                | Why::Mismatch
                | Why::NoBranch
                | Why::Coverage(_)
                | Why::Unproved
                | Why::Evidence
                | Why::Reading(_)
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
                | Why::Chosen
                | Why::Const
                | Why::Cell
                | Why::Dies
                | Why::FrameMark
                | Why::Whole
                | Why::Cut
                | Why::Mend
                | Why::NoPart
                | Why::Order
                | Why::Atomic
                | Why::Sequential
                | Why::Root
                | Why::Blocking
                | Why::Static
                | Why::Device
                | Why::Table
                | Why::Stored
                | Why::Subjective
                | Why::Hidden
                | Why::Tagged => 1,
            };
        }
        assert_eq!(counted, 45);
        all
    }

    /// A program of globals of type `Type` whose bodies are calls: global
    /// `at` calls `calls[at]` with `sizes[at]` literals, each its own term.
    fn program_of_calls(calls: &[usize], sizes: &[u64]) -> (Program, Vec<GlobalId>) {
        use lus_core::ids::LevelId;
        use lus_core::integer::IntegerType;
        use lus_core::signature::{GlobalDecl, GlobalKind};
        use lus_core::term::{Term, Unfold};
        let mut program = Program::new();
        let ty = program
            .store
            .add(Term::Sort(LevelId::new(0), SortClass::Any), Origin::CHECKER);
        let globals: Vec<GlobalId> = (0..calls.len())
            .map(|_| {
                program.signature.add_global(GlobalDecl {
                    name: Name(0),
                    ty,
                    body: None,
                    unfold: Unfold::Transparent,
                    kind: GlobalKind::Def,
                })
            })
            .collect();
        let mut next = 0u64;
        for (at, (&callee, &size)) in calls.iter().zip(sizes).enumerate() {
            let head = program
                .store
                .add(Term::Global(globals[callee]), Origin::CHECKER);
            let args: Vec<TermId> = (0..size)
                .map(|_| {
                    next += 1;
                    program
                        .store
                        .add(Term::Integer(IntegerType::U64, next), Origin::CHECKER)
                })
                .collect();
            let args = program.store.add_terms(&args);
            let body = program.store.add(Term::App(head, args), Origin::CHECKER);
            assert!(program.signature.set_global_body(globals[at], body).is_ok());
        }
        (program, globals)
    }

    #[test]
    fn the_costliest_cycle_is_dealt_first_to_the_kernel_given_least() {
        // Each global calls itself; their bodies hold 2, 40, 10 and 30
        // literals.
        let (program, globals) = program_of_calls(&[0, 1, 2, 3], &[2, 40, 10, 30]);
        let (store, signature, info) = (&program.store, &program.signature, &program.info);
        let mut deal = Deal::new(2);
        let owners = deal.module(store, signature, info, &globals);
        // 40 goes to the first kernel and 30 to the second; 10 to the
        // second, given less; then 2 to the first, given less now.
        assert_eq!(owners, vec![0, 0, 1, 1]);
        // The same core and count give the same deal.
        assert_eq!(
            Deal::new(2).module(store, signature, info, &globals),
            owners
        );
        // A later module goes first to the kernel given least so far.
        let later = deal.module(store, signature, info, &globals[..1]);
        assert_eq!(later, vec![1]);
    }

    #[test]
    fn a_cycle_goes_whole_to_one_kernel() {
        // 0 and 1 call each other, 2 and 3 call themselves.
        let (program, globals) = program_of_calls(&[1, 0, 2, 3], &[5, 5, 6, 6]);
        let (store, signature, info) = (&program.store, &program.signature, &program.info);
        for count in 1..5 {
            let owners = Deal::new(count).module(store, signature, info, &globals);
            assert_eq!(owners[0], owners[1]);
            assert!(owners.iter().all(|owner| *owner < count));
            let shares: Vec<GlobalId> = (0..count)
                .flat_map(|index| share_of(&globals, &owners, index))
                .collect();
            assert_eq!(shares.len(), globals.len());
        }
    }

    #[test]
    fn several_kernels_say_yes_where_one_does() {
        use lus_core::ids::LevelId;
        use lus_core::signature::{GlobalDecl, GlobalKind};
        use lus_core::term::{Term, Unfold};
        // Each global is `Type` at level 0, of type `Type` at level 1.
        let mut program = Program::new();
        let low = Term::Sort(LevelId::new(0), SortClass::Any);
        let high = Term::Sort(LevelId::new(1), SortClass::Any);
        let (body, ty) = (
            program.store.add(low, Origin::CHECKER),
            program.store.add(high, Origin::CHECKER),
        );
        let globals: Vec<GlobalId> = (0..7)
            .map(|_| {
                program.signature.add_global(GlobalDecl {
                    name: Name(0),
                    ty,
                    body: Some(body),
                    unfold: Unfold::Transparent,
                    kind: GlobalKind::Def,
                })
            })
            .collect();
        // A definition that gives a type is erased (`lang.md` 1.2).
        program.info.erased =
            vec![lus_core::check::Kind::Erased; program.signature.global_count() as usize];
        let (store, signature, info) = (&program.store, &program.signature, &program.info);
        let threads = Threads {
            count: 3,
            stack: 1 << 24,
        };
        assert_eq!(
            check_program(store, signature, info, &globals, &no_name, &[]),
            Ok(())
        );
        assert_eq!(
            check_program_dealt(store, signature, info, &globals, &no_name, &[], threads),
            Ok(())
        );
    }

    #[test]
    fn several_kernels_give_the_answer_and_the_refusals_of_one() {
        let threads = Threads {
            count: 3,
            stack: 1 << 24,
        };
        let (program, globals) = program_of_calls(&[0, 1, 2, 3, 4], &[3, 9, 1, 4, 7]);
        let (store, signature, info) = (&program.store, &program.signature, &program.info);
        let one = check_program(store, signature, info, &globals, &no_name, &[]);
        let dealt = check_program_dealt(store, signature, info, &globals, &no_name, &[], threads);
        assert_eq!(dealt, one);
        // Every body applies a literal of a type, which is no function: a
        // refusal on any kernel is the refusals of one kernel, each in its
        // place and in the order of the globals.
        assert!(one.is_err());
        let mut refusals = one.err().unwrap_or_default();
        refusals.dedup_by_key(|refusal| refusal.global);
        assert_eq!(refusals.len(), globals.len());
    }

    #[test]
    fn an_empty_program_passes() {
        let program = Program::new();
        assert_eq!(
            check_program(
                &program.store,
                &program.signature,
                &program.info,
                &[],
                &no_name,
                &[]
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
