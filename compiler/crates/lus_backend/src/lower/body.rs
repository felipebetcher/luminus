//! The body of one instance of a definition, lowered to the blocks of one
//! function: each term becomes the values of its leaves, a `match` on a
//! variant a switch, a `loop` a block and a jump, a lambda a function of its
//! own, and a call in tail position within one recursion cycle a jump
//! (`lang.md` 5).
//!
//! **One walk.** The blocks of a function are built apart from the program
//! (`Body`), so the walk holds them beside the table of leaves, which owns
//! the program and adds a variant, a struct, a symbol or a function whenever
//! a type or a call asks for one. Each construct asks the program what it
//! needs and writes its instructions at the same step, and a lambda met on
//! the way is built as a function of its own while the one around it is
//! open.
//!
//! **Where a value goes.** A term is lowered to the list of its leaves. In
//! tail position it is not handed back but sent where the value of the
//! function or of a `loop` goes: a `Return`, a jump to the block where the
//! branches of a `match` meet, or a `TailCall`. A block that ends, by a jump,
//! a return or `exit`, leaves the walk with no open block, and nothing after
//! it is walked: the runtime IR has no block that the entry does not
//! reach.
//!
//! **One back edge.** The first call of a loop's name jumps to its header,
//! and the first tail call of a function to itself is a tail call. A second
//! one makes a block that takes the parameters of the header or of the
//! function and goes there, and sends the first there too, as every later
//! one goes. A loop then has one back edge, as a `for` of C has, and so has
//! the loop LLVM makes of a function's tail calls to itself: the turns that
//! differ meet before the next, and LLVM finds a step it can count and
//! vectorize.
//!
//! **Erasure.** An argument whose binder is erased is not lowered. One whose
//! binder is named at runtime but has no size is lowered for what it does
//! and gives no leaf, and so is a binding of no size. A binder, a binding and
//! a state are present by the class of their type (`erase.rs`). A `match` on
//! a binding that is erased is lowered by rule 5 of `lang.md` 1.3 without
//! reading it.
//!
//! **Function values.** A lambda and a local function capture erased
//! variables only (`lang.md` 2.5; the checker refuses any other capture), so
//! each is a function of its own with its own parameters and nothing else,
//! and a function value is one code leaf, its address (`lang.md` 5). A
//! runtime variable of the scope around, one with leaves or a token with
//! none, is a capture, and a defect when it reaches the lowering.
//!
//! **`self` of a local function** is that function, closed like any other:
//! inside its body, and inside a lambda written there (`lang.md` 2.5), a
//! call of it is a direct call and its value is its address. It is known
//! before its body is walked.
//!
//! **Keys.** A key is nothing at the call: the instance is compiled for its
//! value, which the scope defines. At each mention it stands as that value,
//! and so does a path on it; a call through a field of it that names a
//! function is a direct call; a `match` on it compiles to the branch taken,
//! whose fields stand as their values; and a call closed over the keys is
//! computed at the instance by the strict evaluator (`lang.md` 2.15).
//!
//! **Top-level values.** A mention of a definition that is not a function is
//! its value form, lowered in place as operands, and never a call
//! (`lang.md` 5).
//!
//! **Constants.** The value a `.pointer` of a constant points to is in read-only
//! static data, where every value form is emitted, once (`constant.rs`,
//! `lang.md` 2.15).
//!
//! **A parameter given back in place.** A binder of a definition that a
//! field of its result names, with the same layout, and that holds more than
//! two words, is not passed as its leaves and returned as its leaves: the
//! function takes the address of a cell that holds it, and leaves there what
//! it gives back (`lang.md` 5). The binder lives in that cell, so a field of
//! it is one load, and what the
//! function returns for it is stored there, leaf by leaf, except a leaf that
//! was read from its own place and is still there. Returning the binder
//! itself writes nothing. The caller holds the value in a slot of its frame
//! for the call, or hands on the cell of its own binder when it gives that
//! binder up. With two words or fewer the leaves are in registers both ways.
//! A function value, and what C calls, is a function of the plain
//! convention that makes the slot and calls this one.
//!
//! **A held array in the result** (`lang.md` 5). An array of more leaves
//! than a value lists is in a slot of the frame, which the return ends. So
//! the caller makes a slot for each such leaf of the result, and passes its
//! address after the arguments; the function copies the array there before
//! it returns, and the value of the call holds the caller's slot. A call in
//! tail position hands on the slots it was given. One in a binder given back
//! in place is in that binder's cell already.
//!
//! **A held array that goes round.** Each turn of a loop makes the slots of
//! its body again, so the held array of a state is in one slot made before
//! the loop, and each jump to the top writes the next value into it. A
//! function of a recursion cycle takes such a binder in a slot the frame
//! that entered the cycle owns, and the slots of the other functions of the
//! cycle after its binders: a call that enters the cycle copies the array
//! into a new slot and makes the others, and a tail call, which ends the
//! frame, writes the next value into the slot of the function it goes to
//! (`lang.md` 5).
//!
//! **Aliases.** A definition whose value is another global, as a re-export
//! `pub ArrayList = std.vec.ArrayList;` is, is that global: a mention or a call of it is
//! one of the global it names, and it has no function of its own
//! (`lang.md` 5).

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

use lus_core::check::action::binds_a_new_value;
use lus_core::check::alias;
use lus_core::check::closed;
use lus_core::check::erased::is_zero_function;
use lus_core::check::typing::type_of_at;
use lus_core::class::{Class4, Locals, class_of};
use lus_core::eval::{Cx, Unfolding, close_body, eval, force, force_at_with, open_telescope};
use lus_core::level::LevelGraph;
use lus_core::quote::{QuoteMode, quote};
use lus_core::strict::{self, Stop};
use lus_core::value::{Closure, Env, Head, UnfoldHead, Value};
use lus_term::check::CheckInfo;
use lus_term::error::MAX_DEPTH;
use lus_term::ids::TermId;
use lus_term::ids::{Class, FixId, GlobalId, Ix, LetId, Lvl, Mark, MatchId, Name, Origin};
use lus_term::integer::{IntegerType, Width};
use lus_term::library::Known;
use lus_term::signature::GlobalKind;
use lus_term::term::{FixKind, InPlace, PiClass, Range, Term, Written};

use super::elide::{Role, Roles};
use super::erase::{
    Callee, Held, MatchKind, Presence, Scope, call_presences, core_error, definition_runs,
    erased_scrutinee, held, let_presence, mark_of, match_kind, open_fields_in, presence,
    runtime_position_check,
};
use super::externs::{ExternArg, ExternCall, Externs};
use super::facts::{FactsOf, LeafFact, Sized, facts_of, power_of_two, total};
use super::instance::{Instances, main_of};
use super::leaves::{LeafError, Leaves};
use super::names::rewrite;
use super::types::{children, free_levels};
use super::{Entries, ErasedUse, Exported, Instance, InstanceArg, LowerError, no_layout};
use crate::layout::{Layouts, Target};
use crate::rir::build::{Body, BuildError};
use crate::rir::{
    BlockId, DataId, Datum, End, FuncId, FunctionFacts, Lay, LayoutId, MOST_LEAVES, Op, Program,
    SymbolId, Ty, ValueId, VectorTy,
};

mod constant;
pub(super) mod memory;
mod vector;

use memory::{Block, Fields, HeldParts, LeafPaths, Part, Repeat, SlotPlan};

/// Lowers every instance that a runtime position reaches from `main`, and
/// from each of `roots`, each once, into one program. Every instance that
/// cannot be lowered gives its error, and the program is given only when
/// none failed.
///
/// `main`, when there is one, is checked for its type first, and is the
/// program's entry. A root is lowered at the one instance that fixes
/// nothing, so a root has no `Type` binder and no key. Each of `constants`
/// is a top-level definition that is a value in the program: its value goes
/// into read-only static data, where `.pointer` of it points (`lang.md` 2.15).
/// Each of `exports` that is a C symbol is lowered as a root is, and C calls
/// it under its name (`lang.md` 5).
/// `names` gives the text of a name and `global_name` the qualified name of
/// a global, `module.name`, which name the functions of the program. Beside
/// the program come the `dereferenceable` facts that wait for the target,
/// and the constant of each of `constants`, in order.
pub fn lower_program<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    info: &CheckInfo,
    names: &dyn Fn(Name) -> String,
    global_name: &dyn Fn(GlobalId) -> String,
    entries: Entries<'_>,
    target: Target,
) -> Result<Lowered, Vec<LowerError>> {
    let first = Setting {
        target,
        kin: None,
        cells: None,
    };
    let (lowered, again) = lower_walk(cx, levels, info, names, global_name, entries, first)?;
    match again {
        None => Ok(lowered),
        // A call in tail position between two instances of a cycle with a
        // `Type` binder or a key found no slot for a held array, or two
        // instances that call each other in tail position give back other
        // fields in place: the walk has met every instance and every such
        // call now, so a second one declares each instance with the slots
        // of those it reaches and the cells of its cycle's convention, as a
        // collector of instances runs before code is made (`lang.md` 5).
        Some((kin, cells)) => {
            let second = Setting {
                target,
                kin: Some(kin),
                cells: Some(cells),
            };
            lower_walk(cx, levels, info, names, global_name, entries, second)
                .map(|(lowered, _)| lowered)
        }
    }
}

/// What a first walk found that a second needs: the instances each
/// instance of a cycle reaches, and the cells of each convention.
type Again = (Kin, Cells);

/// The machine a walk lowers for, and what an earlier walk found of the
/// instances of the recursion cycles: those each instance of a cycle with a
/// `Type` binder or a key reaches, and the cells of each instance's
/// convention.
struct Setting {
    target: Target,
    kin: Option<Kin>,
    cells: Option<Cells>,
}

/// One walk over the program. Beside what it lowered, it gives what it
/// found of the instances of the cycles with a `Type` binder or a key, when
/// a call in tail position between two of them found no slot.
fn lower_walk<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    info: &CheckInfo,
    names: &dyn Fn(Name) -> String,
    global_name: &dyn Fn(GlobalId) -> String,
    entries: Entries<'_>,
    setting: Setting,
) -> Result<(Lowered, Option<Again>), Vec<LowerError>> {
    let Setting { target, kin, cells } = setting;
    let Entries {
        main,
        roots,
        constants,
        exports,
    } = entries;
    if let Some(main) = main {
        main_of(cx, levels, info, names, main).map_err(|error| vec![error])?;
    }
    let main = main.map(|main| alias_target(cx, main));
    let instances = Instances::new(cx).map_err(|error| vec![error])?;
    let mut externs = Externs::new(cx);
    externs.set_target(target);
    let mut leaves = Leaves::new();
    leaves.declare_types(cx);
    leaves.set_target(target);
    let first = main.or_else(|| roots.first().copied());
    let region = cx.region();
    let mut lowering = Lowering {
        cx,
        levels,
        info,
        names,
        global_name,
        instances,
        externs,
        scope: Scope::new(region),
        origins: BTreeMap::new(),
        binder_names: BTreeMap::new(),
        refused: BTreeMap::new(),
        declared: BTreeMap::new(),
        wrappers: BTreeMap::new(),
        export_entries: BTreeMap::new(),
        recursive: BTreeMap::new(),
        self_types: BTreeMap::new(),
        lambdas: 0,
        plain_lambdas: BTreeSet::new(),
        local_cycles: 0,
        local_selves: Vec::new(),
        current: first.unwrap_or(GlobalId::new(0)),
        current_args: Vec::new(),
        statics: BTreeMap::new(),
        constants: BTreeMap::new(),
        values: Vec::new(),
        consts: BTreeSet::new(),
        ending: closed::Table::new(),
        closed_lambdas: BTreeMap::new(),
        sized: Vec::new(),
        roles: Roles::new(),
        alias: alias::Table::new(),
        target,
        cycle_slots: BTreeMap::new(),
        kin,
        tail_calls: BTreeSet::new(),
        short: false,
        cells,
        joined: BTreeSet::new(),
        gives: BTreeMap::new(),
        unbounded: false,
    };
    let origin = first.map_or(Origin::CHECKER, |first| lowering.origin_of_global(first));
    let mut main_number = None;
    if let Some(main) = main {
        // `main` fixes nothing: its hidden place and `host` are plain.
        let instance = lowering.root_instance(main).map_err(|error| vec![error])?;
        let number = lowering
            .instances
            .enter(instance, origin)
            .map_err(|error| vec![error])?;
        main_number = Some(number);
    }
    for root in roots {
        let root = alias_target(lowering.cx, *root);
        let instance = lowering.root_instance(root).map_err(|error| vec![error])?;
        let at = lowering.origin_of_global(root);
        lowering
            .instances
            .enter(instance, at)
            .map_err(|error| vec![error])?;
    }
    let mut errors = Vec::new();
    let mut exported = Vec::new();
    for export in exports {
        match lowering.export(&mut leaves, main, export) {
            Ok(Some(found)) => exported.push(found),
            Ok(None) => {}
            Err(error) => errors.push(error),
        }
        lowering.scope = Scope::new(lowering.cx.region());
    }
    // A constant may hold the address of a function, whose instance joins
    // the ones lowered below.
    let mut data = Vec::with_capacity(constants.len());
    for constant in constants {
        match lowering.constant_of_global(&mut leaves, *constant) {
            Ok(id) => data.push(id),
            Err(error) => errors.push(error),
        }
        lowering.scope = Scope::new(lowering.cx.region());
        lowering.consts.clear();
    }
    while let Some(instance) = lowering.instances.next() {
        let Some(at) = lowering.instances.number(&instance) else {
            errors.push(internal(
                origin,
                "an instance of the worklist has no number",
            ));
            continue;
        };
        let done = lowering.instance_job(&mut leaves, at, &instance);
        // An instance whose declaration failed fails again in each caller
        // and in its own job, with the one error: it is reported once.
        if let Err(error) = done
            && !errors.contains(&error)
        {
            errors.push(error);
        }
    }
    // C has one prototype for a name: an export is the definition of a
    // symbol the program declares only with the very C types of it
    // (`lang.md` 5).
    for found in &exported {
        let declared = lowering.externs.symbol(&found.export.name).and_then(|id| {
            let symbol = leaves.builder().program().symbol(id)?;
            Some(((symbol.params.clone(), symbol.result), symbol.variadic))
        });
        let own = (found.export.params.clone(), found.export.result);
        match declared {
            Some((first, variadic)) if first != own || variadic => {
                errors.push(LowerError::SymbolHasTwoTypes {
                    origin: lowering.origin_of_global(found.global),
                    declared: found.global,
                    symbol: found.export.name.clone(),
                    first,
                    second: own,
                    variadic: [variadic, false],
                });
            }
            _ => {}
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    let main_func = match main_number {
        Some(number) => Some(
            lowering
                .declared
                .get(&number)
                .map(|declared| declared.func)
                .ok_or_else(|| vec![internal(origin, "main has no function")])?,
        ),
        None => None,
    };
    let laid = leaves.laid();
    let (_, mut builder) = leaves.into_parts();
    for found in exported {
        builder
            .export(found.export)
            .map_err(|_| vec![internal(origin, "the runtime IR refused an export")])?;
    }
    if let Some(func) = main_func {
        builder
            .set_main(func)
            .map_err(|_| vec![internal(origin, "the runtime IR refused main")])?;
    }
    let sized = std::mem::take(&mut lowering.sized);
    let roles = std::mem::take(&mut lowering.roles);
    let lambdas = std::mem::take(&mut lowering.plain_lambdas);
    let cells = cells_of(&lowering.joined, &lowering.gives, origin).map_err(|error| vec![error])?;
    let again = (lowering.short || lowering.cells.is_none() && !cells.is_empty())
        .then(|| (kin_of(&lowering.tail_calls), cells));
    builder
        .finish()
        .map(|program| {
            let lowered = Lowered {
                program,
                sized,
                data,
                laid,
                roles,
                lambdas,
            };
            (lowered, again)
        })
        .map_err(|_| vec![internal(origin, "a function of the program has no body")])
}

/// What the walk of a whole program gives.
pub struct Lowered {
    /// The program.
    pub program: Program,
    /// The `dereferenceable` facts that wait for the target.
    pub sized: Vec<Sized>,
    /// The constant in static data of each definition the caller named, in
    /// order.
    pub data: Vec<DataId>,
    /// Every type laid out: its term under the one binder of the
    /// placeholder of the keys, and what a place of it holds.
    pub laid: Vec<(TermId, Lay)>,
    /// What each parameter of the function of each instance is: the copies
    /// of held values that are dropped read it.
    pub roles: Roles,
    /// The function of each lambda that is no local function: one that only
    /// forwards is dropped.
    pub lambdas: BTreeSet<FuncId>,
}

/// A definition C calls: the function its entry calls, and its C prototype.
struct Export {
    global: GlobalId,
    export: crate::rir::Export,
}

// ---- what the walk keeps -----------------------------------------------------

/// The function of an instance, declared the first time a call asks for it.
#[derive(Clone, Debug)]
struct Declared {
    func: FuncId,
    /// What the function takes for each binder of the signature, in order:
    /// its leaves, none for one that has none, or the one address of a
    /// binder given back in place.
    params: Vec<Vec<Ty>>,
    /// The leaves of each binder as a value, in order: what a caller has
    /// of it.
    plain: Vec<Vec<Ty>>,
    /// How each binder that is given back in place is, in order
    /// (`lang.md` 5).
    given: Vec<Option<Given>>,
    /// The fields of the result given back in a cell the caller passes
    /// with no binder of the function's own, by their start: those of the
    /// cycle's convention that no binder gives back (`lang.md` 5). The
    /// function takes their addresses after its binders, and writes each
    /// field there when it returns.
    cells: Vec<Given>,
    /// What each binder of the signature is at runtime.
    presences: Vec<Presence>,
    /// What each leaf of each binder is as an address, in the order of
    /// `params`.
    kinds: Vec<Vec<LeafFact>>,
    /// The leaves the function gives back: those of its result, without
    /// the ones of a binder given back in place.
    results: Vec<Ty>,
    /// What each of `results` is as an address, in the same order, or
    /// nothing when that is not known.
    result_kinds: Vec<LeafFact>,
    /// The leaves of its result as a value: what a caller has of it.
    whole: Vec<Ty>,
    /// The recursion cycle the function belongs to (`lang.md` 5).
    cycle: Option<u32>,
    /// The held arrays of each binder, in order, when the function is of a
    /// recursion cycle: each is passed in a slot the caller owns and hands
    /// over, which a call in tail position to the same function writes the
    /// next value into (`lang.md` 5). Empty for any other function, and for
    /// a binder given back in place.
    owned: Vec<Outs>,
    /// The slots of the held arrays of the binders of the other functions of
    /// its recursion cycle, which the frame that entered the cycle owns: a
    /// jump to one of them writes the next value there (`lang.md` 5).
    hidden: Hidden,
    /// The leaves of the result, but those of the binders given back in
    /// place, that are the address of a held array: the caller passes a
    /// slot for each, after the binders, and the function writes the array
    /// there (`lang.md` 5).
    outs: Outs,
    /// The same among the leaves of the whole result: what a function of the
    /// plain convention takes a slot for.
    plain_outs: Outs,
}

/// What a function of the plain convention, made to call another, takes and
/// gives back (`lang.md` 5).
#[derive(Clone, Copy)]
struct Plain<'p> {
    /// The leaves of each binder.
    binders: &'p [Vec<Ty>],
    /// How the function it calls takes each binder given back in place.
    given: &'p [Option<Given>],
    /// The fields it gives back in a cell with no binder.
    cells: &'p [Given],
    /// The leaves of the result.
    whole: &'p [Ty],
    /// The held arrays of the result, each in a slot of the caller.
    outs: &'p Outs,
    /// The held arrays of each binder that the function it calls takes in
    /// a slot its caller owns.
    owned: &'p [Outs],
    /// The slots of the other functions of its cycle that it takes too.
    hidden: &'p Hidden,
}

/// A held array of a binder of a function of a recursion cycle: the
/// instance, the binder and the place among its leaves.
type SlotKey = (Instance, usize, usize);

/// The instances of each recursion cycle with a `Type` binder or a key that
/// each instance reaches by calls in tail position, itself left out: the
/// slots of their held arrays are its hidden parameters (`lang.md` 5).
type Kin = BTreeMap<Instance, Vec<Instance>>;

/// The slots of the held arrays of the binders of the functions of a
/// recursion cycle, with what each holds.
type Hidden = Vec<(SlotKey, Lay)>;

/// The cells each instance of a recursion cycle takes for fields of its
/// result that it gives back in place with no binder of its own: those
/// another instance of its convention gives back in place (`lang.md` 5).
type Cells = BTreeMap<Instance, Vec<Given>>;

/// The leaves of a result that are the address of an array held in memory,
/// each by its place among the leaves and with the layout of the array: the
/// caller makes a slot for each and passes its address, and the function
/// writes the array there, as `sret` does in C (`lang.md` 5).
type Outs = Vec<(usize, Lay)>;

/// A binder given back in place: the function takes the address of a cell
/// that holds it and leaves there the field of its result that names it
/// (`lang.md` 5).
#[derive(Clone, PartialEq, Eq, Debug)]
struct Given {
    /// What the cell holds, and where each leaf sits in it.
    slot: SlotPlan,
    /// Which field of the result names the binder.
    field: usize,
    /// Where the leaves of that field start among the leaves of the result.
    start: usize,
}

impl Given {
    /// How many leaves the binder has.
    fn len(&self) -> usize {
        self.slot.paths.len()
    }
}

/// A field of the result of the function being walked that is given back
/// in place: that of a binder, or one of a cell of the cycle's convention.
#[derive(Clone, Debug)]
struct Back {
    /// The level of the binder, or `None` for a cell with no binder.
    level: Option<Lvl>,
    given: Given,
    /// The address the function was handed.
    address: ValueId,
}

/// What a call does with one binder of its callee that is given back in
/// place.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Hand {
    /// The argument is stored in a slot of the caller, whose address is
    /// handed over.
    Slot,
    /// The argument is a binder of the caller that is given back in place
    /// itself, and that the caller gives up: its cell is handed on, and
    /// nothing is stored. The number is that of the caller's binder among
    /// the ones it gives back.
    On(usize),
    /// The same in a tail call, where the argument is another value: it is
    /// stored in the cell of the caller's binder, which is handed on.
    Into(usize),
}

/// A lambda or a local function built as a function of its own.
#[derive(Clone, Debug)]
struct Closed {
    func: FuncId,
    /// The function whose address the value holds: `func` itself, or for a
    /// local function, which has a cycle of its own, a function without a
    /// cycle that calls it.
    address: FuncId,
    /// The held arrays of each binder that `func` takes in a slot its
    /// caller owns.
    owned: Vec<Outs>,
    /// The held arrays of its result, each in a slot of the caller.
    outs: Outs,
}

/// The arms of a switch on a variant.
struct Arms {
    /// The constructor of each branch, and the leaves it takes.
    arms: Vec<(u32, Vec<Ty>)>,
    /// The constructors that go to the catch-all, and the leaves of each.
    defaults: Vec<(u32, Vec<Ty>)>,
    /// The leaves of the result when the branches meet in a block.
    join: Option<Vec<Ty>>,
}

/// Where the value of a term goes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Tail {
    /// It is handed back to the term around it.
    No,
    /// It is sent to this exit of the walk: the term is in tail position.
    To(usize),
}

/// Where a value in tail position is sent.
#[derive(Clone, Debug)]
enum Exit {
    /// The function returns it.
    Return,
    /// A jump to the block where the branches of a `match` or the ways out
    /// of a `loop` meet. The block is made when the first value arrives, so a
    /// block no branch reaches is never made.
    Join {
        block: Option<(BlockId, Vec<ValueId>)>,
        types: Vec<Ty>,
    },
}

/// What a call of a name bound in the body means.
#[derive(Clone, Debug)]
enum SelfCall {
    /// The name of a `loop`: a jump to its header.
    Loop {
        header: BlockId,
        presences: Vec<Presence>,
        /// How many leaves each state has by its type.
        sizes: Vec<usize>,
        /// The slot of each held array of the states, by its place among
        /// their leaves.
        slots: Vec<(usize, ValueId, Lay)>,
    },
    /// The name of a local function, inside its body and the lambdas written
    /// there.
    Function {
        func: FuncId,
        presences: Vec<Presence>,
        cycle: Option<u32>,
        results: Vec<Ty>,
        /// The held arrays of each binder, each in a slot the caller owns.
        owned: Vec<Outs>,
        /// The held arrays of its result, which go back in slots of the
        /// caller.
        outs: Outs,
    },
}

/// The name of a local function inside its body: the function a call of it
/// calls, and the address its value is.
#[derive(Clone, Debug)]
struct LocalSelf {
    level: Lvl,
    call: SelfCall,
    address: FuncId,
}

/// The walk over the body of one function: the blocks being written, and the
/// table of leaves, which owns the program they are checked against.
struct Walk<'b, 'r> {
    leaves: &'b mut Leaves<'r>,
    body: Body,
    /// False once the block ends: nothing after it runs, and nothing after
    /// it is walked.
    live: bool,
    /// The open block.
    block: Option<BlockId>,
    /// The leaves of each level that has them.
    env: Vec<Option<Vec<ValueId>>>,
    /// The levels that live in a cell: the address of the cell and where
    /// each leaf sits in it.
    slots: BTreeMap<u32, (ValueId, LeafPaths)>,
    exits: Vec<Exit>,
    selves: Vec<(Lvl, SelfCall)>,
    /// The first level of the function's own scope: a variable below it is
    /// one of the scope around a lambda or a local function, which may be
    /// read only when it is erased.
    base: Lvl,
    /// The lambdas and local functions already built, by their term.
    built: BTreeMap<TermId, Closed>,
    results: Vec<Ty>,
    cycle: Option<u32>,
    /// The leaves of the result as a value: `results`, and the leaves of
    /// the binders given back in place where their fields stand.
    whole: Vec<Ty>,
    /// The binders given back in place, in the order of their fields in the
    /// result.
    backs: Vec<Back>,
    /// The leaves read from the cell of such a binder: the address, which
    /// leaf of the cell, the block the load stands in, and how many
    /// instructions that block had once the load was written.
    read_back: BTreeMap<ValueId, (ValueId, usize, BlockId, usize)>,
    /// The levels bound to `[e; n]` that a write fills a cell with by a
    /// loop (`lang.md` 5), by level.
    repeats: BTreeMap<u32, Repeat>,
    /// `memcpy`, once the function moves an array held in memory
    /// (`lang.md` 5).
    copy: Option<SymbolId>,
    /// The slots the caller passed for the held arrays of the result: the
    /// place of each among the leaves the function returns, its address and
    /// its layout.
    outs: Vec<(usize, ValueId, Lay)>,
    /// The slot of each held array of a binder that the caller owns, by the
    /// binder and the place among its leaves.
    owned: BTreeMap<(usize, usize), ValueId>,
    /// The slots of the held arrays of the other functions of the cycle.
    hidden: BTreeMap<SlotKey, ValueId>,
    /// The function being written, when it is one.
    func: Option<FuncId>,
    /// `memmove`, once a value is written into a slot it may come from.
    moves: Option<SymbolId>,
    /// Where each loop goes round from, by its header, and the function's
    /// tail calls to itself, by the entry.
    latches: BTreeMap<BlockId, Latch>,
}

/// Where a block goes round to: the header of a loop, or the start of the
/// function, by a tail call of it.
#[derive(Clone, Copy, Debug)]
enum Round {
    Loop(BlockId),
    Itself(FuncId),
}

/// Where a loop or a function goes round from.
#[derive(Clone, Copy, Debug)]
enum Latch {
    /// One block goes round, straight.
    One(BlockId),
    /// Several do, through this block.
    Made(BlockId),
}

impl<'b, 'r> Walk<'b, 'r> {
    /// A walk that writes `body`, of a function in the recursion cycle
    /// `cycle`, and the parameters of its entry block, which takes `params`
    /// and is open.
    fn new(
        leaves: &'b mut Leaves<'r>,
        mut body: Body,
        params: &[Ty],
        base: Lvl,
        results: Vec<Ty>,
        cycle: Option<u32>,
        origin: Origin,
    ) -> Result<(Walk<'b, 'r>, Vec<ValueId>), LowerError> {
        if let Some(cycle) = cycle {
            body.set_cycle(cycle);
        }
        let mut walk = Walk {
            leaves,
            body,
            live: true,
            block: None,
            env: Vec::new(),
            slots: BTreeMap::new(),
            exits: vec![Exit::Return],
            selves: Vec::new(),
            base,
            built: BTreeMap::new(),
            whole: results.clone(),
            results,
            cycle,
            backs: Vec::new(),
            read_back: BTreeMap::new(),
            repeats: BTreeMap::new(),
            copy: None,
            outs: Vec::new(),
            owned: BTreeMap::new(),
            hidden: BTreeMap::new(),
            func: None,
            moves: None,
            latches: BTreeMap::new(),
        };
        let (entry, values) = walk.new_block(params, origin)?;
        walk.resume(entry, origin)?;
        Ok((walk, values))
    }

    /// The leaves bound to a level. A level bound so is in registers until
    /// a cell is given it.
    fn bind(&mut self, level: Lvl, leaves: Option<Vec<ValueId>>) {
        self.slots.remove(&level.0);
        self.repeats.remove(&level.0);
        let at = level.0 as usize;
        if self.env.len() <= at {
            self.env.resize(at.saturating_add(1), None);
        }
        if let Some(slot) = self.env.get_mut(at) {
            *slot = leaves;
        }
    }

    /// Adds an instruction to the open block. A slot of an array nested past
    /// the one limit of nesting is a limit of the compiler (LUS9002).
    fn op(&mut self, op: Op, origin: Origin) -> Result<Vec<ValueId>, LowerError> {
        self.body
            .op(self.leaves.builder().program(), op)
            .map_err(|error| match error {
                BuildError::ArrayTooDeep => LowerError::TooDeep { origin },
                _ => internal(origin, "the runtime IR refused an instruction"),
            })
    }

    /// The one value an instruction defines.
    fn one(&mut self, op: Op, origin: Origin) -> Result<Vec<ValueId>, LowerError> {
        let values = self.op(op, origin)?;
        if values.len() != 1 {
            return Err(internal(origin, "an instruction gave other than one value"));
        }
        Ok(values)
    }

    /// Ends the open block. Nothing after it is walked.
    fn end(&mut self, end: End, origin: Origin) -> Result<(), LowerError> {
        self.body
            .end(self.leaves.builder().program(), end)
            .map_err(|_| internal(origin, "the runtime IR refused the end of a block"))?;
        self.live = false;
        self.block = None;
        Ok(())
    }

    /// Makes a block, and leaves the open block open.
    fn new_block(
        &mut self,
        params: &[Ty],
        origin: Origin,
    ) -> Result<(BlockId, Vec<ValueId>), LowerError> {
        let made = self
            .body
            .block(self.leaves.builder().program(), params)
            .map_err(|_| internal(origin, "the runtime IR refused a block"))?;
        if let Some(open) = self.block {
            self.body
                .at(open)
                .map_err(|_| internal(origin, "the runtime IR lost a block"))?;
        }
        Ok(made)
    }

    /// Goes on in a block that a jump or a switch reaches.
    fn resume(&mut self, block: BlockId, origin: Origin) -> Result<(), LowerError> {
        self.body
            .at(block)
            .map_err(|_| internal(origin, "the runtime IR lost a block"))?;
        self.block = Some(block);
        self.live = true;
        Ok(())
    }

    /// Adds an exit where values meet in a block of these leaves, the value
    /// of a `match` or a `loop`.
    fn join(&mut self, types: Vec<Ty>) -> usize {
        self.exits.push(Exit::Join { block: None, types });
        self.exits.len().saturating_sub(1)
    }

    /// True when the exit is the function's return.
    fn returns(&self, exit: usize) -> bool {
        matches!(self.exits.get(exit), Some(Exit::Return))
    }

    /// Sends a value in tail position to its exit. The block ends.
    fn send(
        &mut self,
        exit: usize,
        leaves: Vec<ValueId>,
        origin: Origin,
    ) -> Result<(), LowerError> {
        self.send_kept(exit, leaves, &[], origin)
    }

    /// The same, where the exit is the function's return and the leaves of
    /// some binders given back in place are left out, because their cells
    /// hold them already: `kept` numbers those binders among `backs`.
    ///
    /// What the function returns for any other binder given back in place
    /// is stored in its cell (`lang.md` 5), but for a leaf that was read
    /// from that very place in this block with nothing written since: it is
    /// there. Every leaf was read before the first store, so two binders
    /// may give each other's value back.
    fn send_kept(
        &mut self,
        exit: usize,
        leaves: Vec<ValueId>,
        kept: &[usize],
        origin: Origin,
    ) -> Result<(), LowerError> {
        if !self.live {
            return Ok(());
        }
        let (target, types) = match self.exits.get(exit) {
            Some(Exit::Return) => {
                let wrong = || {
                    internal(
                        origin,
                        "a value returned with other leaves than the result's type",
                    )
                };
                let backs = self.backs.clone();
                let mut rest = leaves.as_slice();
                let mut returned = Vec::with_capacity(self.results.len());
                let mut stores: Vec<(&Back, usize, ValueId)> = Vec::new();
                let mut at = 0usize;
                for (number, back) in backs.iter().enumerate() {
                    let before = back.given.start.checked_sub(at).ok_or_else(wrong)?;
                    let (taken, others) = rest.split_at_checked(before).ok_or_else(wrong)?;
                    returned.extend_from_slice(taken);
                    rest = others;
                    at = back.given.start.saturating_add(back.given.len());
                    if kept.contains(&number) {
                        continue;
                    }
                    let (own, others) =
                        rest.split_at_checked(back.given.len()).ok_or_else(wrong)?;
                    rest = others;
                    for (leaf, value) in own.iter().enumerate() {
                        if !self.is_there(back.address, leaf, *value) {
                            stores.push((back, leaf, *value));
                        }
                    }
                }
                returned.extend_from_slice(rest);
                // A held array of the result goes into the slot its caller
                // passed, unless it was made there.
                for (place, address, lay) in self.outs.clone() {
                    let value = *returned.get(place).ok_or_else(wrong)?;
                    if value != address {
                        memory::copy_held(self, address, value, &lay, origin)?;
                    }
                }
                let taken: Outs = self
                    .outs
                    .iter()
                    .map(|(place, _, lay)| (*place, lay.clone()))
                    .collect();
                let returned = without(&returned, &taken);
                if returned.len() != self.results.len() {
                    return Err(wrong());
                }
                for (back, leaf, value) in stores {
                    let one = back
                        .given
                        .slot
                        .paths
                        .get(leaf..leaf.saturating_add(1))
                        .ok_or_else(|| internal(origin, "a leaf past the cell that holds it"))?
                        .to_vec();
                    memory::store_all(self, back.address, &one, &[value], origin)?;
                }
                return self.end(End::Return(returned), origin);
            }
            Some(Exit::Join { block, types }) => {
                (block.as_ref().map(|(block, _)| *block), types.clone())
            }
            None => return Err(internal(origin, "a value sent to no exit")),
        };
        if leaves.len() != types.len() {
            return Err(internal(
                origin,
                "a value joined with other leaves than the join's type",
            ));
        }
        let target = match target {
            Some(block) => block,
            None => {
                let (block, params) = self.new_block(&types, origin)?;
                if let Some(Exit::Join { block: slot, .. }) = self.exits.get_mut(exit) {
                    *slot = Some((block, params));
                }
                block
            }
        };
        self.end(
            End::Jump {
                to: target,
                args: leaves,
            },
            origin,
        )
    }

    /// After the branches that meet at a join: the walk goes on in its block
    /// when one of them reached it, with its parameters as the value.
    fn after_join(&mut self, exit: usize, origin: Origin) -> Result<Vec<ValueId>, LowerError> {
        let block = match self.exits.get(exit) {
            Some(Exit::Join { block, .. }) => block.clone(),
            _ => return Err(internal(origin, "a join that is no join")),
        };
        let Some((block, params)) = block else {
            self.live = false;
            self.block = None;
            return Ok(Vec::new());
        };
        self.resume(block, origin)?;
        Ok(params)
    }

    /// The binder given back in place that lives at a level, by its number
    /// among them.
    fn back_at(&self, level: Lvl) -> Option<usize> {
        self.backs.iter().position(|back| back.level == Some(level))
    }

    /// Notes that these values were read from the cell of a binder given
    /// back in place, from its leaf `first` on, in the open block.
    fn note_read(&mut self, level: Lvl, first: usize, values: &[ValueId]) {
        let Some(address) = self
            .back_at(level)
            .and_then(|number| self.backs.get(number))
            .map(|back| back.address)
        else {
            return;
        };
        let Some(block) = self.block else {
            return;
        };
        let Some(after) = self.body.open_insts().map(<[_]>::len) else {
            return;
        };
        for (place, value) in values.iter().enumerate() {
            let read = (address, first.saturating_add(place), block, after);
            self.read_back.insert(*value, read);
        }
    }

    /// True when a leaf of a cell holds this value already: the value was
    /// read from that very leaf in the open block, and every instruction
    /// of the block after that load leaves memory as it was.
    fn is_there(&self, address: ValueId, leaf: usize, value: ValueId) -> bool {
        let Some((from, at, block, after)) = self.read_back.get(&value).copied() else {
            return false;
        };
        if (from, at, Some(block)) != (address, leaf, self.block) {
            return false;
        }
        self.body
            .open_insts()
            .and_then(|insts| insts.get(after..))
            .is_some_and(|since| since.iter().all(|inst| reads_only(&inst.op)))
    }

    /// Whether a runtime variable is one of the scope around the function: a
    /// runtime capture, which the checker refuses (LUS4004).
    fn captures(&self, level: Lvl) -> bool {
        level < self.base
    }

    /// Ends the open block by going round with these arguments: straight
    /// for the first block that does, through one block for all of them
    /// once there are two.
    fn go_round(
        &mut self,
        round: Round,
        args: Vec<ValueId>,
        origin: Origin,
    ) -> Result<(), LowerError> {
        let key = match round {
            Round::Loop(header) => header,
            Round::Itself(_) => BlockId::new(0),
        };
        let with_args = |args: Vec<ValueId>| match round {
            Round::Loop(header) => End::Jump { to: header, args },
            Round::Itself(func) => End::TailCall { func, args },
        };
        let from = self
            .block
            .ok_or_else(|| internal(origin, "a block goes round with no block open"))?;
        let latch = match self.latches.get(&key).copied() {
            None => {
                self.latches.insert(key, Latch::One(from));
                return self.end(with_args(args), origin);
            }
            Some(Latch::Made(latch)) => latch,
            Some(Latch::One(first)) => {
                let lost = |_| internal(origin, "the runtime IR lost a block");
                let params = self.body.param_types(key).map_err(lost)?;
                let (latch, values) = self.new_block(&params, origin)?;
                self.body.at(latch).map_err(lost)?;
                self.body
                    .end(self.leaves.builder().program(), with_args(values))
                    .map_err(|_| internal(origin, "the runtime IR refused the end of a block"))?;
                self.body.redirect(first, latch).map_err(lost)?;
                self.body.at(from).map_err(lost)?;
                self.latches.insert(key, Latch::Made(latch));
                latch
            }
        };
        self.end(End::Jump { to: latch, args }, origin)
    }

    /// Ends the open block by a tail call. One of the function to itself
    /// goes round as a loop does.
    fn tail_call(
        &mut self,
        func: FuncId,
        args: Vec<ValueId>,
        origin: Origin,
    ) -> Result<(), LowerError> {
        if self.func == Some(func) {
            return self.go_round(Round::Itself(func), args, origin);
        }
        self.end(End::TailCall { func, args }, origin)
    }

    fn self_call(&self, level: Lvl) -> Option<SelfCall> {
        self.selves
            .iter()
            .rev()
            .find(|(at, _)| *at == level)
            .map(|(_, call)| call.clone())
    }

    /// Writes the blocks into their function.
    fn finish(self, origin: Origin) -> Result<(), LowerError> {
        self.leaves
            .builder_mut()
            .define(self.body)
            .map_err(|_| internal(origin, "the runtime IR refused a function"))
    }
}

/// The walk of the whole program: the core, the instances, the externs, and
/// the scope of the term being lowered.
struct Lowering<'a, 'r> {
    cx: &'a mut Cx<'r>,
    levels: &'a mut LevelGraph,
    info: &'a CheckInfo,
    names: &'a dyn Fn(Name) -> String,
    global_name: &'a dyn Fn(GlobalId) -> String,
    instances: Instances<'r>,
    externs: Externs,
    scope: Scope<'r>,
    /// Where the variable at each level was bound, for the errors.
    origins: BTreeMap<u32, Origin>,
    /// The name of the variable at each level, for the errors.
    binder_names: BTreeMap<u32, Name>,
    /// The error of each instance, by its number, whose declaration failed.
    refused: BTreeMap<u32, LowerError>,
    /// The function of each instance, by its number.
    declared: BTreeMap<u32, Declared>,
    /// The function that takes the address of a function of a cycle.
    wrappers: BTreeMap<FuncId, FuncId>,
    /// The function C calls for an export of a function that takes or gives
    /// back a struct through a block.
    export_entries: BTreeMap<FuncId, FuncId>,
    /// Whether each cycle of forward declarations recurses.
    recursive: BTreeMap<u32, bool>,
    /// The function type of each local function, as a term.
    self_types: BTreeMap<FixId, TermId>,
    /// How many lambdas were built: the number in the next one's name.
    lambdas: u32,
    /// The function of each lambda built that is no local function.
    plain_lambdas: BTreeSet<FuncId>,
    /// The cells of static memory the program mentions, each made the first
    /// time it is met (`lang.md` 2.2).
    statics: BTreeMap<GlobalId, DataId>,
    /// The constants whose address the program takes, each put in
    /// read-only static data the first time, by the definition it is.
    constants: BTreeMap<GlobalId, DataId>,
    /// The values of keys and of local constants whose address the program
    /// takes, by what is put in static data: one value, one place.
    values: Vec<(Lay, Vec<Datum>, DataId)>,
    /// How many local functions got a cycle of their own.
    local_cycles: u32,
    /// The `self` of each local function whose body is being walked, by the
    /// level its name has: a lambda written inside reaches it too.
    local_selves: Vec<LocalSelf>,
    /// The global whose instance is being lowered.
    current: GlobalId,
    /// What that instance fixes for each binder of its signature.
    current_args: Vec<InstanceArg>,
    /// The levels whose closed value stands for them in runtime code: the
    /// keys of the instance, and the fields of a `match` on a key, which
    /// compiles to the branch taken (`lang.md` 2.15). The scope defines each
    /// as its value.
    consts: BTreeSet<u32>,
    /// Which globals may not end, for the strict evaluation of a `const`
    /// over a key (`lang.md` 2.15).
    ending: closed::Table,
    /// The functions of lambdas that stand under no variable, as in the
    /// value of a top-level definition: one function for each, whoever
    /// mentions it.
    closed_lambdas: BTreeMap<TermId, Closed>,
    /// The `dereferenceable` facts of every function, which wait for the
    /// target.
    sized: Vec<Sized>,
    /// What each parameter of the function of each instance is.
    roles: Roles,
    /// What the body of each function says of the addresses it takes
    /// (`lang.md` 5).
    alias: alias::Table,
    /// The machine the program is for: how many bytes a word and a value
    /// take there says which binders are given back through an address.
    target: Target,
    /// The slots of the held arrays of the binders of each recursion cycle,
    /// or `None` for a cycle with a function that has a `Type` binder or a
    /// key, whose instances are not known before they are met.
    cycle_slots: BTreeMap<u32, Option<Hidden>>,
    /// What a first walk found of the instances of each cycle with a `Type`
    /// binder or a key, or `None` on that first walk.
    kin: Option<Kin>,
    /// The calls in tail position between two instances of such a cycle.
    tail_calls: BTreeSet<(Instance, Instance)>,
    /// True when such a call found no slot for a held array of its callee:
    /// the first walk is then done again with what it found.
    short: bool,
    /// The cells each instance of a recursion cycle takes for the fields of
    /// its result that another instance it is joined to gives back in
    /// place and it does not, or `None` on the first walk (`lang.md` 5).
    cells: Option<Cells>,
    /// The calls in tail position between two instances of one cycle, each
    /// a jump: the two have one convention.
    joined: BTreeSet<(Instance, Instance)>,
    /// What each instance of a cycle gives back in place: the leaves of its
    /// whole result, and each field given back so.
    gives: BTreeMap<Instance, (Vec<Ty>, Vec<Given>)>,
    /// True while the value of a constant is lowered into static data: an
    /// array literal is its leaves then, however many, since data holds
    /// any number (`lang.md` 5).
    unbounded: bool,
}

impl<'a, 'r> Lowering<'a, 'r> {
    // ---- jobs ------------------------------------------------------------------

    /// The instance a root is lowered at: the one that fixes nothing. A
    /// root with a `Type` binder or a key has no such instance.
    fn root_instance(&mut self, root: GlobalId) -> Result<Instance, LowerError> {
        let origin = self.origin_of_global(root);
        let (pi, _) = self.global_pi(root, origin)?;
        let Some(pi) = pi else {
            return Ok(Instance {
                global: root,
                args: Vec::new(),
            });
        };
        let arity = self.cx.store().telescope_len(pi.telescope);
        let fresh: Vec<Value> = (0..arity).map(|place| Value::var(Lvl(place))).collect();
        let instance = self.instances.instance_of(
            self.cx,
            self.levels,
            &Scope::new(self.cx.region()),
            root,
            &fresh,
        )?;
        if instance.args.iter().any(|arg| *arg != InstanceArg::Plain) {
            return Err(internal(origin, "a root with a `Type` binder or a key"));
        }
        Ok(instance)
    }

    /// A `pub` definition of the root module as a C symbol, or `None` when
    /// it is none (`lang.md` 5): what does not run, what is no function,
    /// what has a `Type` binder or a key and so no one C type, what has no
    /// C prototype, `main`, which is the C `main` already, and a re-export of
    /// a declared symbol, whose C name is the symbol. A definition whose
    /// value is another global is the function of that global, so the two
    /// names are one symbol and the second an alias.
    ///
    /// The function C reaches is the one a code address names: it has the
    /// plain convention, which the entry calls it with.
    fn export(
        &mut self,
        leaves: &mut Leaves<'r>,
        main: Option<GlobalId>,
        export: &Exported<'_>,
    ) -> Result<Option<Export>, LowerError> {
        let global = alias_target(self.cx, export.global);
        let origin = self.origin_of_global(global);
        let Some(decl) = self.cx.signature().global(global).copied() else {
            return Err(internal(origin, "a global the signature does not hold"));
        };
        let lambda = decl
            .body()
            .and_then(|body| self.cx.store().term(body))
            .is_some_and(|body| matches!(body, Term::Lam(..)));
        if Some(global) == main
            || decl.kind != GlobalKind::Def
            || !lambda
            || !self.runs(global, origin)?
        {
            return Ok(None);
        }
        let (Some(pi), ty) = self.global_pi(global, origin)? else {
            return Ok(None);
        };
        if matches!(ty, Value::Pi(_, PiClass::Tracked)) {
            return Ok(None);
        }
        if !self.instances.has_one_instance(self.cx, global)? {
            return Ok(None);
        }
        let arity = self.cx.store().telescope_len(pi.telescope);
        let fresh: Vec<Value> = (0..arity).map(|place| Value::var(Lvl(place))).collect();
        let instance = self.instances.instance_of(
            self.cx,
            self.levels,
            &Scope::new(self.cx.region()),
            global,
            &fresh,
        )?;
        let (scope, result) =
            Scope::of_instance(self.cx, self.levels, self.instances.keys(), &instance)?;
        let presences = scope.binder_presences();
        let mut args = Vec::with_capacity(presences.len());
        for (place, presence) in presences.iter().enumerate() {
            let ty = scope
                .locals()
                .ty(Lvl(count(place).saturating_add(1)))
                .cloned()
                .ok_or_else(|| internal(origin, "a binder past its scope"))?;
            args.push(ExternArg {
                presence: *presence,
                ty,
                value: None,
            });
        }
        let (binders, _, _) = self.signature_places(global);
        let names = by_level(&binders, scope.depth());
        let call = ExternCall {
            extern_id: global,
            origin,
            depth: scope.depth(),
            scope: &names,
            args: &args,
            result: &result,
        };
        // A type with no layout has no C type either. A call of the
        // definition is where that is an error.
        let prototype = match Externs::prototype(self.cx, self.levels, self.names, leaves, &call) {
            Ok(Some(found)) => found,
            Ok(None) | Err(LowerError::NoLayout { .. }) => return Ok(None),
            Err(error) => return Err(error),
        };
        if !crate::rir::build::is_name(export.name) {
            return Err(internal(origin, "an export has a name that is no C symbol"));
        }
        let number = self.instances.enter(instance.clone(), origin)?;
        let declared = self.declare(leaves, number, &instance)?;
        let func = self.address_of(leaves, &declared, origin)?;
        let func = match self.export_entries.get(&func) {
            Some(entry) => *entry,
            None => {
                let (entry, roles) = Externs::export_entry(leaves, origin, func, &prototype)?;
                if entry != func {
                    self.roles.insert(entry, roles);
                    self.export_entries.insert(func, entry);
                }
                entry
            }
        };
        Ok(Some(Export {
            global: export.global,
            export: prototype.export(export.name.to_string(), func),
        }))
    }

    /// Lowers one instance of a definition into its function.
    fn instance_job(
        &mut self,
        leaves: &mut Leaves<'r>,
        number: u32,
        instance: &Instance,
    ) -> Result<(), LowerError> {
        let saved = self.cx.save_defs();
        self.cx.truncate_defs(0);
        let done = self.instance_body(leaves, number, instance);
        self.cx.swap_defs(saved);
        self.scope = Scope::new(self.cx.region());
        self.consts.clear();
        done
    }

    fn instance_body(
        &mut self,
        leaves: &mut Leaves<'r>,
        number: u32,
        instance: &Instance,
    ) -> Result<(), LowerError> {
        let declared = self.declare(leaves, number, instance)?;
        self.current = instance.global;
        self.current_args = instance.args.clone();
        let origin = self.origin_of_global(instance.global);
        let decl = *self
            .cx
            .signature()
            .global(instance.global)
            .ok_or_else(|| internal(origin, "a global the signature does not hold"))?;
        let whole = decl
            .body()
            .ok_or_else(|| internal(origin, "a definition with no body"))?;
        let (body_term, names) = match self.cx.store().term(whole) {
            Some(Term::Lam(telescope, body)) => {
                if self.cx.store().telescope_len(telescope) as usize != instance.args.len() {
                    return Err(internal(origin, "a body whose binders are not its type's"));
                }
                (body, self.telescope_names(telescope, origin)?)
            }
            Some(_) if instance.args.is_empty() => (whole, Vec::new()),
            _ => return Err(internal(origin, "a function whose body is no function")),
        };
        let (scope, _) = Scope::of_instance(self.cx, self.levels, self.instances.keys(), instance)?;

        let len = scope.len();
        self.scope = scope;
        self.bound_at(Lvl(0), len, origin);
        // A key is nothing at the call and its value at each mention; the
        // scope defines it as that value (`lang.md` 2.15). The placeholder
        // is at level 0, and the binders follow it.
        self.consts = instance
            .args
            .iter()
            .enumerate()
            .filter(|(_, arg)| matches!(arg, InstanceArg::Key(_)))
            .map(|(place, _)| count(place).saturating_add(1))
            .collect();
        // The placeholder is at level 0, and the binders follow it. No name
        // of the instance walked before stays.
        self.binder_names.clear();
        for (place, name) in names.iter().enumerate() {
            self.binder_names
                .insert(count(place).saturating_add(1), *name);
        }
        let (facts, sized) = facts_of(&FactsOf {
            info: self.info,
            global: instance.global,
            params: &declared.params,
            kinds: &declared.kinds,
            results: &declared.results,
            result_kinds: &declared.result_kinds,
            compile: self.cx.signature().compile(instance.global),
        });
        self.sized
            .extend(sized.into_iter().map(|(param, lay)| Sized {
                func: declared.func,
                param,
                lay,
            }));
        let body = leaves
            .builder()
            .open(declared.func)
            .map_err(|_| internal(origin, "the runtime IR refused to open a function"))?;
        let flat: Vec<Ty> = declared.params.iter().flatten().copied().collect();
        let (mut w, values) = Walk::new(
            leaves,
            body,
            &flat,
            Lvl(0),
            declared.results.clone(),
            declared.cycle,
            origin,
        )?;
        w.body
            .set_facts(facts)
            .map_err(|_| internal(origin, "the runtime IR refused the facts of a function"))?;
        w.whole = declared.whole.clone();
        let mut rest = values.as_slice();
        let mut bound = Vec::with_capacity(declared.params.len());
        for (place, (tys, presence)) in declared
            .params
            .iter()
            .zip(declared.presences.iter())
            .enumerate()
        {
            let level = Lvl(count(place).saturating_add(1));
            let leaves = split(&mut rest, tys.len(), *presence, origin)?;
            w.bind(level, leaves.clone());
            bound.push(leaves);
        }
        let (rest, slots) = rest
            .split_at_checked(rest.len().saturating_sub(declared.hidden.len()))
            .ok_or_else(|| internal(origin, "a function given fewer slots than its cycle has"))?;
        let (cells, rest) = rest
            .split_at_checked(declared.cells.len())
            .ok_or_else(|| internal(origin, "a function given fewer cells than its cycle has"))?;
        self.take_outs(&mut w, &declared.outs, rest, origin)?;
        w.func = Some(declared.func);
        take_owned(&mut w, &declared.owned, &bound, origin)?;
        w.hidden = declared
            .hidden
            .iter()
            .map(|(key, _)| key.clone())
            .zip(slots.iter().copied())
            .collect();
        // Each binder given back in place lives in its cell, at the address
        // the function was handed (`lang.md` 5). A cell of the cycle's
        // convention holds nothing until the function returns.
        w.backs = backs_of(&declared, &bound, cells, origin)?;
        for back in w.backs.clone() {
            self.ready_copy(&mut w, &back.given.slot.paths, origin)?;
            let Some(level) = back.level else {
                continue;
            };
            w.bind(level, None);
            w.slots
                .insert(level.0, (back.address, back.given.slot.paths));
        }
        self.lower(&mut w, body_term, Tail::To(0), 0)?;
        w.finish(origin)
    }

    /// Builds a lambda, or a local function, as a function of its own, with
    /// its own parameters and nothing else (`lang.md` 5). It is built while
    /// the function around it is being walked, in the scope where it is
    /// written, since its types may name the erased variables of that
    /// scope.
    ///
    /// A local function calls itself, so it is a recursion cycle of its own
    /// and a call of its name in tail position is a jump (`lang.md` 5),
    /// whether the body around it calls it or passes it on as a value. Its
    /// address is then a function without a cycle that calls it, as for a
    /// global of a cycle.
    fn closed_job(
        &mut self,
        leaves: &mut Leaves<'r>,
        term: TermId,
        rec: u32,
    ) -> Result<Closed, LowerError> {
        let origin = self.origin(term);
        let len = self.scope.len();
        let defs = self.cx.def_count();
        let depth = self.scope.depth();
        let (telescope, body_term, fix, pi) = match self.cx.store().term(term) {
            Some(Term::Lam(telescope, body)) => {
                let ty = self.type_here(term, origin)?;
                let Value::Pi(pi, _) = ty else {
                    return Err(internal(origin, "a lambda whose type is no function type"));
                };
                (telescope, body, None, pi)
            }
            Some(Term::Fix(id)) => {
                let data =
                    self.cx.store().fix_data(id).ok_or_else(|| {
                        internal(origin, "a local function the store does not hold")
                    })?;
                let ty = self.fix_type(id, origin)?;
                let Value::Pi(pi, _) = ty else {
                    return Err(internal(origin, "a local function of no binder"));
                };
                (data.telescope, data.body, Some((ty, data.name)), pi)
            }
            _ => return Err(internal(origin, "a closure that is no function")),
        };
        let names = self.telescope_names(telescope, origin)?;
        let binders = self.open_binders(telescope, &pi.env, origin)?;
        let arity = count(binders.len());
        let fresh: Vec<Value> = (0..arity)
            .map(|place| Value::var(Lvl(depth.0.saturating_add(place))))
            .collect();
        let result =
            close_body(self.cx, &pi, &fresh, 0).map_err(|error| core_error(origin, error))?;
        let under = Lvl(depth.0.saturating_add(arity));
        let whole = self.leaves_of(leaves, under, &result, origin)?;
        let outs = self.outs_of(leaves, under, &result, origin)?;
        let results = without(&whole, &outs);
        let cycle = match fix {
            Some(_) => {
                let number = self
                    .cx
                    .signature()
                    .global_count()
                    .saturating_add(self.local_cycles);
                self.local_cycles = self.local_cycles.saturating_add(1);
                Some(number)
            }
            None => None,
        };
        let presences: Vec<Presence> = binders.iter().map(|(_, _, presence)| *presence).collect();

        // The function is declared, and its address made, before its body is
        // walked: a `self` in the body, or in a lambda written there, reads
        // them.
        let mut own: Vec<Vec<Ty>> = Vec::with_capacity(binders.len());
        let mut owned: Vec<Outs> = Vec::with_capacity(binders.len());
        for (ty, _, presence) in &binders {
            let runs = *presence == Presence::Leaves;
            own.push(if runs {
                self.leaves_of(leaves, under, ty, origin)?
            } else {
                Vec::new()
            });
            // A local function is a cycle of its own (`lang.md` 5).
            owned.push(if runs && cycle.is_some() {
                self.outs_of(leaves, under, ty, origin)?
            } else {
                Vec::new()
            });
        }
        let mut params: Vec<Ty> = own.iter().flatten().copied().collect();
        params.extend(outs.iter().map(|_| Ty::Ptr));
        let enclosing = (self.global_name)(self.current);
        let name = rewrite(&format!("{enclosing}.lambda.{}", self.lambdas));
        self.lambdas = self.lambdas.saturating_add(1);
        let func = leaves
            .builder_mut()
            .declare_function(&name, results.clone())
            .map_err(|_| internal(origin, "the runtime IR refused a lambda's function"))?;
        if fix.is_none() {
            self.plain_lambdas.insert(func);
        }
        let address = match cycle {
            Some(_) => {
                let convention = Plain {
                    binders: &own,
                    given: &[],
                    cells: &[],
                    whole: &whole,
                    outs: &outs,
                    owned: &owned,
                    hidden: &Vec::new(),
                };
                self.wrapper(leaves, func, &convention, origin)?
            }
            None => func,
        };
        let own_self = fix.as_ref().map(|(ty, name)| {
            (
                *ty,
                *name,
                SelfCall::Function {
                    func,
                    presences: presences.clone(),
                    cycle,
                    results: results.clone(),
                    owned: owned.clone(),
                    outs: outs.clone(),
                },
            )
        });
        let selves = self.local_selves.len();

        let body = leaves
            .builder()
            .open(func)
            .map_err(|_| internal(origin, "the runtime IR refused to open a function"))?;
        let (mut w, values) =
            Walk::new(leaves, body, &params, depth, results.clone(), cycle, origin)?;
        // A lambda or a local function is part of the definition it is
        // written in, and returns when that definition does (`lang.md` 2.8).
        let facts = FunctionFacts {
            total: total(self.info, self.current),
            ..FunctionFacts::default()
        };
        w.body
            .set_facts(facts)
            .map_err(|_| internal(origin, "the runtime IR refused the facts of a function"))?;
        let mut rest = values.as_slice();
        self.bind_binders(&binders, &names, origin);
        let mut bound = Vec::with_capacity(binders.len());
        for (place, (_, _, presence)) in binders.iter().enumerate() {
            let level = Lvl(depth.0.saturating_add(count(place)));
            let size = own.get(place).map_or(0, Vec::len);
            let leaves = split(&mut rest, size, *presence, origin)?;
            w.bind(level, leaves.clone());
            bound.push(leaves);
        }
        self.take_outs(&mut w, &outs, rest, origin)?;
        w.func = Some(func);
        take_owned(&mut w, &owned, &bound, origin)?;
        if let Some((ty, name, call)) = &own_self {
            let level = self.bind_self(ty, origin);
            self.binder_names.insert(level.0, *name);
            self.local_selves.push(LocalSelf {
                level,
                call: call.clone(),
                address,
            });
        }
        let lowered = self.lower(&mut w, body_term, Tail::To(0), rec);
        self.local_selves.truncate(selves);
        self.scope.truncate(len);
        self.cx.truncate_defs(defs);
        lowered?;
        w.finish(origin)?;
        Ok(Closed {
            func,
            address,
            owned,
            outs,
        })
    }

    /// Brings the name of a local function into scope inside its body. Its
    /// value is its address, one code leaf.
    fn bind_self(&mut self, ty: &Value<'r>, origin: Origin) -> Lvl {
        let level = self.scope.bind(*ty, Mark::Many, Presence::Leaves);
        self.origins.insert(level.0, origin);
        level
    }

    /// Brings the binders of a lambda or a local function into scope, with
    /// no leaves bound yet.
    fn bind_binders(
        &mut self,
        binders: &[(Value<'r>, Mark, Presence)],
        names: &[Name],
        origin: Origin,
    ) {
        for (place, (ty, mark, presence)) in binders.iter().enumerate() {
            let level = self.scope.bind(*ty, *mark, *presence);
            self.origins.insert(level.0, origin);
            if let Some(name) = names.get(place) {
                self.binder_names.insert(level.0, *name);
            }
        }
    }

    /// The name of each binder of a telescope, in order.
    fn telescope_names(
        &self,
        telescope: lus_term::ids::TelescopeId,
        origin: Origin,
    ) -> Result<Vec<Name>, LowerError> {
        self.cx
            .store()
            .telescope(telescope)
            .map(|binders| binders.iter().map(|binder| binder.name).collect())
            .ok_or_else(|| internal(origin, "a telescope the store does not hold"))
    }

    /// The local function whose `self` is at this level, when its body is
    /// being walked.
    fn local_self(&self, level: Lvl) -> Option<LocalSelf> {
        self.local_selves
            .iter()
            .rev()
            .find(|found| found.level == level)
            .cloned()
    }

    // ---- declarations ------------------------------------------------------------

    /// The function of an instance: declared the first time, with the leaves
    /// of its binders and of its result read under the instance.
    fn declare(
        &mut self,
        leaves: &mut Leaves<'r>,
        number: u32,
        instance: &Instance,
    ) -> Result<Declared, LowerError> {
        if let Some(found) = self.declared.get(&number) {
            return Ok(found.clone());
        }
        // A declaration that failed fails again the same way, and its error
        // is reported once, however many callers ask for it.
        if let Some(error) = self.refused.get(&number) {
            return Err(error.clone());
        }
        // The instance's scope has levels of its own; what a branch of the
        // caller taught about its levels is not in force there.
        let saved = self.cx.save_defs();
        self.cx.truncate_defs(0);
        // A type of the instance's scope is written with the names of the
        // binders of its signature, not those of the caller being walked.
        let (names, _, _) = self.signature_places(instance.global);
        let outer = std::mem::replace(&mut self.binder_names, names);
        let made = self.declare_new(leaves, instance);
        self.binder_names = outer;
        self.cx.swap_defs(saved);
        let made = made.inspect_err(|error| {
            self.refused.insert(number, error.clone());
        })?;
        self.declared.insert(number, made.clone());
        Ok(made)
    }

    /// What LUS6002 needs of the signature of a global: the names of its
    /// binders by their level in the scope of an instance, the placeholder
    /// of the keys being level 0; where each binder writes its type; and
    /// where its result does. A part with no place of its own stands at the
    /// definition.
    fn signature_places(&self, global: GlobalId) -> (BTreeMap<u32, Name>, Vec<Origin>, Origin) {
        let whole = self.origin_of_global(global);
        let placed = |term: TermId| match self.origin(term) {
            origin if origin.is_checker() => whole,
            origin => origin,
        };
        let store = self.cx.store();
        let pi = self
            .cx
            .signature()
            .global(global)
            .and_then(|decl| match store.term(decl.ty) {
                Some(Term::Pi(telescope, result, _)) => Some((telescope, result)),
                _ => None,
            });
        let Some((telescope, result)) = pi else {
            return (BTreeMap::new(), Vec::new(), whole);
        };
        let binders = store.telescope(telescope).unwrap_or_default();
        let names = binders
            .iter()
            .enumerate()
            .map(|(place, binder)| (count(place).saturating_add(1), binder.name))
            .collect();
        let origins = binders.iter().map(|binder| placed(binder.ty)).collect();
        (names, origins, placed(result))
    }

    fn declare_new(
        &mut self,
        leaves: &mut Leaves<'r>,
        instance: &Instance,
    ) -> Result<Declared, LowerError> {
        let origin = self.origin_of_global(instance.global);
        let (_, binder_origins, result_origin) = self.signature_places(instance.global);
        let (scope, result) =
            Scope::of_instance(self.cx, self.levels, self.instances.keys(), instance)?;
        let presences = scope.binder_presences();
        let depth = scope.depth();
        let mut params = Vec::with_capacity(presences.len());
        let mut kinds = Vec::with_capacity(presences.len());
        let mut owned = Vec::with_capacity(presences.len());
        for (place, presence) in presences.iter().enumerate() {
            let level = Lvl(count(place).saturating_add(1));
            if *presence != Presence::Leaves {
                params.push(Vec::new());
                kinds.push(Vec::new());
                owned.push(Vec::new());
                continue;
            }
            let ty = scope
                .locals()
                .ty(level)
                .cloned()
                .ok_or_else(|| internal(origin, "a binder past its scope"))?;
            // A binder whose type has no layout is refused where it is
            // written (`lang.md` section 8, LUS6002).
            let at = binder_origins.get(place).copied().unwrap_or(origin);
            params.push(self.leaves_raw(leaves, depth, &ty, at)?);
            owned.push(self.outs_raw(leaves, depth, &ty, at)?);
            kinds.push(
                leaves
                    .leaf_facts(self.cx, self.levels, self.names, depth, &ty)
                    .map_err(|error| self.leaf_error(error, at, depth, &ty))?,
            );
        }
        // A binder that is one word, which another binder says is a power
        // of two.
        for place in 0..presences.len() {
            let level = Lvl(count(place).saturating_add(1));
            let Some(ty) = scope.locals().ty(level) else {
                continue;
            };
            let forced = force(self.cx, *ty)
                .map_err(|_| internal(origin, "a binder whose type does not evaluate"))?;
            let Some(word) = power_of_two(self.cx, &forced) else {
                continue;
            };
            let Some(slot) = (word.0 as usize)
                .checked_sub(1)
                .and_then(|place| kinds.get_mut(place))
            else {
                continue;
            };
            if *slot == [LeafFact::None] {
                *slot = vec![LeafFact::PowerOfTwo];
            }
        }
        // What the body says of each binder that is one address
        // (`lang.md` 5). Nothing is said where the walk has no answer for
        // every binder of the instance.
        let told = self
            .alias
            .told(self.cx.store(), self.cx.signature(), instance.global);
        if told.len() == kinds.len() {
            for (place, told) in told.iter().enumerate() {
                if !told.noalias || kinds.get(place) != Some(&vec![LeafFact::Address]) {
                    continue;
                }
                let cell = if told.held {
                    scope
                        .locals()
                        .ty(Lvl(count(place).saturating_add(1)))
                        .cloned()
                        .and_then(|ty| {
                            leaves.cell_lay(self.cx, self.levels, self.names, depth, &ty)
                        })
                } else {
                    None
                };
                if let Some(slot) = kinds.get_mut(place) {
                    *slot = vec![LeafFact::Alone {
                        readonly: told.readonly,
                        cell,
                    }];
                }
            }
        }
        let whole = self.leaves_raw(leaves, depth, &result, result_origin)?;
        // A result whose kinds do not match its leaves gets no fact, which
        // is always sound.
        let mut result_kinds = leaves
            .leaf_facts(self.cx, self.levels, self.names, depth, &result)
            .ok()
            .filter(|kinds| kinds.len() == whole.len())
            .unwrap_or_default();
        let plain = params.clone();
        let given = self.given_back(leaves, instance.global, &scope, &result, &plain, &whole)?;
        let cycle = if self.recursive(instance.global, origin)? {
            self.instances.group_of(instance.global)
        } else {
            None
        };
        // A function of a cycle takes a cell for each field its convention
        // gives back in place and no binder of its own does, so that every
        // call in tail position between two functions of one convention is
        // a jump (`lang.md` 5).
        let cells: Vec<Given> = match (cycle, &self.cells) {
            (Some(_), Some(all)) => all.get(instance).cloned().unwrap_or_default(),
            _ => Vec::new(),
        };
        if cycle.is_some() {
            let own = given.iter().flatten().cloned().collect();
            self.gives.insert(instance.clone(), (whole.clone(), own));
        }
        // A binder given back in place is the address of its cell, which is
        // there for the whole call, and its leaves are not returned; nor are
        // those of a field given back in a cell.
        let mut results = whole.clone();
        let mut backs: Vec<&Given> = given.iter().flatten().chain(&cells).collect();
        backs.sort_by_key(|back| std::cmp::Reverse(back.start));
        for back in backs {
            let range = back.start..back.start.saturating_add(back.len());
            results.drain(range.clone());
            if !result_kinds.is_empty() {
                result_kinds.drain(range);
            }
        }
        // An array held in memory is in a slot of the frame, which the
        // return ends: it goes back in a slot of the caller, and one in the
        // cell of a binder given back in place is there already
        // (`lang.md` 5).
        let plain_outs = self.outs_raw(leaves, depth, &result, result_origin)?;
        let outs = outs_after_backs(&plain_outs, given.iter().flatten().chain(&cells));
        let results = without(&results, &outs);
        if !result_kinds.is_empty() {
            result_kinds = without(&result_kinds, &outs);
        }
        for (place, back) in given.iter().enumerate() {
            let Some(back) = back else {
                continue;
            };
            if let Some(slot) = params.get_mut(place) {
                *slot = vec![Ty::Ptr];
            }
            if let Some(slot) = kinds.get_mut(place) {
                *slot = vec![LeafFact::Cell(back.slot.lay.clone())];
            }
        }
        // The cells of the convention come after the binders, then the
        // slots of the held arrays of the result, each the address of a
        // cell of its layout for the call.
        if !cells.is_empty() {
            params.push(vec![Ty::Ptr; cells.len()]);
            kinds.push(
                cells
                    .iter()
                    .map(|cell| LeafFact::Cell(cell.slot.lay.clone()))
                    .collect(),
            );
        }
        if !outs.is_empty() {
            params.push(vec![Ty::Ptr; outs.len()]);
            kinds.push(
                outs.iter()
                    .map(|(_, lay)| LeafFact::Cell(lay.clone()))
                    .collect(),
            );
        }
        let name = self.instances.name(self.global_name, instance);
        // A held binder of a function of no cycle is a block nothing writes
        // while the call runs; one of a cycle is in a slot the function
        // writes the next value into.
        let mut roles = Vec::new();
        for (place, slots) in owned.iter().enumerate() {
            let width = params.get(place).map_or(0, Vec::len);
            if given.get(place).is_some_and(Option::is_some) {
                roles.extend(std::iter::repeat_n(Role::InPlace, width));
                continue;
            }
            for leaf in 0..width {
                let held = slots.iter().any(|(at, _)| *at == leaf);
                roles.push(match held && cycle.is_none() {
                    true => Role::Held,
                    false => Role::Other,
                });
            }
        }
        roles.extend(std::iter::repeat_n(Role::Other, cells.len()));
        roles.extend(std::iter::repeat_n(Role::Out, outs.len()));
        for (place, slots) in owned.iter_mut().enumerate() {
            if cycle.is_none() || given.get(place).is_some_and(Option::is_some) {
                slots.clear();
            }
        }
        // The slots of the other functions of the cycle come last.
        let hidden: Hidden = match cycle {
            Some(group) => self.hidden_of(leaves, group, instance, origin)?,
            None => Vec::new(),
        };
        roles.extend(std::iter::repeat_n(Role::Other, hidden.len()));
        if !hidden.is_empty() {
            params.push(vec![Ty::Ptr; hidden.len()]);
            kinds.push(
                hidden
                    .iter()
                    .map(|(_, lay)| LeafFact::Cell(lay.clone()))
                    .collect(),
            );
        }
        let func = leaves
            .builder_mut()
            .declare_function(&name, results.clone())
            .map_err(|_| internal(origin, "the runtime IR refused the function of an instance"))?;
        self.roles.insert(func, roles);
        Ok(Declared {
            func,
            params,
            plain,
            given,
            cells,
            presences,
            kinds,
            results,
            result_kinds,
            whole,
            cycle,
            owned,
            hidden,
            outs,
            plain_outs,
        })
    }

    /// The slots of the held arrays of the binders of every function of a
    /// recursion cycle, each by its function, its binder and its place among
    /// the binder's leaves (`lang.md` 5). `None` when a function of the cycle
    /// has a `Type` binder or a key.
    fn cycle_slots(
        &mut self,
        leaves: &mut Leaves<'r>,
        group: u32,
    ) -> Result<Option<Hidden>, LowerError> {
        if let Some(found) = self.cycle_slots.get(&group) {
            return Ok(found.clone());
        }
        let members: Vec<GlobalId> = (0..self.cx.signature().global_count())
            .map(GlobalId::new)
            .filter(|global| self.instances.group_of(*global) == Some(group))
            .collect();
        let mut found = Some(Vec::new());
        for member in members {
            let origin = self.origin_of_global(member);
            let instance = match self.root_instance(member) {
                Ok(instance) => instance,
                Err(_) => {
                    found = None;
                    break;
                }
            };
            for (place, slots) in self
                .held_binders(leaves, &instance, origin)?
                .into_iter()
                .enumerate()
            {
                for (leaf, lay) in slots {
                    if let Some(all) = found.as_mut() {
                        all.push(((instance.clone(), place, leaf), lay));
                    }
                }
            }
        }
        self.cycle_slots.insert(group, found.clone());
        Ok(found)
    }

    /// The slots an instance of a recursion cycle takes after its binders:
    /// those of the held arrays of the binders of the other functions of
    /// the cycle (`lang.md` 5). Where a function of the cycle has a `Type`
    /// binder or a key, the other functions are the instances it reaches by
    /// calls in tail position, which the first walk finds; on that walk it
    /// takes none.
    fn hidden_of(
        &mut self,
        leaves: &mut Leaves<'r>,
        group: u32,
        instance: &Instance,
        origin: Origin,
    ) -> Result<Hidden, LowerError> {
        if let Some(all) = self.cycle_slots(leaves, group)? {
            return Ok(all
                .into_iter()
                .filter(|((owner, _, _), _)| owner != instance)
                .collect());
        }
        let reached = self
            .kin
            .as_ref()
            .and_then(|kin| kin.get(instance))
            .cloned()
            .unwrap_or_default();
        let mut hidden = Vec::new();
        for other in reached {
            for (place, slots) in self
                .held_binders(leaves, &other, origin)?
                .into_iter()
                .enumerate()
            {
                for (leaf, lay) in slots {
                    hidden.push(((other.clone(), place, leaf), lay));
                }
            }
        }
        Ok(hidden)
    }

    /// The instance being lowered.
    fn current_instance(&self) -> Instance {
        Instance {
            global: self.current,
            args: self.current_args.clone(),
        }
    }

    /// The slot of a held array of the callee of a call in tail position
    /// that the function was not given. The first walk has not met every
    /// instance of a cycle with a `Type` binder or a key yet: it goes on
    /// with a slot of its own frame, which nothing runs, and is done again.
    fn uncollected(
        &mut self,
        w: &mut Walk<'_, 'r>,
        lay: &Lay,
        origin: Origin,
    ) -> Result<ValueId, LowerError> {
        if self.kin.is_some() {
            return Err(internal(
                origin,
                "a call in tail position to an instance of a cycle that the first walk did not meet",
            ));
        }
        self.short = true;
        memory::one_of(w.one(Op::Slot(lay.clone()), origin)?, origin)
    }

    /// The held arrays of each binder of an instance that is not given back
    /// in place, by the place among the binder's leaves. A type is laid out
    /// only where one is held.
    fn held_binders(
        &mut self,
        leaves: &mut Leaves<'r>,
        instance: &Instance,
        origin: Origin,
    ) -> Result<Vec<Outs>, LowerError> {
        let (scope, result) =
            Scope::of_instance(self.cx, self.levels, self.instances.keys(), instance)?;
        let presences = scope.binder_presences();
        let depth = scope.depth();
        let mut types = Vec::with_capacity(presences.len());
        let mut any = false;
        for (place, presence) in presences.iter().enumerate() {
            let level = Lvl(count(place).saturating_add(1));
            let ty = match presence {
                Presence::Leaves => scope.locals().ty(level).cloned(),
                _ => None,
            };
            if let Some(ty) = &ty {
                any = any || self.held_raw(leaves, depth, ty, origin)?.contains(&true);
            }
            types.push(ty);
        }
        if !any {
            return Ok(vec![Vec::new(); presences.len()]);
        }
        let mut plain = Vec::with_capacity(types.len());
        let mut owned = Vec::with_capacity(types.len());
        for ty in &types {
            match ty {
                Some(ty) => {
                    plain.push(self.leaves_raw(leaves, depth, ty, origin)?);
                    owned.push(self.outs_raw(leaves, depth, ty, origin)?);
                }
                None => {
                    plain.push(Vec::new());
                    owned.push(Vec::new());
                }
            }
        }
        let whole = self.leaves_raw(leaves, depth, &result, origin)?;
        let given = self.given_back(leaves, instance.global, &scope, &result, &plain, &whole)?;
        for (place, slots) in owned.iter_mut().enumerate() {
            if given.get(place).is_some_and(Option::is_some) {
                slots.clear();
            }
        }
        Ok(owned)
    }

    /// Which binders of a definition are given back in place, and how
    /// (`lang.md` 5): a binder in the program that a field of the result
    /// names, of the layout of the binder, when a value of it takes more
    /// than two words. `scope` is the scope of the instance, `result` its
    /// result type there, `plain` the leaves of each binder and `whole`
    /// those of the result.
    ///
    /// The core keeps a bare name after `->` as a field of that name with
    /// the type of the parameter (`lang.md` 2.5), so the name and the
    /// layout are what tell it. The last binder of a name is the one the
    /// name stands for, and a field names one binder at most.
    fn given_back(
        &mut self,
        leaves: &mut Leaves<'r>,
        global: GlobalId,
        scope: &Scope<'r>,
        result: &Value<'r>,
        plain: &[Vec<Ty>],
        whole: &[Ty],
    ) -> Result<Vec<Option<Given>>, LowerError> {
        let origin = self.origin_of_global(global);
        let mut given = vec![None; plain.len()];
        let fail = |error| core_error(origin, error);
        let forced = force(self.cx, *result).map_err(fail)?;
        let Value::TupleTy(closure, _) = forced else {
            return Ok(given);
        };
        let (Some(pi), _) = self.global_pi(global, origin)? else {
            return Ok(given);
        };
        let binders = self.telescope_names(pi.telescope, origin)?;
        let names = self.telescope_names(closure.telescope, origin)?;
        let fields = open_fields_in(
            self.cx,
            self.levels,
            scope.locals(),
            closure.telescope,
            closure.env,
        )
        .map_err(fail)?;
        let depth = scope.depth();
        let above = fields
            .last()
            .map_or(depth, |last| Lvl(last.level.0.saturating_add(1)));
        // Where the leaves of each field start. The leaves of a tuple are
        // those of its fields in order; a result that is not laid out so
        // gives nothing back in place.
        let mut starts = Vec::with_capacity(fields.len());
        let mut at = 0usize;
        for field in &fields {
            starts.push(at);
            if field.presence == Presence::Leaves {
                let own = self.leaves_of(leaves, above, &field.ty, origin)?;
                if whole.get(at..at.saturating_add(own.len())) != Some(own.as_slice()) {
                    return Ok(given);
                }
                at = at.saturating_add(own.len());
            }
        }
        if at != whole.len() {
            return Ok(given);
        }
        for (index, field) in fields.iter().enumerate() {
            if field.presence != Presence::Leaves {
                continue;
            }
            let Some(name) = names.get(index) else {
                continue;
            };
            let Some(place) = binders.iter().rposition(|binder| binder == name) else {
                continue;
            };
            let taken = given
                .get(place)
                .is_none_or(|found: &Option<Given>| found.is_some());
            if taken || scope.binder_presences().get(place) != Some(&Presence::Leaves) {
                continue;
            }
            let Some(ty) = scope
                .locals()
                .ty(Lvl(count(place).saturating_add(1)))
                .cloned()
            else {
                continue;
            };
            // A type with leaves and no closed layout is an error where a
            // value of it is made, and not here.
            let (Ok(of_binder), Ok(of_field)) = (
                leaves.lay_of(self.cx, self.levels, self.names, depth, &ty),
                leaves.lay_of(self.cx, self.levels, self.names, above, &field.ty),
            ) else {
                continue;
            };
            if of_binder != of_field || !self.over_two_words(leaves, &of_binder) {
                continue;
            }
            let paths = memory::leaf_paths(leaves, &of_binder, origin)?;
            let start = starts.get(index).copied().unwrap_or(0);
            let same = plain.get(place).is_some_and(|own| {
                own.len() == paths.len()
                    && whole.get(start..start.saturating_add(own.len())) == Some(own.as_slice())
            });
            if !same {
                continue;
            }
            if let Some(slot) = given.get_mut(place) {
                *slot = Some(Given {
                    slot: SlotPlan {
                        lay: of_binder,
                        paths,
                    },
                    field: index,
                    start,
                });
            }
        }
        Ok(given)
    }

    /// True when a value of this layout takes more than two words on the
    /// target: it is then given back through its address, and in registers
    /// otherwise (`lang.md` 5).
    fn over_two_words(&self, leaves: &Leaves<'r>, lay: &Lay) -> bool {
        let two = self.target.word().size.saturating_mul(2);
        Layouts::new(leaves.builder().program(), self.target)
            .ok()
            .and_then(|layouts| layouts.of_lay(lay))
            .is_some_and(|found| found.size > two)
    }

    /// Whether a global is in a cycle of forward declarations that recurses:
    /// two definitions or more, or one whose body names itself (`lang.md`
    /// 2.8). Its functions share the cycle's number and calling convention.
    fn recursive(&mut self, global: GlobalId, origin: Origin) -> Result<bool, LowerError> {
        let Some(group) = self.instances.group_of(global) else {
            return Ok(false);
        };
        if let Some(found) = self.recursive.get(&group) {
            return Ok(*found);
        }
        let signature = self.cx.signature();
        let members = (0..signature.global_count())
            .filter(|index| self.instances.group_of(GlobalId::new(*index)) == Some(group))
            .count();
        let found = members > 1 || self.names_itself(global, origin)?;
        self.recursive.insert(group, found);
        Ok(found)
    }

    /// Whether the body of a global names the global.
    fn names_itself(&self, global: GlobalId, origin: Origin) -> Result<bool, LowerError> {
        let store = self.cx.store();
        let Some(body) = self
            .cx
            .signature()
            .global(global)
            .and_then(|decl| decl.body())
        else {
            return Ok(false);
        };
        let mut seen = vec![false; store.term_count() as usize];
        let mut todo = vec![body];
        while let Some(id) = todo.pop() {
            let Some(slot) = seen.get_mut(id.index() as usize) else {
                return Err(internal(origin, "a term the store does not hold"));
            };
            if *slot {
                continue;
            }
            *slot = true;
            let term = store
                .term(id)
                .ok_or_else(|| internal(origin, "a term the store does not hold"))?;
            if matches!(term, Term::Global(id, _) if id == global) {
                return Ok(true);
            }
            children(store, &term, &mut todo).map_err(|error| core_error(origin, error))?;
        }
        Ok(false)
    }

    /// The function whose address a value of a named function is. A function
    /// of a cycle has the cycle's calling convention, which a call through an
    /// address does not use, so its address is that of a function that calls
    /// it.
    fn address_of(
        &mut self,
        leaves: &mut Leaves<'r>,
        declared: &Declared,
        origin: Origin,
    ) -> Result<FuncId, LowerError> {
        if declared.cycle.is_none() && declared.given.iter().all(Option::is_none) {
            return Ok(declared.func);
        }
        let convention = Plain {
            binders: &declared.plain,
            given: &declared.given,
            cells: &declared.cells,
            whole: &declared.whole,
            outs: &declared.plain_outs,
            owned: &declared.owned,
            hidden: &declared.hidden,
        };
        self.wrapper(leaves, declared.func, &convention, origin)
    }

    /// The function without a cycle that takes the leaves of each binder of
    /// `func`, calls it and returns the leaves of its result: the address
    /// of a function of a cycle, or of one that takes a binder it gives
    /// back in place, made once for each. Such a binder is put in a slot
    /// for the call and read back from it, which is what a caller of `func`
    /// does (`lang.md` 5).
    fn wrapper(
        &mut self,
        leaves: &mut Leaves<'r>,
        func: FuncId,
        convention: &Plain<'_>,
        origin: Origin,
    ) -> Result<FuncId, LowerError> {
        if let Some(found) = self.wrappers.get(&func) {
            return Ok(*found);
        }
        let Plain {
            binders: plain,
            given,
            cells: own_cells,
            whole,
            outs: plain_outs,
            owned,
            hidden,
        } = *convention;
        let name = leaves
            .builder()
            .program()
            .function(func)
            .map(|function| format!("{}_dcode", function.name))
            .ok_or_else(|| internal(origin, "a function the program does not hold"))?;
        let refused = |_| internal(origin, "the runtime IR refused the address of a function");
        let results = without(whole, plain_outs);
        let made = leaves
            .builder_mut()
            .declare_function(&name, results.clone())
            .map_err(refused)?;
        let mut body = leaves.builder().open(made).map_err(refused)?;
        // It does nothing but call `func`, so it returns when `func` does:
        // the facts of the whole program settle that.
        body.set_facts(FunctionFacts {
            total: true,
            ..FunctionFacts::default()
        })
        .map_err(refused)?;
        let mut params: Vec<Ty> = plain.iter().flatten().copied().collect();
        let mut roles = vec![Role::Other; params.len()];
        roles.extend(std::iter::repeat_n(Role::Out, plain_outs.len()));
        self.roles.insert(made, roles);
        params.extend(plain_outs.iter().map(|_| Ty::Ptr));
        let (mut w, values) = Walk::new(leaves, body, &params, Lvl(0), results, None, origin)?;
        let short = || internal(origin, "fewer leaves than the binders take");
        let (values, out_values) = values
            .split_at_checked(values.len().saturating_sub(plain_outs.len()))
            .ok_or_else(short)?;
        self.take_outs(&mut w, plain_outs, out_values, origin)?;
        let mut rest = values;
        let mut args = Vec::with_capacity(values.len());
        let mut cells: Vec<(usize, ValueId, &Given)> = Vec::new();
        for (place, tys) in plain.iter().enumerate() {
            let (own, others) = rest.split_at_checked(tys.len()).ok_or_else(short)?;
            rest = others;
            let Some(back) = given.get(place).and_then(Option::as_ref) else {
                let mine = owned.get(place).map_or(&[][..], Vec::as_slice);
                args.extend(self.owned_slots(&mut w, own, mine, origin)?);
                continue;
            };
            let slot = w.one(Op::Slot(back.slot.lay.clone()), origin)?;
            let [address] = slot.as_slice() else {
                return Err(internal(origin, "an address that is not one leaf"));
            };
            self.ready_copy(&mut w, &back.slot.paths, origin)?;
            memory::store_all(&mut w, *address, &back.slot.paths, own, origin)?;
            args.push(*address);
            cells.push((back.start, *address, back));
        }
        // A field of the result that the function gives back in a cell of
        // its cycle's convention comes back in a slot of this frame.
        for cell in own_cells {
            let slot = w.one(Op::Slot(cell.slot.lay.clone()), origin)?;
            let address = memory::one_of(slot, origin)?;
            self.ready_copy(&mut w, &cell.slot.paths, origin)?;
            args.push(address);
            cells.push((cell.start, address, cell));
        }
        // A held array of the result that is in no binder given back in
        // place goes straight into the slot the caller of this function
        // passed.
        let backs: Vec<&Given> = given.iter().flatten().chain(own_cells).collect();
        let outs = outs_after_backs(plain_outs, backs.iter().copied());
        let inside = |place: usize| {
            backs
                .iter()
                .any(|back| place >= back.start && place < back.start.saturating_add(back.len()))
        };
        let slots = w
            .outs
            .iter()
            .filter(|(place, _, _)| !inside(*place))
            .map(|(_, address, _)| *address);
        let passed: Vec<(usize, ValueId)> = outs
            .iter()
            .zip(slots)
            .map(|((place, _), address)| (*place, address))
            .collect();
        args.extend(passed.iter().map(|(_, address)| *address));
        // The call enters the cycle: this frame owns its slots.
        for (_, lay) in hidden {
            let slot = w.one(Op::Slot(lay.clone()), origin)?;
            args.push(memory::one_of(slot, origin)?);
        }
        let returned = w.op(Op::Call { func, args }, origin)?;
        let returned = with(&returned, &passed);
        cells.sort_by_key(|(start, _, _)| *start);
        let mut rest = returned.as_slice();
        let mut value = Vec::with_capacity(whole.len());
        let mut at = 0usize;
        for (start, address, back) in cells {
            let before = start.checked_sub(at).ok_or_else(short)?;
            let (taken, others) = rest.split_at_checked(before).ok_or_else(short)?;
            value.extend_from_slice(taken);
            rest = others;
            at = start.saturating_add(back.len());
            value.extend(memory::load_all(&mut w, address, &back.slot.paths, origin)?);
        }
        value.extend_from_slice(rest);
        w.send(0, value, origin)?;
        w.finish(origin)?;
        self.wrappers.insert(func, made);
        Ok(made)
    }

    // ---- the walk ------------------------------------------------------------------

    /// Lowers a term to its leaves, or sends them to the exit when it is in
    /// tail position.
    fn lower(
        &mut self,
        w: &mut Walk<'_, 'r>,
        term: TermId,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let origin = self.origin(term);
        if rec >= MAX_DEPTH {
            return Err(LowerError::TooDeep { origin });
        }
        if !w.live {
            return Ok(Vec::new());
        }
        let rec = rec.saturating_add(1);
        let node = self
            .cx
            .store()
            .term(term)
            .ok_or_else(|| internal(origin, "a term the store does not hold"))?;
        if !self.consts.is_empty()
            && matches!(node, Term::Var(_) | Term::Proj(..) | Term::App(..))
            && let Some(form) = self.closed_form(term, origin)?
        {
            return self.lower(w, form, tail, rec);
        }
        runtime_position_check(self.cx, &self.scope, term)
            .map_err(|error| self.erased_at_instance(error, origin))?;
        match node {
            Term::Var(ix) => {
                let leaves = self.var(w, ix, origin)?;
                self.finish_value(w, tail, leaves, origin)
            }
            // A literal of an integer type is the constant of its width
            // (`lang.md` 2.11): its bits, with zeros above the width.
            Term::Integer(ty, bits) => {
                let op = match ty.width {
                    Width::W8 => Op::Const { ty: Ty::I8, bits },
                    Width::W16 => Op::Const { ty: Ty::I16, bits },
                    Width::W32 => Op::Const { ty: Ty::I32, bits },
                    Width::W64 => Op::ConstI64(bits),
                };
                let leaves = w.one(op, origin)?;
                self.finish_value(w, tail, leaves, origin)
            }
            Term::Str(id) => {
                let bytes = self
                    .cx
                    .store()
                    .str_bytes(id)
                    .ok_or_else(|| internal(origin, "a string the store does not hold"))?
                    .to_vec();
                let string = w.leaves.builder_mut().string(&bytes);
                let leaves = w.one(Op::ConstString(string), origin)?;
                self.finish_value(w, tail, leaves, origin)
            }
            Term::Global(global, ..) => self.mention_global(w, term, global, tail, rec),
            Term::Ctor(ctor, ..) => self.ctor(w, term, ctor, Range::empty(), tail, rec),
            Term::App(head, args) => match self.vector_constant(w.leaves, term, origin)? {
                Some((ty, lanes)) => self.vector_value(w, ty, lanes, tail, origin),
                None => self.app(w, term, head, args, tail, rec),
            },
            Term::Lam(..) => {
                let leaves = self.closure_value(w, term, rec)?;
                self.finish_value(w, tail, leaves, origin)
            }
            Term::Let(id) => self.lower_let(w, id, origin, tail, rec),
            Term::Tuple(ty, fields) => self.tuple(w, ty, fields, origin, tail, rec),
            Term::Proj(base, field, _) => match self.vector_constant(w.leaves, term, origin)? {
                Some((ty, lanes)) => self.vector_value(w, ty, lanes, tail, origin),
                None => self.proj(w, base, field, origin, tail, rec),
            },
            Term::Match(id) => self.lower_match(w, id, origin, tail, rec),
            Term::Fix(id) => self.fix(w, term, id, None, tail, rec),
            // The checker computed the term: its value form is what runs
            // (`lang.md` 2.15).
            Term::Const(_, value) => self.lower(w, value, tail, rec),
            // A cast compiles to its value: nothing runs (`lang.md` 1.5).
            Term::Cast(parts) => {
                let value = *self
                    .cx
                    .store()
                    .terms(parts)
                    .get(3)
                    .ok_or_else(|| internal(origin, "a cast the store does not hold"))?;
                self.lower(w, value, tail, rec)
            }
            Term::List(..) | Term::Repeat(..) => self.array_value(w, term, origin, tail, rec),
            Term::Form(id) => self.form(w, id, origin, tail, rec),
            _ => Err(internal(
                origin,
                "a term with no runtime form in a runtime position",
            )),
        }
    }

    /// A vector constant, one constant and not the calls it is written
    /// with (`lang.md` 2.15).
    fn vector_value(
        &mut self,
        w: &mut Walk<'_, 'r>,
        ty: VectorTy,
        lanes: Vec<u64>,
        tail: Tail,
        origin: Origin,
    ) -> Result<Vec<ValueId>, LowerError> {
        let leaves = w.one(Op::ConstVector { ty, lanes }, origin)?;
        self.finish_value(w, tail, leaves, origin)
    }

    /// The value form a term closed over the keys of the instance is lowered
    /// as, or `None` for a term that is not one, or that runs as written.
    ///
    /// A key, and a field of a `match` on one, stands as its value at each
    /// mention, and so does a path on one. A call closed over the keys is a
    /// `const` the checker could not compute, since the keys had no value
    /// there: it is computed here, once the keys are known, by the strict
    /// evaluator (`lang.md` 2.15). One that stops at a head that nothing
    /// computes, an `extern` or a definition that may not end, runs as
    /// written. A term closed without a key is left as it stands: the
    /// checker computed every `const` of it already.
    fn closed_form(&mut self, term: TermId, origin: Origin) -> Result<Option<TermId>, LowerError> {
        if !self.closed_over_keys(term, origin)? {
            return Ok(None);
        }
        let fail = |error| core_error(origin, error);
        let depth = self.scope.depth();
        let call = matches!(self.cx.store().term(term), Some(Term::App(..)));
        // A call that is no term never reduces: it runs where it stands,
        // whatever it is closed over (rule 6 of `lang.md` 1.3).
        if call && binds_a_new_value(self.cx, self.scope.locals(), term, 0).map_err(fail)? {
            return Ok(None);
        }
        if !call {
            let value = self.value_here(term, origin)?;
            let value = force_at_with(self.cx, value, 0, Unfolding::No).map_err(fail)?;
            let form = quote(self.cx, depth, &value, QuoteMode::Folded).map_err(fail)?;
            return self.as_array_literal(term, form, origin).map(Some);
        }
        let types: Vec<Value> = (0..depth.0)
            .map(|level| {
                self.scope
                    .locals()
                    .ty(Lvl(level))
                    .cloned()
                    .unwrap_or(Value::integer(IntegerType::U64, 0))
            })
            .collect();
        let env = *self.scope.env();
        let table = RefCell::new(std::mem::take(&mut self.ending));
        let outcome = {
            let cx: &Cx = self.cx;
            let may_not_end = |id| table.borrow_mut().may_not_end(cx, id).unwrap_or(true);
            let scope = strict::Scope {
                env: &env,
                types: &types,
                may_not_end: &may_not_end,
                limit: strict::STEP_LIMIT,
            };
            strict::evaluate(cx, &scope, term)
        };
        self.ending = table.into_inner();
        match outcome {
            Ok((value, _)) => match strict::write_back(self.cx, depth, &value) {
                Ok(form) => self.as_array_literal(term, form, origin).map(Some),
                Err(Stop::Core(error)) => Err(fail(error)),
                Err(_) => Err(LowerError::TooDeep { origin }),
            },
            // Nothing could compute it, so it runs as written (`lang.md`
            // 2.15); and what runs computes the same value.
            Err(Stop::Stuck(_) | Stop::CutShort(_)) => Ok(None),
            Err(Stop::Core(error)) => Err(fail(error)),
        }
    }

    /// The value form of a closed term, as the lowering takes it: every
    /// array in it a literal, `[a, b]` or `[e; n]`, at any depth of a record,
    /// a tuple or another array. The value of an array is the list of its
    /// elements, and a constant unfolds to the list of its full cells, each
    /// `.Initialized` of its element (`lang.md` 2.10): either reads back as a
    /// `Prepend` for each element and `Nil`, which is written as the literal it
    /// is. A list is a type of class `ghost`, so in a value that runs a list is
    /// an array. Anything else is written back as it stands.
    fn as_array_literal(
        &mut self,
        term: TermId,
        form: TermId,
        origin: Origin,
    ) -> Result<TermId, LowerError> {
        let ty = self.type_here(term, origin)?;
        let value = self.value_here(form, origin)?;
        Ok(self.literal(&ty, &value, origin, 0)?.unwrap_or(form))
    }

    /// The value form of the closed value `value` of the type `ty`, or
    /// `None` where it holds no array to write as a literal.
    fn literal(
        &mut self,
        ty: &Value<'r>,
        value: &Value<'r>,
        origin: Origin,
        rec: u32,
    ) -> Result<Option<TermId>, LowerError> {
        if rec >= MAX_DEPTH {
            return Err(LowerError::TooDeep { origin });
        }
        let next = rec.saturating_add(1);
        let fail = |error| core_error(origin, error);
        let depth = self.scope.depth();
        match force(self.cx, *ty).map_err(fail)? {
            Value::Array(pair) => self.array_literal(&pair.0, value, origin, next),
            Value::TypeCon(id, args, ..) => {
                let Value::Ctor(ctor, values, ..) = force(self.cx, *value).map_err(fail)? else {
                    return Ok(None);
                };
                let decl =
                    *self.cx.signature().ctor(ctor).ok_or_else(|| {
                        internal(origin, "a constructor the signature does not hold")
                    })?;
                if decl.type_con != id {
                    return Ok(None);
                }
                let arity = values
                    .len()
                    .saturating_sub(self.cx.store().telescope_len(decl.own_fields) as usize);
                let params = values.get(..arity).unwrap_or(&[]).to_vec();
                let fields = open_fields_in(
                    self.cx,
                    self.levels,
                    self.scope.locals(),
                    decl.own_fields,
                    Env::empty().extend(self.cx.region(), args.iter().take(arity).cloned()),
                )
                .map_err(fail)?;
                let mut terms = Vec::with_capacity(values.len());
                for param in &params {
                    terms.push(quote(self.cx, depth, param, QuoteMode::Folded).map_err(fail)?);
                }
                for (field, held) in fields.iter().zip(values.iter().skip(arity)) {
                    let term = match self.literal(&field.ty, held, origin, next)? {
                        Some(term) => term,
                        None => quote(self.cx, depth, held, QuoteMode::Folded).map_err(fail)?,
                    };
                    terms.push(term);
                }
                let store = self.cx.store_mut();
                let head = store.add(Term::own_ctor(ctor), origin);
                if terms.is_empty() {
                    return Ok(Some(head));
                }
                let range = store.add_terms(&terms);
                Ok(Some(store.add(Term::App(head, range), origin)))
            }
            Value::TupleTy(closure, _) => {
                let Value::Tuple(own, values) = force(self.cx, *value).map_err(fail)? else {
                    return Ok(None);
                };
                let fields = open_fields_in(
                    self.cx,
                    self.levels,
                    self.scope.locals(),
                    closure.telescope,
                    closure.env,
                )
                .map_err(fail)?;
                let mut terms = Vec::with_capacity(values.len());
                for (field, held) in fields.iter().zip(values.iter()) {
                    let term = match self.literal(&field.ty, held, origin, next)? {
                        Some(term) => term,
                        None => quote(self.cx, depth, held, QuoteMode::Folded).map_err(fail)?,
                    };
                    terms.push(term);
                }
                let own = own.get(self.cx, 0).map_err(fail)?;
                let ty = quote(self.cx, depth, &own, QuoteMode::Folded).map_err(fail)?;
                let store = self.cx.store_mut();
                let range = store.add_terms(&terms);
                Ok(Some(store.add(Term::Tuple(ty, range), origin)))
            }
            _ => Ok(None),
        }
    }

    /// The literal of a closed array of elements of the type `elem`: a list
    /// of its elements or of their full cells, or `[e; n]` as written.
    fn array_literal(
        &mut self,
        elem: &Value<'r>,
        value: &Value<'r>,
        origin: Origin,
        rec: u32,
    ) -> Result<Option<TermId>, LowerError> {
        let fail = |error| core_error(origin, error);
        let builtins = *self.cx.signature().builtins();
        let (Some(cons), Some(nil), Some(init)) = (
            builtins.ctor(Known::PreludeListPrepend),
            builtins.ctor(Known::PreludeListNil),
            builtins.ctor(Known::PreludeContentInitialized),
        ) else {
            return Ok(None);
        };
        let depth = self.scope.depth();
        let elem_term = quote(self.cx, depth, elem, QuoteMode::Folded).map_err(fail)?;
        // A repeat is read as it is written, before it unfolds, so that
        // `[e; n]` stays one element and a count (`lang.md` 2.10).
        let seen = force_at_with(self.cx, *value, 0, Unfolding::No).map_err(fail)?;
        if let Value::Rigid(Head::Global(id, ..), spine)
        | Value::Unfold(UnfoldHead::Global(id, ..), spine, _) = &seen
            && builtins.global(Known::PreludeReplicate) == Some(*id)
            && let [lus_core::value::Elim::App(args)] = spine.as_slice()
            && let [_, count, item] = args.as_ref()
        {
            let item = match self.literal(elem, item, origin, rec)? {
                Some(term) => term,
                None => quote(self.cx, depth, item, QuoteMode::Folded).map_err(fail)?,
            };
            let count = quote(self.cx, depth, count, QuoteMode::Folded).map_err(fail)?;
            return Ok(Some(
                self.cx
                    .store_mut()
                    .add(Term::Repeat(elem_term, item, count), origin),
            ));
        }
        let mut items = Vec::new();
        let mut at = *value;
        for _ in 0..MAX_DEPTH {
            let (ctor, args) = match force(self.cx, at).map_err(fail)? {
                Value::Ctor(ctor, args, ..) => (ctor, args),
                _ => return Ok(None),
            };
            if ctor == nil {
                let store = self.cx.store_mut();
                let items = store.add_terms(&items);
                return Ok(Some(store.add(Term::List(elem_term, items), origin)));
            }
            if ctor != cons {
                return Ok(None);
            }
            // `Prepend` takes the type of its elements, the element and the
            // rest; a value the evaluator of a closed term wrote back takes
            // the element and the rest alone. A full cell is `.Initialized` of what
            // it holds (`lang.md` 2.10), at any depth of a constant, which no
            // element that runs is, whatever type the list names.
            let (item, rest) = match args.as_ref() {
                [_, item, rest] | [item, rest] => (item, rest),
                _ => return Ok(None),
            };
            let item = match force(self.cx, *item).map_err(fail)? {
                Value::Ctor(found, held, ..) if found == init => match held.as_ref() {
                    [_, element] => *element,
                    _ => return Ok(None),
                },
                _ => *item,
            };
            let item = match self.literal(elem, &item, origin, rec)? {
                Some(term) => term,
                None => quote(self.cx, depth, &item, QuoteMode::Folded).map_err(fail)?,
            };
            items.push(item);
            at = *rest;
        }
        Err(LowerError::TooDeep { origin })
    }

    /// Whether a term is closed over the keys of the instance: it names a
    /// key, or a field of a `match` on one, and no variable that runs
    /// (`lang.md` 2.15). An erased variable is no runtime variable.
    /// True when a term is the mention of a top-level definition whose value
    /// is a constructor, as `target` of `std.target`: a `match` on it is the
    /// branch of that constructor, and no other branch is code (`lang.md`
    /// 5 and 6).
    fn names_a_constructor(&mut self, term: TermId, origin: Origin) -> Result<bool, LowerError> {
        let Some(Term::Global(global, ..)) = self.cx.store().term(term) else {
            return Ok(false);
        };
        let defined = self
            .cx
            .signature()
            .global(global)
            .is_some_and(|decl| decl.kind == GlobalKind::Def && decl.has_body());
        if !defined {
            return Ok(false);
        }
        let value = self.value_here(term, origin)?;
        let value = force(self.cx, value).map_err(|error| core_error(origin, error))?;
        Ok(matches!(value, Value::Ctor(..)))
    }

    fn closed_over_keys(&self, term: TermId, origin: Origin) -> Result<bool, LowerError> {
        let free = free_levels(self.cx, term, self.scope.depth())
            .map_err(|error| core_error(origin, error))?;
        let mut keyed = false;
        for level in free {
            if self.consts.contains(&level.0) {
                keyed = true;
            } else if self.scope.presence(level) != Some(Presence::Erased) {
                return Ok(false);
            }
        }
        Ok(keyed)
    }

    /// The error of a generic body that reads or matches on a binder its
    /// instance erases, with the definition, the argument of class `ghost` and
    /// the type parameter it is given to (`lang.md` 5, LUS6008). Any other
    /// error is given back as it is.
    fn erased_at_instance(&mut self, error: LowerError, origin: Origin) -> LowerError {
        self.erased_by_instance(error, origin, false)
    }

    /// The same, where `matched` says the error came of a `match` on a value
    /// that holds nothing to read. The checker let such a `match` stand only
    /// when the rules of `lang.md` 1.3 hold, so a defect there at an
    /// instance with an argument of class `ghost` is that argument's.
    fn erased_by_instance(
        &mut self,
        error: LowerError,
        origin: Origin,
        matched: bool,
    ) -> LowerError {
        let used = match &error {
            LowerError::ErasedBinder { used, .. } => *used,
            LowerError::Internal { .. } if matched => ErasedUse::Match,
            _ => return error,
        };
        for (place, arg) in self.current_args.iter().enumerate() {
            let InstanceArg::Type(key) = arg else {
                continue;
            };
            let Some(value) = self.instances.keys().value(*key).cloned() else {
                continue;
            };
            let zero = class_of(self.cx, Locals::closed(), &value)
                .is_ok_and(|class| class == Class4::Zero);
            if !zero {
                continue;
            }
            let binder = self
                .binder_names
                .get(&count(place).saturating_add(1))
                .map_or_else(|| "_".to_string(), |name| (self.names)(*name));
            return LowerError::ErasedAtInstance {
                origin,
                definition: self.current,
                argument: self.instances.keys().text(self.cx, self.names, *key),
                binder,
                used,
            };
        }
        error
    }

    /// Hands a value back, or sends it to the exit in tail position.
    fn finish_value(
        &mut self,
        w: &mut Walk<'_, 'r>,
        tail: Tail,
        leaves: Vec<ValueId>,
        origin: Origin,
    ) -> Result<Vec<ValueId>, LowerError> {
        match tail {
            Tail::No => Ok(leaves),
            Tail::To(exit) => {
                w.send(exit, leaves, origin)?;
                Ok(Vec::new())
            }
        }
    }

    /// A variable: the leaves its binder holds.
    fn var(
        &mut self,
        w: &mut Walk<'_, 'r>,
        ix: Ix,
        origin: Origin,
    ) -> Result<Vec<ValueId>, LowerError> {
        let level = Lvl::of_index(self.scope.depth(), ix)
            .ok_or_else(|| internal(origin, "a variable past its scope"))?;
        // The `self` of a local function is its address, wherever it is read.
        if let Some(found) = self.local_self(level) {
            return w.one(Op::ConstCode(found.address), origin);
        }
        let presence = self.scope.presence(level);
        let runtime = matches!(presence, Some(Presence::Leaves | Presence::Empty));
        if runtime && w.captures(level) {
            return Err(internal(
                origin,
                "a lambda or a local function names a runtime variable of the scope around it",
            ));
        }
        if let Some(leaves) = self.read_slot(w, level, origin)? {
            w.note_read(level, 0, &leaves);
            return Ok(leaves);
        }
        match w.env.get(level.0 as usize) {
            Some(Some(leaves)) => Ok(leaves.clone()),
            _ if presence == Some(Presence::Empty) => Ok(Vec::new()),
            // A token is nothing, wherever it is named (`lang.md` 5).
            _ if self.scope.tracked(level) => Ok(Vec::new()),
            // `[e; n]` of more leaves than a value lists is made where it is
            // read, in a new slot, as `[e; n]` written there is.
            _ => match w.repeats.get(&level.0).cloned() {
                Some(repeat) => self.held_repeat(w, &repeat, origin),
                None => Err(internal(origin, "a variable whose leaves are not known")),
            },
        }
    }

    /// A mention of a global that is not applied (`lang.md` 5): the address
    /// of a named function, the value form of any other definition, as
    /// operands and never a call, or nothing for what has no runtime form.
    fn mention_global(
        &mut self,
        w: &mut Walk<'_, 'r>,
        term: TermId,
        global: GlobalId,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let origin = self.origin(term);
        let global = alias_target(self.cx, global);
        let decl = *self
            .cx
            .signature()
            .global(global)
            .ok_or_else(|| internal(origin, "a global the signature does not hold"))?;
        // The name of a cell of static memory is its address, the address
        // of a data symbol that holds the value the cell starts with
        // (`lang.md` 2.2 and 5).
        if let Some(cell) = self.cx.signature().static_cell(global).copied() {
            let data = self.static_cell(w.leaves, global, cell, origin, rec)?;
            let leaves = w.one(Op::ConstData(data), origin)?;
            return self.finish_value(w, tail, leaves, origin);
        }
        let ty = self.eval_closed(decl.ty, origin)?;
        // A declaration of class `ghost` produces nothing (`lang.md` 2.2), and
        // neither does one of class `tracked`, which is a token (`lang.md`
        // 1.1): the `Mask` of the first thread and the access to a
        // cell of static memory, bound around the body of `main`, are
        // (`lang.md` 4.2 and 4.8).
        let nothing = decl.kind == GlobalKind::Extern
            && matches!(
                class_of(self.cx, Locals::closed(), &ty)
                    .map_err(|error| core_error(origin, error))?,
                Class4::Zero | Class4::Tracked
            );
        if nothing || (decl.kind == GlobalKind::Def && !self.runs(global, origin)?) {
            return self.finish_value(w, tail, Vec::new(), origin);
        }
        let body = decl
            .body()
            .and_then(|body| self.cx.store().term(body).map(|node| (body, node)));
        match (decl.kind, &ty, body) {
            // The address of a C function has C's convention, and a function
            // value the program's (`lang.md` 5).
            (GlobalKind::Extern, Value::Pi(..), _) if self.externs.is_symbol(global) => {
                Err(LowerError::DeclaredAsValue {
                    origin,
                    declared: global,
                })
            }
            (GlobalKind::Extern, Value::Pi(..), _) => {
                Err(internal(origin, "an external used as a function value"))
            }
            // A declared value whose type is a `Pointer(T)` is the address the
            // linker gives its name, a data symbol the program does not
            // define (`lang.md` 2.2 and 5).
            (GlobalKind::Extern, Value::Rigid(Head::Global(former, ..), spine), _)
                if Some(*former) == self.cx.signature().builtins().global(Known::MemoryPointer) =>
            {
                let [lus_core::value::Elim::App(args)] = spine.as_slice() else {
                    return Err(internal(origin, "a `Ref` that is not applied to one type"));
                };
                let [held] = args.as_ref() else {
                    return Err(internal(origin, "a `Ref` that is not applied to one type"));
                };
                let held = *held;
                let symbol = self.cx.signature().c_symbol(global);
                let name = (self.names)(symbol.unwrap_or(decl.name));
                if !crate::rir::build::is_name(&name) {
                    return Err(internal(
                        origin,
                        "a declared value has a name that is no C symbol",
                    ));
                }
                let depth = self.scope.depth();
                let lay = self.constant_lay(w.leaves, depth, &held, origin)?;
                let declared = w.leaves.builder_mut().declared(&name, lay);
                let leaves = w.one(Op::ConstDeclared(declared), origin)?;
                self.finish_value(w, tail, leaves, origin)
            }
            // A declared value in the program is an address and nothing
            // else (`lang.md` 2.2), so no checked program reaches here.
            (GlobalKind::Extern, _, _) => Err(internal(
                origin,
                "a declared value with a size that is no address",
            )),
            // The walk of aliases stops at another global only on a cycle,
            // which no checked program has.
            (GlobalKind::Def, _, Some((_, Term::Global(..)))) => Err(internal(
                origin,
                "a definition that names itself through its aliases",
            )),
            (GlobalKind::Def, Value::Pi(pi, _), Some((_, Term::Lam(..)))) => {
                let pi = *pi;
                self.function_address(w, global, &pi, origin, tail)
            }
            // A value form that holds an array held in memory is in
            // read-only static data, which nothing writes: such an array is
            // its place there, and every other leaf a load (`lang.md` 5).
            (GlobalKind::Def, _, Some(_))
                if !self.unbounded
                    && self.holds_held(w.leaves, self.scope.depth(), &ty, origin)? =>
            {
                let depth = self.scope.depth();
                let data = self.constant_data(w.leaves, global, origin, rec)?;
                let lay = self.constant_lay(w.leaves, depth, &ty, origin)?;
                let paths = memory::leaf_paths(w.leaves, &lay, origin)?;
                let base = memory::one_of(w.one(Op::ConstData(data), origin)?, origin)?;
                let leaves = memory::read_in_place(w, base, &paths, origin)?;
                self.finish_value(w, tail, leaves, origin)
            }
            // Any other definition is a value form, or a `const` the checker
            // computed to one (`lang.md` 2.15). It is closed, so it stands
            // in any scope as it is.
            (GlobalKind::Def, _, Some((body, _))) => self.lower(w, body, tail, rec),
            (GlobalKind::Def, _, None) => Err(internal(origin, "a definition with no body")),
        }
    }

    /// The address of a named function, one code leaf (`lang.md` 5).
    fn function_address(
        &mut self,
        w: &mut Walk<'_, 'r>,
        global: GlobalId,
        pi: &Closure<'r>,
        origin: Origin,
        tail: Tail,
    ) -> Result<Vec<ValueId>, LowerError> {
        let depth = self.scope.depth();
        let arity = self.cx.store().telescope_len(pi.telescope);
        let fresh: Vec<Value> = (0..arity)
            .map(|place| Value::var(Lvl(depth.0.saturating_add(place))))
            .collect();
        let instance =
            self.instances
                .instance_of(self.cx, self.levels, &self.scope, global, &fresh)?;
        let number = self.instances.enter(instance.clone(), origin)?;
        let declared = self.declare(w.leaves, number, &instance)?;
        let func = self.address_of(w.leaves, &declared, origin)?;
        let leaves = w.one(Op::ConstCode(func), origin)?;
        self.finish_value(w, tail, leaves, origin)
    }

    /// A call: of a global, of a constructor, of a `loop` or a local
    /// function, of the name of one, or through a function value.
    fn app(
        &mut self,
        w: &mut Walk<'_, 'r>,
        term: TermId,
        head: TermId,
        args: Range<TermId>,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let origin = self.origin(term);
        let node = self
            .cx
            .store()
            .term(head)
            .ok_or_else(|| internal(origin, "a term the store does not hold"))?;
        match node {
            // The address of an element at a number inside static memory
            // is a value form: a constant offset on a symbol
            // (`lang.md` 2.15 and 5).
            Term::Global(global, ..)
                if Some(global) == self.cx.signature().builtins().global(Known::MemoryAtCell)
                    && lus_core::check::closed::is_static_address(self.cx, term) =>
            {
                self.static_element(w, args, origin, tail, rec)
            }
            Term::Global(global, ..) => self.call_global(w, term, global, args, tail, rec),
            Term::Ctor(ctor, ..) => self.ctor(w, term, ctor, args, tail, rec),
            Term::Fix(id) => self.fix(w, head, id, Some(args), tail, rec),
            Term::Var(ix) => {
                let level = Lvl::of_index(self.scope.depth(), ix)
                    .ok_or_else(|| internal(origin, "a variable past its scope"))?;
                match w
                    .self_call(level)
                    .or_else(|| self.local_self(level).map(|found| found.call))
                {
                    Some(call) => self.call_self(w, call, args, origin, tail, rec),
                    None => self.call_value(w, term, head, args, tail, rec),
                }
            }
            _ => self.call_value(w, term, head, args, tail, rec),
        }
    }

    /// A call through a function value. When the value is closed over the
    /// keys of the instance and names a function, `ord.lt` with `ord` a key,
    /// the call is a direct call of it (`lang.md` 2.15 and 4.7); otherwise
    /// it is an indirect call of the value's address.
    fn call_value(
        &mut self,
        w: &mut Walk<'_, 'r>,
        term: TermId,
        head: TermId,
        args: Range<TermId>,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        if self.consts.is_empty() {
            return self.call_code(w, term, head, args, tail, rec);
        }
        let origin = self.origin(term);
        match self.named_function(head, origin)? {
            Some(global) => self.call_global(w, term, global, args, tail, rec),
            None => self.call_code(w, term, head, args, tail, rec),
        }
    }

    /// The function a head closed over the keys names, when it names one.
    fn named_function(
        &mut self,
        head: TermId,
        origin: Origin,
    ) -> Result<Option<GlobalId>, LowerError> {
        if !self.closed_over_keys(head, origin)? {
            return Ok(None);
        }
        let value = self.value_here(head, origin)?;
        let value = force_at_with(self.cx, value, 0, Unfolding::No)
            .map_err(|error| core_error(origin, error))?;
        Ok(match value {
            Value::Unfold(UnfoldHead::Global(global, ..), spine, _) if spine.is_empty() => {
                Some(global)
            }
            Value::Rigid(Head::Global(global, ..), spine) if spine.is_empty() => Some(global),
            _ => None,
        })
    }

    /// A call of a global: an instance of a definition, an extern, or a
    /// `ghost function`, an erased definition or a tracked function, which
    /// produce nothing.
    fn call_global(
        &mut self,
        w: &mut Walk<'_, 'r>,
        term: TermId,
        global: GlobalId,
        args: Range<TermId>,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let origin = self.origin(term);
        let global = alias_target(self.cx, global);
        let kind = self
            .cx
            .signature()
            .global(global)
            .map(|decl| decl.kind)
            .ok_or_else(|| internal(origin, "a global the signature does not hold"))?;
        let no_code = kind == GlobalKind::Extern
            && is_zero_function(self.cx, global).map_err(|error| core_error(origin, error))?;
        // A definition of function type whose value is not a lambda, a
        // field of a record of functions, is a value form: the call goes
        // through it (`lang.md` 2.15).
        let lambda = self
            .cx
            .signature()
            .global(global)
            .and_then(|decl| decl.body())
            .and_then(|body| self.cx.store().term(body))
            .is_none_or(|body| matches!(body, Term::Lam(..)));
        let head = match self.cx.store().term(term) {
            Some(Term::App(head, _)) => Some(head),
            _ => None,
        };
        let runs = kind == GlobalKind::Def && self.runs(global, origin)?;
        match (kind, head) {
            // Nothing of the program goes into a tracked function, so no
            // argument of the call is lowered either (`lang.md` 2.5).
            (GlobalKind::Extern, _) if no_code && self.tracked_function(global, origin)? => {
                self.finish_value(w, tail, Vec::new(), origin)
            }
            (GlobalKind::Extern, _) if no_code => {
                self.call_nothing(w, global, args, origin, tail, rec)
            }
            (GlobalKind::Extern, _) => self.call_extern(w, global, args, origin, tail, rec),
            (GlobalKind::Def, _) if !runs => self.finish_value(w, tail, Vec::new(), origin),
            (GlobalKind::Def, Some(head)) if !lambda => {
                self.call_code(w, term, head, args, tail, rec)
            }
            (GlobalKind::Def, _) => self.call_instance(w, global, args, origin, tail, rec),
        }
    }

    /// A call of a `ghost function`: it produces nothing (`lang.md` 5), and its
    /// arguments are lowered for what they do.
    fn call_nothing(
        &mut self,
        w: &mut Walk<'_, 'r>,
        global: GlobalId,
        args: Range<TermId>,
        origin: Origin,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let (pi, _) = self.global_pi(global, origin)?;
        let presences = match &pi {
            Some(pi) => call_presences(
                self.cx,
                self.levels,
                &Callee::Function {
                    pi,
                    locals: self.scope.locals(),
                },
            )?,
            None => Vec::new(),
        };
        self.lower_args(w, args, &presences, origin, rec)?;
        if !w.live {
            return Ok(Vec::new());
        }
        self.finish_value(w, tail, Vec::new(), origin)
    }

    /// A call of an instance of a definition: a `Call`, or a `TailCall` in
    /// tail position when the callee is of the caller's cycle (`lang.md` 5).
    fn call_instance(
        &mut self,
        w: &mut Walk<'_, 'r>,
        global: GlobalId,
        args: Range<TermId>,
        origin: Origin,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let terms = self.cx.store().terms(args).to_vec();
        let values = self.values_here(&terms, origin)?;
        let instance =
            self.instances
                .instance_of(self.cx, self.levels, &self.scope, global, &values)?;
        let number = self.instances.enter(instance.clone(), origin)?;
        let Declared {
            func,
            presences,
            given,
            cells: own_cells,
            results,
            whole,
            cycle,
            owned,
            hidden,
            outs,
            ..
        } = self.declare(w.leaves, number, &instance)?;
        let returning = matches!(tail, Tail::To(exit) if w.returns(exit));
        // A tail call leaves each field the callee gives back in place in
        // the cell where the caller owes that field of its own result, so
        // the two give back the same fields in place.
        let mut theirs: Vec<usize> = given
            .iter()
            .flatten()
            .chain(&own_cells)
            .map(|back| back.start)
            .collect();
        theirs.sort_unstable();
        let ours: Vec<usize> = w.backs.iter().map(|back| back.given.start).collect();
        let same_result = w.results == results && w.whole == whole;
        // A call in tail position to a function of the same cycle is a jump
        // (`lang.md` 5). The two are of one convention once the walk knows
        // they are joined: on the first walk a call between two that are not
        // yet is an ordinary call, and the second walk gives them one; after
        // it, one that still cannot jump is a fault of the compiler.
        let in_cycle = returning && cycle.is_some() && w.cycle == cycle;
        if in_cycle {
            self.joined
                .insert((self.current_instance(), instance.clone()));
        }
        let tail_call = in_cycle && same_result && theirs == ours;
        if in_cycle && !tail_call {
            if self.cells.is_some() {
                return Err(internal(
                    origin,
                    "a call in tail position in a cycle whose convention is not the caller's",
                ));
            }
            if w.func != Some(func) {
                self.tail_calls
                    .insert((self.current_instance(), instance.clone()));
            }
        }
        // How each binder given back in place is handed over.
        let mut hands: Vec<Option<Hand>> = vec![None; presences.len()];
        let mut lowered_as = presences.clone();
        for (place, back) in given.iter().enumerate() {
            let Some(back) = back else {
                continue;
            };
            let level = match terms
                .get(place)
                .and_then(|term| self.cx.store().term(*term))
            {
                Some(Term::Var(ix)) => Lvl::of_index(self.scope.depth(), ix),
                _ => None,
            };
            let own = level.and_then(|level| w.back_at(level));
            let hand = if tail_call {
                let cell = w
                    .backs
                    .iter()
                    .position(|ours| ours.given.start == back.start)
                    .ok_or_else(|| {
                        internal(origin, "a tail call with a field the caller owes not")
                    })?;
                if own == Some(cell) {
                    Hand::On(cell)
                } else {
                    Hand::Into(cell)
                }
            } else {
                // A binder of class `linear` is given up by the call, so its
                // cell goes with it. One of class `free` may be read again,
                // and is copied (`lang.md` 5).
                let given_up = level.and_then(|level| self.scope.mark(level)) == Some(Mark::One);
                match own {
                    Some(cell)
                        if given_up
                            && w.backs
                                .get(cell)
                                .is_some_and(|ours| ours.given.slot == back.slot) =>
                    {
                        Hand::On(cell)
                    }
                    _ => Hand::Slot,
                }
            };
            if let (Hand::On(_), Some(slot)) = (hand, lowered_as.get_mut(place)) {
                *slot = Presence::Erased;
            }
            if let Some(slot) = hands.get_mut(place) {
                *slot = Some(hand);
            }
        }
        // A tail call ends the frame, so a held array of a binder goes in
        // the slot the frame that entered the cycle owns: this function's
        // own for its own binder, and one it was given for any other.
        let mut targets: BTreeMap<(usize, usize), ValueId> = BTreeMap::new();
        if tail_call && w.func != Some(func) {
            self.tail_calls
                .insert((self.current_instance(), instance.clone()));
        }
        if tail_call {
            for (place, slots) in owned.iter().enumerate() {
                for (leaf, lay) in slots {
                    let found = match w.func == Some(func) {
                        true => w.owned.get(&(place, *leaf)),
                        false => w.hidden.get(&(instance.clone(), place, *leaf)),
                    };
                    let slot = match found {
                        Some(slot) => *slot,
                        None => self.uncollected(w, lay, origin)?,
                    };
                    targets.insert((place, *leaf), slot);
                }
            }
        }
        let lowered = self.lower_args(w, args, &lowered_as, origin, rec)?;
        if !w.live {
            return Ok(Vec::new());
        }
        // Every argument is lowered, so every leaf read from a cell was read
        // before the first store into one.
        let mut flat: Vec<ValueId> = Vec::new();
        let mut cells: Vec<Option<ValueId>> = vec![None; presences.len()];
        let mut stores: Vec<(ValueId, &memory::LeafPaths, usize, ValueId)> = Vec::new();
        let mut writes: Vec<(ValueId, ValueId, Lay)> = Vec::new();
        for (place, leaves) in lowered.iter().enumerate() {
            let hand = hands.get(place).copied().flatten();
            let back = given.get(place).and_then(Option::as_ref);
            let (Some(hand), Some(back)) = (hand, back) else {
                let mine = owned.get(place).map_or(&[][..], Vec::as_slice);
                if tail_call {
                    let found = in_place(&targets, place, leaves, mine, &mut writes, origin)?;
                    flat.extend(found);
                } else {
                    flat.extend(self.owned_slots(w, leaves, mine, origin)?);
                }
                continue;
            };
            self.ready_copy(w, &back.slot.paths, origin)?;
            let address = match hand {
                Hand::Slot => {
                    let slot = w.one(Op::Slot(back.slot.lay.clone()), origin)?;
                    let [address] = slot.as_slice() else {
                        return Err(internal(origin, "an address that is not one leaf"));
                    };
                    *address
                }
                Hand::On(cell) | Hand::Into(cell) => w
                    .backs
                    .get(cell)
                    .map(|ours| ours.address)
                    .ok_or_else(|| internal(origin, "a cell the caller does not have"))?,
            };
            if !matches!(hand, Hand::On(_)) {
                if leaves.len() != back.len() {
                    return Err(internal(
                        origin,
                        "an argument with other leaves than its cell holds",
                    ));
                }
                for (leaf, value) in leaves.iter().enumerate() {
                    if hand == Hand::Slot || !w.is_there(address, leaf, *value) {
                        stores.push((address, &back.slot.paths, leaf, *value));
                    }
                }
            }
            if let Some(slot) = cells.get_mut(place) {
                *slot = Some(address);
            }
            flat.push(address);
        }
        // A field the callee gives back in a cell of its convention: in a
        // jump, the cell where this function owes that field; otherwise a
        // slot of this frame, read once the call returns.
        let mut convention_cells: Vec<ValueId> = Vec::with_capacity(own_cells.len());
        for cell in &own_cells {
            let address = if tail_call {
                w.backs
                    .iter()
                    .find(|ours| ours.given.start == cell.start)
                    .map(|ours| ours.address)
                    .ok_or_else(|| internal(origin, "a jump with a cell the caller owes not"))?
            } else {
                self.ready_copy(w, &cell.slot.paths, origin)?;
                memory::one_of(w.one(Op::Slot(cell.slot.lay.clone()), origin)?, origin)?
            };
            convention_cells.push(address);
            flat.push(address);
        }
        for (address, paths, leaf, value) in stores {
            let one = paths
                .get(leaf..leaf.saturating_add(1))
                .ok_or_else(|| internal(origin, "a leaf past the cell that holds it"))?
                .to_vec();
            memory::store_all(w, address, &one, &[value], origin)?;
        }
        // Every new value is read before the first is written over the one
        // it follows.
        self.write_in_place(w, writes, origin)?;
        // The held arrays of the result go into slots of this frame, or, in
        // a tail call, into the slots this function was given for its own.
        let passed = self.out_slots(w, &outs, tail_call, origin)?;
        flat.extend(passed.iter().map(|(_, address)| *address));
        // The slots of the other functions of the cycle: handed on in a
        // jump, and new ones of this frame where the call enters the cycle.
        let current = self.current_instance();
        for (key, lay) in &hidden {
            let (owner, place, leaf) = key;
            let found = match (tail_call, *owner == current) {
                (true, true) => w.owned.get(&(*place, *leaf)).copied(),
                (true, false) => w.hidden.get(key).copied(),
                (false, _) => None,
            };
            let slot = match found {
                Some(slot) => slot,
                None if tail_call => self.uncollected(w, lay, origin)?,
                None => memory::one_of(w.one(Op::Slot(lay.clone()), origin)?, origin)?,
            };
            flat.push(slot);
        }
        if tail_call {
            w.tail_call(func, flat, origin)?;
            return Ok(Vec::new());
        }
        let returned = w.op(Op::Call { func, args: flat }, origin)?;
        let returned = with(&returned, &passed);
        // The value of the call: what came back in registers, and each
        // binder given back in place read from its cell where its field
        // stands. One the callee left in the very cell this function owes
        // that field in, when the call is what it returns, stays there.
        let mut order: Vec<(usize, usize)> = given
            .iter()
            .enumerate()
            .filter_map(|(place, back)| Some((back.as_ref()?.start, place)))
            .collect();
        // A cell of the convention comes after the binders, numbered on.
        order.extend(
            own_cells
                .iter()
                .enumerate()
                .map(|(number, cell)| (cell.start, given.len().saturating_add(number))),
        );
        order.sort_unstable();
        let short = || internal(origin, "a call that gave fewer leaves than its result has");
        let mut rest = returned.as_slice();
        let mut value = Vec::with_capacity(whole.len());
        let mut kept = Vec::new();
        let mut at = 0usize;
        for (start, place) in order {
            if let Some(number) = place.checked_sub(given.len()) {
                let (Some(cell), Some(address)) =
                    (own_cells.get(number), convention_cells.get(number))
                else {
                    return Err(internal(origin, "a cell of a convention with no address"));
                };
                let before = start.checked_sub(at).ok_or_else(short)?;
                let (taken, others) = rest.split_at_checked(before).ok_or_else(short)?;
                value.extend_from_slice(taken);
                rest = others;
                at = start.saturating_add(cell.len());
                value.extend(memory::load_all(w, *address, &cell.slot.paths, origin)?);
                continue;
            }
            let back = given
                .get(place)
                .and_then(Option::as_ref)
                .ok_or_else(|| internal(origin, "a binder given back in place that is not"))?;
            let before = start.checked_sub(at).ok_or_else(short)?;
            let (taken, others) = rest.split_at_checked(before).ok_or_else(short)?;
            value.extend_from_slice(taken);
            rest = others;
            at = start.saturating_add(back.len());
            let hand = hands.get(place).copied().flatten();
            if let Some(Hand::On(cell)) = hand
                && returning
                && same_result
                && w.backs
                    .get(cell)
                    .is_some_and(|ours| ours.given.start == start)
            {
                kept.push(cell);
                continue;
            }
            let address = cells
                .get(place)
                .copied()
                .flatten()
                .ok_or_else(|| internal(origin, "a binder given back in place with no cell"))?;
            let read = memory::load_all(w, address, &back.slot.paths, origin)?;
            if let Some(Hand::On(cell)) = hand
                && let Some(level) = w.backs.get(cell).and_then(|ours| ours.level)
            {
                w.note_read(level, 0, &read);
            }
            value.extend(read);
        }
        value.extend_from_slice(rest);
        match tail {
            Tail::To(exit) if !kept.is_empty() => {
                w.send_kept(exit, value, &kept, origin)?;
                Ok(Vec::new())
            }
            _ => self.finish_value(w, tail, value, origin),
        }
    }

    /// The function of a lambda or of a local function: built once, the
    /// first time it is asked for.
    fn build_closed(
        &mut self,
        w: &mut Walk<'_, 'r>,
        term: TermId,
        rec: u32,
    ) -> Result<Closed, LowerError> {
        if let Some(found) = w.built.get(&term) {
            return Ok(found.clone());
        }
        if let Some(found) = self.closed_lambdas.get(&term) {
            return Ok(found.clone());
        }
        let origin = self.origin(term);
        // A lambda under no variable, as the value of a top-level definition
        // holds, is the same function wherever it is mentioned.
        let anywhere = free_levels(self.cx, term, self.scope.depth())
            .map_err(|error| core_error(origin, error))?
            .is_empty();
        let closed = self.closed_job(w.leaves, term, rec)?;
        w.built.insert(term, closed.clone());
        if anywhere {
            self.closed_lambdas.insert(term, closed.clone());
        }
        Ok(closed)
    }

    /// A lambda or a local function as a value: its address, one code leaf
    /// (`lang.md` 5).
    fn closure_value(
        &mut self,
        w: &mut Walk<'_, 'r>,
        term: TermId,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let origin = self.origin(term);
        let closed = self.build_closed(w, term, rec)?;
        w.one(Op::ConstCode(closed.address), origin)
    }

    /// A call of an extern: an instruction of the table, or a C symbol.
    fn call_extern(
        &mut self,
        w: &mut Walk<'_, 'r>,
        global: GlobalId,
        args: Range<TermId>,
        origin: Origin,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let terms = self.cx.store().terms(args).to_vec();
        let values = self.values_here(&terms, origin)?;
        let (pi, ty) = self.global_pi(global, origin)?;
        let depth = self.scope.depth();
        let (presences, extern_args, result) = match &pi {
            Some(pi) => {
                let locals = self.scope.locals();
                let mut presences =
                    call_presences(self.cx, self.levels, &Callee::Function { pi, locals })?;
                let opened = lus_core::eval::open_telescope(self.cx, pi, &values, 0)
                    .map_err(|error| core_error(origin, error))?;
                // A key is erased at the call: the extern reads its value
                // form, and nothing is passed (`lang.md` 2.15).
                for (binder, presence) in opened.iter().zip(presences.iter_mut()) {
                    if binder.key {
                        *presence = Presence::Erased;
                    }
                }
                let extern_args: Vec<ExternArg> = opened
                    .into_iter()
                    .zip(presences.iter())
                    .zip(values.iter())
                    .map(|((binder, presence), value)| ExternArg {
                        presence: *presence,
                        ty: binder.ty,
                        value: Some(*value),
                    })
                    .collect();
                let result = close_body(self.cx, pi, &values, 0)
                    .map_err(|error| core_error(origin, error))?;
                (presences, extern_args, result)
            }
            None => (Vec::new(), Vec::new(), ty),
        };
        let names = self.scope_names(depth);
        let call = ExternCall {
            extern_id: global,
            origin,
            depth,
            scope: &names,
            args: &extern_args,
            result: &result,
        };
        if self.externs.is_write(global)
            && let Some(done) = self.write_repeat(w, &call, args, &presences, origin, tail, rec)?
        {
            return Ok(done);
        }
        // What the call asks of the program is made before its arguments
        // are lowered, and its instructions are written after them.
        let plan = self
            .externs
            .plan(self.cx, self.levels, self.names, w.leaves, &call)?;
        let lowered = self.lower_args(w, args, &presences, origin, rec)?;
        if !w.live {
            return Ok(Vec::new());
        }
        let at = w
            .block
            .ok_or_else(|| internal(origin, "a call with no open block"))?;
        let done = plan.emit(w.leaves.builder().program(), &mut w.body, at, &lowered)?;
        if done.ended {
            w.live = false;
            w.block = None;
            return Ok(Vec::new());
        }
        w.block = Some(done.block);
        self.finish_value(w, tail, done.leaves, origin)
    }

    /// A write into a cell of `[e; n]`, a name bound to one or the term
    /// itself, as a loop of stores or `memset` (`lang.md` 5). `None` when
    /// the value written is no such repeat, with nothing lowered.
    #[allow(clippy::too_many_arguments)]
    fn write_repeat(
        &mut self,
        w: &mut Walk<'_, 'r>,
        call: &ExternCall<'_, 'r>,
        args: Range<TermId>,
        presences: &[Presence],
        origin: Origin,
        tail: Tail,
        rec: u32,
    ) -> Result<Option<Vec<ValueId>>, LowerError> {
        let terms = self.cx.store().terms(args).to_vec();
        // The address is the first operand and the value the last.
        let operands: Vec<usize> = presences
            .iter()
            .enumerate()
            .filter(|(_, presence)| **presence == Presence::Leaves)
            .map(|(index, _)| index)
            .collect();
        let (Some(&address), Some(&value), 2) = (operands.first(), operands.last(), operands.len())
        else {
            return Ok(None);
        };
        let (Some(&address), Some(&value)) = (terms.get(address), terms.get(value)) else {
            return Ok(None);
        };
        let named = match self.cx.store().term(value) {
            Some(Term::Var(ix)) => Lvl::of_index(self.scope.depth(), ix)
                .and_then(|level| w.repeats.get(&level.0).cloned()),
            _ => None,
        };
        if named.is_none() && self.loop_repeat(value, origin)?.is_none() {
            return Ok(None);
        }
        let base = self.lower(w, address, Tail::No, rec)?;
        if !w.live {
            return Ok(Some(Vec::new()));
        }
        let base = base
            .first()
            .copied()
            .filter(|_| base.len() == 1)
            .ok_or_else(|| internal(origin, "a cell whose address is not one leaf"))?;
        let repeat = match named {
            Some(repeat) => repeat,
            None => match self.repeat_of(w, value, origin, rec)? {
                Some(repeat) => repeat,
                // The element ended the block: nothing after it runs.
                None => return Ok(Some(Vec::new())),
            },
        };
        let fill = self
            .externs
            .fill(w.leaves, call.origin, call.extern_id, repeat.is_bytes())?;
        self.fill(w, base, &repeat, fill, origin)?;
        self.finish_value(w, tail, Vec::new(), origin).map(Some)
    }

    /// The arguments of a call, each by what its binder is: an erased one is
    /// not lowered, one with no size is lowered for what it does and gives
    /// no leaf.
    fn lower_args(
        &mut self,
        w: &mut Walk<'_, 'r>,
        args: Range<TermId>,
        presences: &[Presence],
        origin: Origin,
        rec: u32,
    ) -> Result<Vec<Vec<ValueId>>, LowerError> {
        let terms = self.cx.store().terms(args).to_vec();
        if terms.len() != presences.len() {
            return Err(internal(
                origin,
                "a call with the wrong number of arguments",
            ));
        }
        let mut out = Vec::with_capacity(terms.len());
        for (term, presence) in terms.iter().zip(presences.iter()) {
            if !w.live {
                break;
            }
            out.push(self.lower_arg(w, *term, *presence, rec)?);
        }
        Ok(out)
    }

    /// One argument of a call, by what its binder is.
    fn lower_arg(
        &mut self,
        w: &mut Walk<'_, 'r>,
        term: TermId,
        presence: Presence,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        match presence {
            Presence::Erased => Ok(Vec::new()),
            Presence::Empty => {
                self.lower(w, term, Tail::No, rec)?;
                Ok(Vec::new())
            }
            Presence::Leaves => self.lower(w, term, Tail::No, rec),
        }
    }

    /// The fields of a constructor or a tuple, as [`Self::lower_args`]
    /// lowers them. In a value held whole in memory, `[e; n]` that a write
    /// fills by a loop is kept as its element, so that it is filled where
    /// its field lies in the block and not stored cell by cell (`lang.md`
    /// 5).
    fn lower_parts(
        &mut self,
        w: &mut Walk<'_, 'r>,
        args: Range<TermId>,
        presences: &[Presence],
        whole: bool,
        origin: Origin,
        rec: u32,
    ) -> Result<Vec<Part>, LowerError> {
        if !whole {
            let lowered = self.lower_args(w, args, presences, origin, rec)?;
            return Ok(lowered.into_iter().map(Part::Leaves).collect());
        }
        let terms = self.cx.store().terms(args).to_vec();
        if terms.len() != presences.len() {
            return Err(internal(
                origin,
                "a call with the wrong number of arguments",
            ));
        }
        let mut out = Vec::with_capacity(terms.len());
        for (term, presence) in terms.iter().zip(presences.iter()) {
            if !w.live {
                break;
            }
            if *presence == Presence::Leaves
                && let Some(part) = self.repeat_part(w, *term, origin, rec)?
            {
                out.push(part);
                continue;
            }
            out.push(Part::Leaves(self.lower_arg(w, *term, *presence, rec)?));
        }
        Ok(out)
    }

    /// A field of a value held whole that is `[e; n]` a write fills by a
    /// loop, lowered; `None` for any other, with nothing lowered. Past the
    /// leaves a value lists it is a held array, the address of a slot as its
    /// value is anywhere.
    fn repeat_part(
        &mut self,
        w: &mut Walk<'_, 'r>,
        term: TermId,
        origin: Origin,
        rec: u32,
    ) -> Result<Option<Part>, LowerError> {
        if self.loop_repeat(term, origin)?.is_none() {
            return Ok(None);
        }
        let Some(repeat) = self.repeat_of(w, term, origin, rec)? else {
            // The element ended the block: nothing after it runs.
            return Ok(Some(Part::Leaves(Vec::new())));
        };
        if repeat.len() > 0 && repeat.len() <= MOST_LEAVES {
            return Ok(Some(Part::Repeat(repeat)));
        }
        Ok(Some(Part::Leaves(match repeat.leaves() {
            Some(leaves) => leaves,
            None => self.held_repeat(w, &repeat, origin)?,
        })))
    }

    /// A call through a function value: an indirect call of its address with
    /// the arguments (`lang.md` 5).
    fn call_code(
        &mut self,
        w: &mut Walk<'_, 'r>,
        term: TermId,
        head: TermId,
        args: Range<TermId>,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let origin = self.origin(term);
        let ty = self.type_here(head, origin)?;
        let Value::Pi(pi, class) = ty else {
            return Err(internal(origin, "a call of a value that is no function"));
        };
        // A call of a tracked function is nothing, and neither its callee
        // nor its arguments are in the program (`lang.md` 2.5 and 5).
        if class == PiClass::Tracked {
            return self.finish_value(w, tail, Vec::new(), origin);
        }
        let depth = self.scope.depth();
        let locals = self.scope.locals();
        let presences =
            call_presences(self.cx, self.levels, &Callee::Function { pi: &pi, locals })?;
        let mut params: Vec<Ty> = Vec::new();
        let fields = open_fields_in(
            self.cx,
            self.levels,
            self.scope.locals(),
            pi.telescope,
            pi.env,
        )
        .map_err(|error| core_error(origin, error))?;
        let above = fields
            .last()
            .map_or(depth, |last| Lvl(last.level.0.saturating_add(1)));
        let fresh: Vec<Value> = fields.iter().map(|field| Value::var(field.level)).collect();
        for field in &fields {
            if field.presence == Presence::Leaves {
                params.extend(self.leaves_of(w.leaves, above, &field.ty, origin)?);
            }
        }
        let result =
            close_body(self.cx, &pi, &fresh, 0).map_err(|error| core_error(origin, error))?;
        let whole = self.leaves_of(w.leaves, above, &result, origin)?;
        // A function value has the plain convention: every held array of
        // its result goes back in a slot of the caller (`lang.md` 5).
        let outs = self.outs_of(w.leaves, above, &result, origin)?;
        let results = without(&whole, &outs);
        params.extend(outs.iter().map(|_| Ty::Ptr));
        let callee = self.lower(w, head, Tail::No, rec)?;
        if !w.live {
            return Ok(Vec::new());
        }
        let lowered = self.lower_args(w, args, &presences, origin, rec)?;
        if !w.live {
            return Ok(Vec::new());
        }
        let [code] = callee.as_slice() else {
            return Err(internal(origin, "a function value that is not one address"));
        };
        let mut flat: Vec<ValueId> = lowered.into_iter().flatten().collect();
        let passed = self.out_slots(w, &outs, false, origin)?;
        flat.extend(passed.iter().map(|(_, address)| *address));
        let leaves = w.op(
            Op::CallCode {
                code: *code,
                params,
                results,
                args: flat,
            },
            origin,
        )?;
        let leaves = with(&leaves, &passed);
        self.finish_value(w, tail, leaves, origin)
    }

    /// A call of the name of a `loop` or of a local function, inside its
    /// body: a jump to the loop's header, or a call of the function.
    fn call_self(
        &mut self,
        w: &mut Walk<'_, 'r>,
        call: SelfCall,
        args: Range<TermId>,
        origin: Origin,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        match call {
            SelfCall::Loop {
                header,
                presences,
                sizes,
                slots,
            } => {
                if tail == Tail::No {
                    return Err(internal(
                        origin,
                        "a loop's name called out of tail position",
                    ));
                }
                let lowered = self.lower_args(w, args, &presences, origin, rec)?;
                if !w.live {
                    return Ok(Vec::new());
                }
                check_sizes(lowered.iter().map(Vec::len), &sizes, origin)?;
                let flat: Vec<ValueId> = lowered.into_iter().flatten().collect();
                let args = self.write_states(w, &flat, &slots, origin)?;
                w.go_round(Round::Loop(header), args, origin)?;
                Ok(Vec::new())
            }
            SelfCall::Function {
                func,
                presences,
                cycle,
                results,
                owned,
                outs,
            } => {
                let tail_call = match tail {
                    Tail::To(exit) => {
                        w.returns(exit)
                            && cycle.is_some()
                            && w.cycle == cycle
                            && w.results == results
                    }
                    Tail::No => false,
                };
                let lowered = self.lower_args(w, args, &presences, origin, rec)?;
                if !w.live {
                    return Ok(Vec::new());
                }
                // The held arrays of the binders go in slots the caller
                // owns: new ones, or in a jump the function's own.
                let mut flat: Vec<ValueId> = Vec::new();
                let mut writes = Vec::new();
                for (place, leaves) in lowered.iter().enumerate() {
                    let mine = owned.get(place).map_or(&[][..], Vec::as_slice);
                    if tail_call {
                        let own = w.owned.clone();
                        flat.extend(in_place(&own, place, leaves, mine, &mut writes, origin)?);
                    } else {
                        flat.extend(self.owned_slots(w, leaves, mine, origin)?);
                    }
                }
                self.write_in_place(w, writes, origin)?;
                let passed = self.out_slots(w, &outs, tail_call, origin)?;
                flat.extend(passed.iter().map(|(_, address)| *address));
                if tail_call {
                    w.tail_call(func, flat, origin)?;
                    return Ok(Vec::new());
                }
                let leaves = w.op(Op::Call { func, args: flat }, origin)?;
                let leaves = with(&leaves, &passed);
                self.finish_value(w, tail, leaves, origin)
            }
        }
    }

    /// A constructor applied to the parameters of its type and its fields:
    /// the leaves of the fields that exist, or a `Make` of its variant.
    fn ctor(
        &mut self,
        w: &mut Walk<'_, 'r>,
        term: TermId,
        ctor: lus_term::ids::CtorId,
        args: Range<TermId>,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let origin = self.origin(term);
        let decl = *self
            .cx
            .signature()
            .ctor(ctor)
            .ok_or_else(|| internal(origin, "a constructor the signature does not hold"))?;
        let (arity, several) = {
            let type_decl = self
                .cx
                .signature()
                .type_con(decl.type_con)
                .ok_or_else(|| internal(origin, "a type the signature does not hold"))?;
            (
                self.cx.store().telescope_len(type_decl.own_params) as usize,
                type_decl.ctors.len() >= 2,
            )
        };
        // A type whose other constructors are never built is laid out as the
        // one that is, alone: that one is a record, and any other is code
        // that never runs (`lang.md` 5).
        let ty = self.type_here(term, origin)?;
        let alone = match (several, force(self.cx, ty)) {
            (true, Ok(Value::TypeCon(id, type_args, ..))) => {
                lus_core::layout::built_alone(self.cx, id, &type_args, self.scope.depth().0)
                    .map_err(|error| core_error(origin, error))?
            }
            _ => None,
        };
        let several = several && alone.is_none();
        let terms = self.cx.store().terms(args).to_vec();
        let fields = self.cx.store().telescope_len(decl.own_fields) as usize;
        if terms.len() != arity.saturating_add(fields) {
            return Err(internal(origin, "a constructor not given every argument"));
        }
        let params_terms = terms.get(..arity).unwrap_or(&[]);
        let params = self.values_here(params_terms, origin)?;
        let depth = self.scope.depth();
        let fields = open_fields_in(
            self.cx,
            self.levels,
            self.scope.locals(),
            decl.own_fields,
            Env::empty().extend(self.cx.region(), params),
        )
        .map_err(|error| core_error(origin, error))?;
        let presences: Vec<Presence> = fields.iter().map(|field| field.presence).collect();
        if alone.is_some_and(|alone| alone != ctor) {
            let mut all = vec![Presence::Erased; arity];
            all.extend(presences);
            self.lower_parts(w, args, &all, false, origin, rec)?;
            if w.live {
                w.end(End::Unreachable, origin)?;
            }
            return Ok(Vec::new());
        }
        let tys = self.leaves_of(w.leaves, depth, &ty, origin)?;
        // A variant is made from its fields; a record is its fields.
        let make = match tys.as_slice() {
            [Ty::Variant(id)] if several => Some((*id, decl.number)),
            _ => None,
        };
        // A type held whole in memory is made in a new slot (`lang.md` 5).
        let held = match (tys.as_slice(), several) {
            ([Ty::Ptr], true) => self.held_parts(w.leaves, depth, &ty, origin)?,
            _ => None,
        };
        let record = match (&held, make) {
            (None, None) => self.whole_record(w.leaves, &ty, origin)?,
            _ => None,
        };
        let whole = record.is_some() || (held.is_some() && !self.unbounded);
        let sizes = self.field_sizes(w.leaves, &fields, depth, origin)?;
        let mut all = vec![Presence::Erased; arity];
        all.extend(presences);
        let lowered = self.lower_parts(w, args, &all, whole, origin, rec)?;
        if !w.live {
            return Ok(Vec::new());
        }
        let own = lowered.get(arity..).unwrap_or(&[]);
        check_sizes(own.iter().map(Part::len), &sizes, origin)?;
        if let Some(parts) = held {
            let leaves = self.held_make(w, &parts, decl.number, lowered, origin)?;
            return self.finish_value(w, tail, leaves, origin);
        }
        let leaves = match (make, record) {
            (Some((variant, number)), _) => w.one(
                Op::Make {
                    variant,
                    ctor: number,
                    fields: memory::flat(lowered, origin)?,
                },
                origin,
            )?,
            (None, Some(id)) => self.fold_record(w, id, &lowered, origin)?,
            (None, None) => memory::flat(lowered, origin)?,
        };
        self.finish_value(w, tail, leaves, origin)
    }

    /// The layout of a record held whole in memory, or `None` for any other
    /// type: its fields have more leaves than a value lists (`lang.md` 5).
    fn held_record(
        &mut self,
        leaves: &mut Leaves<'r>,
        ty: &Value<'r>,
        origin: Origin,
    ) -> Result<Option<LayoutId>, LowerError> {
        let depth = self.scope.depth();
        let whole = leaves
            .held_whole(self.cx, self.levels, self.names, depth, ty)
            .map_err(|error| self.leaf_error(error, origin, depth, ty))?;
        if !whole {
            return Ok(None);
        }
        let closed = self.close_erased(depth, ty, origin)?;
        match self.lay_here(leaves, depth, &closed, origin)? {
            Lay::Struct(id) => Ok(Some(id)),
            _ => Err(internal(
                origin,
                "a record held whole that is laid out as no struct",
            )),
        }
    }

    /// The layout of a record whose value is made in a block: one held
    /// whole ([`Self::held_record`]), but not while a constant is written
    /// into static data, where it is its leaves however many.
    fn whole_record(
        &mut self,
        leaves: &mut Leaves<'r>,
        ty: &Value<'r>,
        origin: Origin,
    ) -> Result<Option<LayoutId>, LowerError> {
        match self.unbounded {
            true => Ok(None),
            false => self.held_record(leaves, ty, origin),
        }
    }

    /// The value of a record held whole laid out as the struct `id`, made
    /// of its fields: a new slot they are written in, by the offset of each,
    /// its address the value (`lang.md` 5).
    fn fold_record(
        &mut self,
        w: &mut Walk<'_, 'r>,
        id: LayoutId,
        fields: &[Part],
        origin: Origin,
    ) -> Result<Vec<ValueId>, LowerError> {
        let paths = memory::inner_paths(w.leaves, id, origin)?;
        let slot = w.one(Op::Slot(Lay::Struct(id)), origin)?;
        let block = memory::one_of(slot.clone(), origin)?;
        self.ready_copy(w, &paths, origin)?;
        self.write_parts(w, block, Block::Record(id, &paths), fields, origin)?;
        Ok(slot)
    }

    /// The struct of a record held whole and where each leaf of its fields
    /// lies in its block, or `None` for any other type (`lang.md` 5).
    fn record_paths(
        &mut self,
        leaves: &mut Leaves<'r>,
        ty: &Value<'r>,
        origin: Origin,
    ) -> Result<Option<(LayoutId, LeafPaths)>, LowerError> {
        let Some(id) = self.held_record(leaves, ty, origin)? else {
            return Ok(None);
        };
        Ok(Some((id, memory::inner_paths(leaves, id, origin)?)))
    }

    /// A type held whole in memory, made of the constructor `number` and
    /// its fields: a new slot with the tag at its start, when the type has
    /// one, and each field written where the layout puts it, and its address
    /// the value (`lang.md` 5). While a constant is written into static
    /// data, it is the constructor of its variant in memory over every leaf.
    fn held_make(
        &mut self,
        w: &mut Walk<'_, 'r>,
        parts: &HeldParts,
        number: u32,
        fields: Vec<Part>,
        origin: Origin,
    ) -> Result<Vec<ValueId>, LowerError> {
        if self.unbounded {
            return w.one(
                Op::Make {
                    variant: parts.memory,
                    ctor: number,
                    fields: memory::flat(fields, origin)?,
                },
                origin,
            );
        }
        let places = parts
            .ctors
            .get(number as usize)
            .ok_or_else(|| internal(origin, "a constructor past its variant"))?;
        let slot = w.one(Op::Slot(parts.lay.clone()), origin)?;
        let block = memory::one_of(slot.clone(), origin)?;
        // The niche shape has no tag: its niche is written after the fields.
        if let Some(variant) = parts.tag
            && parts.niche.is_none()
        {
            let tag = memory::one_of(
                w.one(
                    Op::Make {
                        variant,
                        ctor: number,
                        fields: Vec::new(),
                    },
                    origin,
                )?,
                origin,
            )?;
            w.op(
                Op::Store {
                    to: block,
                    value: tag,
                    volatile: false,
                    unaligned: parts.loose,
                },
                origin,
            )?;
        }
        let block_of = Block::Ctor(places, parts.loose);
        self.write_parts(w, block, block_of, &fields, origin)?;
        if let Some(niche) = &parts.niche {
            memory::niche_store(w, block, niche, number as usize, origin)?;
        }
        Ok(slot)
    }

    /// What the walk needs of a type held whole in memory, or `None` for any
    /// other type ([`memory::held_parts`]).
    fn held_parts(
        &mut self,
        leaves: &mut Leaves<'r>,
        depth: Lvl,
        ty: &Value<'r>,
        origin: Origin,
    ) -> Result<Option<HeldParts>, LowerError> {
        let closed = self.close_erased(depth, ty, origin)?;
        let lay = self.lay_here(leaves, depth, &closed, origin)?;
        memory::held_parts(leaves, lay, self.target, origin)
    }

    /// A tuple: the leaves of its fields that exist.
    fn tuple(
        &mut self,
        w: &mut Walk<'_, 'r>,
        ty: TermId,
        fields: Range<TermId>,
        origin: Origin,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let value = self.value_here(ty, origin)?;
        let forced = force(self.cx, value).map_err(|error| core_error(origin, error))?;
        let value_of_tuple = forced;
        let Value::TupleTy(closure, _) = forced else {
            return Err(internal(origin, "a tuple whose type is no tuple type"));
        };
        let depth = self.scope.depth();
        let opened = open_fields_in(
            self.cx,
            self.levels,
            self.scope.locals(),
            closure.telescope,
            closure.env,
        )
        .map_err(|error| core_error(origin, error))?;
        let mut presences: Vec<Presence> = opened.iter().map(|field| field.presence).collect();
        let mut sizes = self.field_sizes(w.leaves, &opened, depth, origin)?;
        // The value a function returns: a field that is the very binder
        // it gives back in place is in its cell already, so it is neither
        // read nor written (`lang.md` 5).
        let mut kept = Vec::new();
        if let Tail::To(exit) = tail
            && w.returns(exit)
        {
            let terms = self.cx.store().terms(fields).to_vec();
            for (number, back) in w.backs.iter().enumerate() {
                let named = terms
                    .get(back.given.field)
                    .and_then(|term| self.cx.store().term(*term));
                if let Some(Term::Var(ix)) = named
                    && back.level.is_some()
                    && Lvl::of_index(self.scope.depth(), ix) == back.level
                    && let (Some(presence), Some(size)) = (
                        presences.get_mut(back.given.field),
                        sizes.get_mut(back.given.field),
                    )
                {
                    *presence = Presence::Erased;
                    *size = 0;
                    kept.push(number);
                }
            }
        }
        let record = self.whole_record(w.leaves, &value_of_tuple, origin)?;
        let lowered = self.lower_parts(w, fields, &presences, record.is_some(), origin, rec)?;
        if !w.live {
            return Ok(Vec::new());
        }
        check_sizes(lowered.iter().map(Part::len), &sizes, origin)?;
        let flat = match record {
            Some(id) => self.fold_record(w, id, &lowered, origin)?,
            None => memory::flat(lowered, origin)?,
        };
        match tail {
            Tail::To(exit) if !kept.is_empty() => {
                w.send_kept(exit, flat, &kept, origin)?;
                Ok(Vec::new())
            }
            _ => self.finish_value(w, tail, flat, origin),
        }
    }

    /// A field: its leaves among the record's (`lang.md` 5).
    fn proj(
        &mut self,
        w: &mut Walk<'_, 'r>,
        base: TermId,
        field: u32,
        origin: Origin,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let (start, len) = self.field_place(w.leaves, base, field, origin)?;
        let record = self.type_here(base, origin)?;
        let whole = self.record_paths(w.leaves, &record, origin)?;
        // A field of a binder given back in place is read where it sits in
        // the binder's cell: the leaves of the field, and no other
        // (`lang.md` 5).
        if whole.is_none()
            && let Some(Term::Var(ix)) = self.cx.store().term(base)
            && let Some(level) = Lvl::of_index(self.scope.depth(), ix)
            && w.back_at(level).is_some()
        {
            let Some((address, paths)) = w.slots.get(&level.0).cloned() else {
                return Err(internal(
                    origin,
                    "a binder given back in place with no cell",
                ));
            };
            let part = paths
                .get(start..start.saturating_add(len))
                .ok_or_else(|| internal(origin, "a field past the leaves of its record"))?
                .to_vec();
            self.ready_copy(w, &part, origin)?;
            let leaves = memory::load_all(w, address, &part, origin)?;
            w.note_read(level, start, &leaves);
            return self.finish_value(w, tail, leaves, origin);
        }
        let lowered = self.lower(w, base, Tail::No, rec)?;
        if !w.live {
            return Ok(Vec::new());
        }
        // A record held whole is read where its block lies: the leaves of
        // the field, and no other (`lang.md` 5).
        let leaves = match whole {
            Some((id, paths)) => {
                let block = memory::one_of(lowered, origin)?;
                memory::read_leaves(w, block, Block::Record(id, &paths), start, len, origin)?
            }
            None => lowered
                .get(start..start.saturating_add(len))
                .map(<[ValueId]>::to_vec)
                .ok_or_else(|| internal(origin, "a field past the leaves of its record"))?,
        };
        self.finish_value(w, tail, leaves, origin)
    }

    /// Where the leaves of a field start among those of its record, and how
    /// many it has.
    fn field_place(
        &mut self,
        leaves: &mut Leaves<'r>,
        base: TermId,
        field: u32,
        origin: Origin,
    ) -> Result<(usize, usize), LowerError> {
        let ty = self.type_here(base, origin)?;
        let depth = self.scope.depth();
        // A record that is not in the program has no leaf, so neither has a
        // field of it, whatever its type (`lang.md` 2.4).
        let holder = held(self.cx, self.levels, &mut self.scope, base)
            .map_err(|error| core_error(origin, error))?;
        if holder != Held::Program {
            return Ok((0, 0));
        }
        let fields = self.record_fields(&ty, origin)?;
        let above = fields
            .last()
            .map_or(depth, |last| Lvl(last.level.0.saturating_add(1)));
        let mut start = 0usize;
        for (place, one) in fields.iter().enumerate() {
            let size = if one.presence == Presence::Leaves {
                self.leaves_of(leaves, above, &one.ty, origin)?.len()
            } else {
                0
            };
            if place == field as usize {
                return Ok((start, size));
            }
            start = start.saturating_add(size);
        }
        Err(internal(origin, "a field past the end of its record"))
    }

    /// How many leaves each field of a constructor or a tuple has by its
    /// type: none for a field that does not exist.
    fn field_sizes(
        &mut self,
        leaves: &mut Leaves<'r>,
        fields: &[super::erase::Field<'r>],
        depth: Lvl,
        origin: Origin,
    ) -> Result<Vec<usize>, LowerError> {
        let above = fields
            .last()
            .map_or(depth, |last| Lvl(last.level.0.saturating_add(1)));
        let mut sizes = Vec::with_capacity(fields.len());
        for field in fields {
            if field.presence != Presence::Leaves {
                sizes.push(0);
                continue;
            }
            // In static data a held array is its leaves, however many.
            if self.unbounded && self.holds_held(leaves, above, &field.ty, origin)? {
                let ty = self.close_erased(above, &field.ty, origin)?;
                let lay = self.lay_here(leaves, above, &ty, origin)?;
                sizes.push(memory::every_leaf(leaves, &lay, origin)?.len());
                continue;
            }
            sizes.push(self.leaves_of(leaves, above, &field.ty, origin)?.len());
        }
        Ok(sizes)
    }

    /// The fields of a record type, a tuple type or a type of one
    /// constructor, opened over fresh variables above the scope.
    fn record_fields(
        &mut self,
        ty: &Value<'r>,
        origin: Origin,
    ) -> Result<Vec<super::erase::Field<'r>>, LowerError> {
        let fail = |error| core_error(origin, error);
        match ty {
            Value::TupleTy(closure, _) => open_fields_in(
                self.cx,
                self.levels,
                self.scope.locals(),
                closure.telescope,
                closure.env,
            )
            .map_err(fail),
            Value::TypeCon(id, args, ..) => {
                let decl = self
                    .cx
                    .signature()
                    .type_con(*id)
                    .ok_or_else(|| internal(origin, "a type the signature does not hold"))?;
                let [only] = decl.ctors.as_slice() else {
                    return Err(internal(
                        origin,
                        "a field of a type of several constructors",
                    ));
                };
                let arity = self.cx.store().telescope_len(decl.own_params) as usize;
                let fields = self
                    .cx
                    .signature()
                    .ctor(*only)
                    .ok_or_else(|| internal(origin, "a constructor the signature does not hold"))?
                    .own_fields;
                let params = args.get(..arity).unwrap_or(&[]).to_vec();
                open_fields_in(
                    self.cx,
                    self.levels,
                    self.scope.locals(),
                    fields,
                    Env::empty().extend(self.cx.region(), params),
                )
                .map_err(fail)
            }
            _ => Err(internal(origin, "a field of a value that is no record")),
        }
    }

    /// A binding: its value lowered when it is named at runtime, then the
    /// body with the name bound to its leaves. The value is lowered once,
    /// here, so a call that is no term is emitted where its statement
    /// stands and every later mention of the name reads its result (rule 6
    /// of `lang.md` 1.3).
    fn lower_let(
        &mut self,
        w: &mut Walk<'_, 'r>,
        id: LetId,
        origin: Origin,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let data = self
            .cx
            .store()
            .let_data(id)
            .ok_or_else(|| internal(origin, "a binding the store does not hold"))?;
        let ty = self.value_here(data.ty, origin)?;
        let (class, presence) =
            let_presence(self.cx, self.levels, self.info, &self.scope, id, &ty)?;
        // A binding whose body gives back what it bound, and nothing else,
        // is its value where it stands: a call in tail position stays one,
        // and inside a recursion cycle a jump (`lang.md` 5).
        if matches!(tail, Tail::To(_))
            && presence != Presence::Erased
            && gives_back(self.cx, data.ty, data.body)
        {
            return self.lower(w, data.value, tail, rec);
        }
        let new = binds_a_new_value(self.cx, self.scope.locals(), data.value, 0)
            .map_err(|error| core_error(origin, error))?;
        // `[e; n]` bound to a name is kept as its element, so that a write
        // of the name into a cell is a loop of stores; its leaves stand too
        // where a value holds them.
        let repeat = match presence {
            Presence::Leaves => self.repeat_of(w, data.value, origin, rec)?,
            _ => None,
        };
        if !w.live {
            return Ok(Vec::new());
        }
        let leaves = match (presence, &repeat) {
            (Presence::Erased, _) => None,
            (Presence::Empty, _) => {
                self.lower(w, data.value, Tail::No, rec)?;
                Some(Vec::new())
            }
            (Presence::Leaves, Some(repeat)) => repeat.leaves(),
            (Presence::Leaves, None) => Some(self.lower(w, data.value, Tail::No, rec)?),
        };
        if !w.live {
            return Ok(Vec::new());
        }
        let len = self.scope.len();
        let level = if new {
            // What such a call gives is a new value that only its type
            // speaks of: the name has no definition, so nothing unfolds it
            // into a second call.
            self.scope.bind(ty, mark_of(class), presence)
        } else {
            let value = self.value_here(data.value, origin)?;
            let level = self.scope.define(ty, value, presence);
            if class == Class::Tracked {
                self.scope.track(level);
            }
            level
        };
        self.origins.insert(level.0, origin);
        self.binder_names.insert(level.0, data.name);
        w.bind(level, leaves);
        if let Some(repeat) = repeat {
            w.repeats.insert(level.0, repeat);
        }
        let body = self.lower(w, data.body, tail, rec);
        self.scope.truncate(len);
        body
    }

    /// A `match`, by its kind (`lang.md` 5 and 1.3 rule 5).
    fn lower_match(
        &mut self,
        w: &mut Walk<'_, 'r>,
        id: MatchId,
        origin: Origin,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let data = self
            .cx
            .store()
            .match_data(id)
            .ok_or_else(|| internal(origin, "a match the store does not hold"))?;
        if let Some(place) = data.place {
            return self.place_match(w, &data, place, origin, tail, rec);
        }
        if !self.consts.is_empty() && self.closed_over_keys(data.scrutinee, origin)? {
            return self.decided_match(w, &data, origin, tail, rec);
        }
        if self.names_a_constructor(data.scrutinee, origin)? {
            return self.decided_match(w, &data, origin, tail, rec);
        }
        let erased = erased_scrutinee(self.cx, &self.scope, data.scrutinee);
        let kind = match_kind(self.cx, self.levels, &mut self.scope, &data)
            .map_err(|error| self.erased_by_instance(error, origin, erased))?;
        match kind {
            MatchKind::Switch => self.switch(w, &data, origin, tail, rec),
            MatchKind::Refuted => {
                self.scrutinee(w, data.scrutinee, rec)?;
                if w.live {
                    w.end(End::Unreachable, origin)?;
                }
                Ok(Vec::new())
            }
            MatchKind::OneBranch | MatchKind::Alone(_) => {
                let leaves = self.scrutinee(w, data.scrutinee, rec)?;
                if !w.live {
                    return Ok(Vec::new());
                }
                // A record held whole is taken apart where its block lies.
                let ty = self.type_here(data.scrutinee, origin)?;
                let whole = match leaves.is_empty() {
                    true => None,
                    false => self.record_paths(w.leaves, &ty, origin)?,
                };
                let branches = self.cx.store().branches(data.branches).to_vec();
                let chosen = match kind {
                    MatchKind::Alone(ctor) => {
                        branches.iter().find(|branch| branch.ctor == Some(ctor))
                    }
                    _ => branches.first(),
                };
                match (chosen, data.default) {
                    (Some(branch), _) => {
                        let fields = match &whole {
                            Some((id, paths)) => Fields::InBlock(
                                memory::one_of(leaves, origin)?,
                                Block::Record(*id, paths),
                            ),
                            None => Fields::Leaves(leaves),
                        };
                        self.branch(w, &data, branch, fields, origin, tail, rec)
                    }
                    (None, Some(default)) => self.lower(w, default, tail, rec),
                    (None, None) => Err(internal(origin, "a match of one branch with none")),
                }
            }
            MatchKind::OneOf(ctor) => {
                let leaves = self.scrutinee(w, data.scrutinee, rec)?;
                if !w.live {
                    return Ok(Vec::new());
                }
                let branches = self.cx.store().branches(data.branches).to_vec();
                match (
                    branches.iter().find(|branch| branch.ctor == Some(ctor)),
                    data.default,
                ) {
                    (Some(branch), _) => {
                        let Some((block, parts, number)) =
                            self.one_of_block(&data, ctor, leaves, w.leaves, origin)?
                        else {
                            return self.branch(
                                w,
                                &data,
                                branch,
                                Fields::Leaves(Vec::new()),
                                origin,
                                tail,
                                rec,
                            );
                        };
                        let places = parts
                            .ctors
                            .get(number as usize)
                            .ok_or_else(|| internal(origin, "a constructor past its variant"))?;
                        let fields = Fields::InBlock(block, Block::Ctor(places, parts.loose));
                        self.branch(w, &data, branch, fields, origin, tail, rec)
                    }
                    (None, Some(default)) => self.lower(w, default, tail, rec),
                    (None, None) => {
                        Err(internal(origin, "the constructor that fits has no branch"))
                    }
                }
            }
        }
    }

    /// Where the fields of `ctor`, the one constructor a `match` with no tag
    /// to read takes apart, lie: `None` for a value with nothing to read,
    /// and for a value of a type that needs no tag its block, read at the
    /// offsets of that constructor, since no byte tells which one it holds
    /// and the indices do (`lang.md` 1.3 rule 5 and section 5). Gives the
    /// block, what the type holds, and the number of the constructor.
    fn one_of_block(
        &mut self,
        data: &lus_term::term::MatchData,
        ctor: lus_term::ids::CtorId,
        leaves: Vec<ValueId>,
        table: &mut Leaves<'r>,
        origin: Origin,
    ) -> Result<Option<(ValueId, HeldParts, u32)>, LowerError> {
        if leaves.is_empty() {
            return Ok(None);
        }
        let ty = self.type_here(data.scrutinee, origin)?;
        let depth = self.scope.depth();
        let Some(parts) = self.held_parts(table, depth, &ty, origin)? else {
            return Err(internal(
                origin,
                "a value with leaves taken apart with no tag that is not held whole",
            ));
        };
        let Value::TypeCon(type_con, ..) = ty else {
            return Err(internal(origin, "a match on a type that is no inductive"));
        };
        let number = self
            .cx
            .signature()
            .type_con(type_con)
            .and_then(|decl| decl.ctors.iter().position(|one| *one == ctor))
            .ok_or_else(|| internal(origin, "a constructor of another type"))?;
        let block = memory::one_of(leaves, origin)?;
        Ok(Some((block, parts, count(number))))
    }

    /// A `match` on a value closed over the keys of the instance: the key is
    /// closed there, so the `match` compiles to the branch taken, and its
    /// fields stand as their values (`lang.md` 2.15 and 5). Nothing of the
    /// scrutinee is read at runtime.
    fn decided_match(
        &mut self,
        w: &mut Walk<'_, 'r>,
        data: &lus_term::term::MatchData,
        origin: Origin,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let fail = |error| core_error(origin, error);
        let value = self.value_here(data.scrutinee, origin)?;
        let value = force(self.cx, value).map_err(fail)?;
        let branches = self.cx.store().branches(data.branches).to_vec();
        let (branch, fields, types) = match &value {
            Value::Ctor(ctor, args, ..) => {
                let Some(branch) = branches.iter().find(|branch| branch.ctor == Some(*ctor)) else {
                    return match data.default {
                        Some(default) => self.lower(w, default, tail, rec),
                        None => Err(internal(origin, "the constructor taken has no branch")),
                    };
                };
                let decl =
                    *self.cx.signature().ctor(*ctor).ok_or_else(|| {
                        internal(origin, "a constructor the signature does not hold")
                    })?;
                let params = self
                    .cx
                    .signature()
                    .type_con(decl.type_con)
                    .map(|found| self.cx.store().telescope_len(found.own_params) as usize)
                    .ok_or_else(|| internal(origin, "a type the signature does not hold"))?;
                let fields: Vec<Value> = args.iter().skip(params).cloned().collect();
                let binders = self
                    .cx
                    .store()
                    .telescope(decl.own_fields)
                    .map(<[lus_term::term::Binder]>::to_vec)
                    .ok_or_else(|| internal(origin, "a telescope the store does not hold"))?;
                if binders.len() != fields.len() {
                    return Err(internal(origin, "a constructor short of its fields"));
                }
                let mut env =
                    Env::empty().extend(self.cx.region(), args.iter().take(params).cloned());
                let mut types = Vec::with_capacity(binders.len());
                for (binder, field) in binders.iter().zip(fields.iter()) {
                    types.push(eval(self.cx, &env, binder.ty).map_err(fail)?);
                    env = env.push(self.cx.region(), *field);
                }
                (*branch, fields, types)
            }
            Value::Tuple(_, fields) => {
                let Some(branch) = branches.first() else {
                    return Err(internal(origin, "a match on a tuple with no branch"));
                };
                let ty = self.type_here(data.scrutinee, origin)?;
                let Value::TupleTy(closure, _) = ty else {
                    return Err(internal(origin, "a tuple whose type is no tuple type"));
                };
                let fields: Vec<Value> = fields.iter().cloned().collect();
                let types = open_telescope(self.cx, &closure, &fields, 0)
                    .map_err(fail)?
                    .into_iter()
                    .map(|binder| binder.ty)
                    .collect();
                (*branch, fields, types)
            }
            _ => return Err(internal(origin, "a key whose value is no constructor")),
        };
        let len = self.scope.len();
        let names = self.branch_names(&branch, fields.len());
        for ((field, ty), name) in fields.into_iter().zip(types).zip(names) {
            let level = self.scope.define(ty, field, Presence::Erased);
            self.consts.insert(level.0);
            self.origins.insert(level.0, origin);
            match name {
                Some(name) => self.binder_names.insert(level.0, name),
                None => self.binder_names.remove(&level.0),
            };
            w.bind(level, None);
        }
        // The hypotheses after the fields are erased (`lang.md` 2.6).
        let hypotheses = self
            .cx
            .store()
            .telescope(branch.hypotheses)
            .map(<[lus_term::term::Binder]>::to_vec)
            .unwrap_or_default();
        let mut bound = Ok(());
        for hypothesis in &hypotheses {
            match eval(self.cx, self.scope.env(), hypothesis.ty) {
                Ok(ty) => {
                    let level = self.scope.bind(ty, Mark::Erased, Presence::Erased);
                    self.binder_names.insert(level.0, hypothesis.name);
                    w.bind(level, None);
                }
                Err(error) => {
                    bound = Err(fail(error));
                    break;
                }
            }
        }
        let result = bound.and_then(|()| self.lower(w, branch.body, tail, rec));
        for level in len..self.scope.len() {
            self.consts.remove(&count(level));
        }
        self.scope.truncate(len);
        result
    }

    /// The scrutinee of a `match` that is no switch: lowered for its leaves
    /// and what it does, unless it holds nothing to read, a path rooted at an
    /// erased binder, which a runtime `match` takes apart without reading
    /// (`lang.md` 1.3 rule 5).
    fn scrutinee(
        &mut self,
        w: &mut Walk<'_, 'r>,
        term: TermId,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        if erased_scrutinee(self.cx, &self.scope, term) {
            return Ok(Vec::new());
        }
        self.lower(w, term, Tail::No, rec)
    }

    /// One branch taken with no test: its fields bound to the scrutinee's
    /// leaves, in order, then its body.
    #[allow(clippy::too_many_arguments)]
    fn branch(
        &mut self,
        w: &mut Walk<'_, 'r>,
        data: &lus_term::term::MatchData,
        branch: &lus_term::term::BranchData,
        given: Fields<'_>,
        origin: Origin,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        // The value of a key may rule the branch out where the checker could
        // not: it is never taken.
        let Some(entered) = self
            .scope
            .enter_branch(self.cx, self.levels, data, branch)?
        else {
            if w.live {
                w.end(End::Unreachable, origin)?;
            }
            return Ok(Vec::new());
        };
        let fields = entered.fields.clone();
        let names = self.branch_names(branch, fields.len());
        for ((level, _), name) in fields.iter().zip(names) {
            match name {
                Some(name) => self.binder_names.insert(level.0, name),
                None => self.binder_names.remove(&level.0),
            };
        }
        // The hypotheses after the fields are erased (`lang.md` 2.6): they
        // hold no leaves, whatever a level they reuse held before.
        let hypotheses: Vec<Name> = self
            .cx
            .store()
            .telescope(branch.hypotheses)
            .map(|binders| binders.iter().map(|binder| binder.name).collect())
            .unwrap_or_default();
        for (level, name) in entered.hypotheses.iter().zip(hypotheses) {
            self.binder_names.insert(level.0, name);
            w.bind(*level, None);
        }
        let result = self.branch_body(w, &fields, given, branch.body, origin, tail, rec);
        self.scope.leave_branch(self.cx, entered);
        result
    }

    /// The name of each field of a branch: as its pattern names it, or as
    /// its constructor declares it when the pattern gives none.
    fn branch_names(&self, branch: &lus_term::term::BranchData, count: usize) -> Vec<Option<Name>> {
        let written = self.cx.store().names(branch.names);
        let declared: Vec<Name> = branch
            .ctor
            .and_then(|ctor| self.cx.signature().ctor(ctor))
            .and_then(|decl| self.cx.store().telescope(decl.own_fields))
            .map(|binders| binders.iter().map(|binder| binder.name).collect())
            .unwrap_or_default();
        (0..count)
            .map(|place| written.get(place).or_else(|| declared.get(place)).copied())
            .collect()
    }

    /// The body of a branch, its fields bound to what the scrutinee gives.
    /// Fields that lie in a block are read from it only when the body names
    /// them: a field the body does not name is never read at runtime, so
    /// nothing of it is loaded (`lang.md` 5).
    #[allow(clippy::too_many_arguments)]
    fn branch_body(
        &mut self,
        w: &mut Walk<'_, 'r>,
        fields: &[(Lvl, Class)],
        given: Fields<'_>,
        body: TermId,
        origin: Origin,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let sizes = self.field_leaves(w.leaves, fields, origin)?;
        for (level, _) in fields {
            self.origins.insert(level.0, origin);
        }
        let total: usize = sizes.iter().map(Vec::len).sum();
        if total != given.len() {
            return Err(internal(
                origin,
                "a branch whose fields have other leaves than its scrutinee",
            ));
        }
        match given {
            Fields::Leaves(leaves) => {
                let mut rest = leaves.as_slice();
                for ((level, _), tys) in fields.iter().zip(sizes.iter()) {
                    let presence = self.scope.presence(*level).unwrap_or(Presence::Erased);
                    let leaves = split(&mut rest, tys.len(), presence, origin)?;
                    w.bind(*level, leaves);
                }
            }
            Fields::InBlock(base, block) => {
                let named = free_levels(self.cx, body, self.scope.depth())
                    .map_err(|error| core_error(origin, error))?;
                let mut start = 0usize;
                for ((level, _), tys) in fields.iter().zip(sizes.iter()) {
                    let leaves = match self.scope.presence(*level) {
                        Some(Presence::Leaves) if named.contains(level) => Some(
                            memory::read_leaves(w, base, block, start, tys.len(), origin)?,
                        ),
                        Some(Presence::Empty) => Some(Vec::new()),
                        _ => None,
                    };
                    start = start.saturating_add(tys.len());
                    w.bind(*level, leaves);
                }
            }
        }
        self.lower(w, body, tail, rec)
    }

    /// The leaves of each field of the branch the scope is in.
    fn field_leaves(
        &mut self,
        leaves: &mut Leaves<'r>,
        fields: &[(Lvl, Class)],
        origin: Origin,
    ) -> Result<Vec<Vec<Ty>>, LowerError> {
        let depth = self.scope.depth();
        let mut sizes = Vec::with_capacity(fields.len());
        for (level, _) in fields {
            if self.scope.presence(*level) != Some(Presence::Leaves) {
                sizes.push(Vec::new());
                continue;
            }
            sizes.push(self.level_leaves(leaves, *level, depth, origin)?);
        }
        Ok(sizes)
    }

    /// A `match` on a variant: a switch on its tag, one block for each
    /// branch, and the branches meeting in a block unless the `match` is in
    /// tail position.
    fn switch(
        &mut self,
        w: &mut Walk<'_, 'r>,
        data: &lus_term::term::MatchData,
        origin: Origin,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let ty = self.type_here(data.scrutinee, origin)?;
        let depth = self.scope.depth();
        if self.leaves_of(w.leaves, depth, &ty, origin)? == [Ty::Ptr]
            && let Some(parts) = self.held_parts(w.leaves, depth, &ty, origin)?
        {
            return self.held_switch(w, data, &ty, &parts, origin, tail, rec);
        }
        let Arms {
            arms,
            defaults,
            join,
        } = self.arms(w.leaves, data, origin, tail)?;
        let tag = self.lower(w, data.scrutinee, Tail::No, rec)?;
        if !w.live {
            return Ok(Vec::new());
        }
        let exit = match (tail, join) {
            (Tail::To(exit), None) => exit,
            (Tail::No, Some(types)) => w.join(types),
            _ => return Err(internal(origin, "a switch whose value goes nowhere")),
        };
        // The blocks of the arms, made before the switch that reaches them.
        let mut arm_blocks = Vec::with_capacity(arms.len());
        for (_, params) in &arms {
            arm_blocks.push(w.new_block(params, origin)?);
        }
        let mut edges = Vec::with_capacity(defaults.len());
        let mut default_block = None;
        if !defaults.is_empty() {
            let (block, _) = w.new_block(&[], origin)?;
            default_block = Some(block);
            for (_, params) in &defaults {
                let (edge, _) = w.new_block(params, origin)?;
                edges.push(edge);
            }
        }
        let [on] = tag.as_slice() else {
            return Err(internal(origin, "a switch on a value that is not one leaf"));
        };
        let mut table: Vec<(u32, BlockId)> = arms
            .iter()
            .zip(arm_blocks.iter())
            .map(|((number, _), (block, _))| (*number, *block))
            .collect();
        table.extend(
            defaults
                .iter()
                .zip(edges.iter())
                .map(|((number, _), block)| (*number, *block)),
        );
        table.sort_by_key(|(number, _)| *number);
        w.end(
            End::Switch {
                on: *on,
                arms: table,
            },
            origin,
        )?;
        // The edges of the catch-all go straight to it.
        if let Some(to) = default_block {
            for edge in &edges {
                w.resume(*edge, origin)?;
                w.end(
                    End::Jump {
                        to,
                        args: Vec::new(),
                    },
                    origin,
                )?;
            }
        }
        let branches = self.cx.store().branches(data.branches).to_vec();
        if branches.len() != arm_blocks.len() {
            return Err(internal(origin, "a switch with other branches than arms"));
        }
        for (branch, (block, params)) in branches.iter().zip(arm_blocks) {
            w.resume(block, origin)?;
            let given = Fields::Leaves(params);
            self.branch(w, data, branch, given, origin, Tail::To(exit), rec)?;
        }
        if let Some(block) = default_block {
            let default = data
                .default
                .ok_or_else(|| internal(origin, "a switch with no catch-all to go to"))?;
            w.resume(block, origin)?;
            self.lower(w, default, Tail::To(exit), rec)?;
        }
        match tail {
            Tail::No => w.after_join(exit, origin),
            Tail::To(_) => {
                w.live = false;
                w.block = None;
                Ok(Vec::new())
            }
        }
    }

    /// A `match` on a type held whole in memory: a switch on the tag loaded
    /// from the start of its block, and in each branch the fields read from
    /// the block (`lang.md` 5).
    #[allow(clippy::too_many_arguments)]
    fn held_switch(
        &mut self,
        w: &mut Walk<'_, 'r>,
        data: &lus_term::term::MatchData,
        ty: &Value<'r>,
        parts: &HeldParts,
        origin: Origin,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let Value::TypeCon(type_con, ..) = ty else {
            return Err(internal(origin, "a switch on a type that is no inductive"));
        };
        let ctors = self
            .cx
            .signature()
            .type_con(*type_con)
            .map(|decl| decl.ctors.clone())
            .ok_or_else(|| internal(origin, "a type the signature does not hold"))?;
        let branches = self.cx.store().branches(data.branches).to_vec();
        let mut numbers = Vec::with_capacity(branches.len());
        for branch in &branches {
            let ctor = branch
                .ctor
                .ok_or_else(|| internal(origin, "a switch with a branch of a tuple"))?;
            let number = ctors
                .iter()
                .position(|one| *one == ctor)
                .ok_or_else(|| internal(origin, "a branch of a constructor of another type"))?;
            numbers.push(count(number));
        }
        let depth = self.scope.depth();
        let join = if tail == Tail::No {
            let scrutinee = self.value_here(data.scrutinee, origin)?;
            let env = self.scope.env().push(self.cx.region(), scrutinee);
            let motive =
                eval(self.cx, &env, data.motive).map_err(|error| core_error(origin, error))?;
            Some(self.leaves_of(w.leaves, depth, &motive, origin)?)
        } else {
            None
        };
        let scrutinee = self.lower(w, data.scrutinee, Tail::No, rec)?;
        if !w.live {
            return Ok(Vec::new());
        }
        let block = memory::one_of(scrutinee, origin)?;
        let exit = match (tail, join) {
            (Tail::To(exit), None) => exit,
            (Tail::No, Some(types)) => w.join(types),
            _ => return Err(internal(origin, "a switch whose value goes nowhere")),
        };
        let mut arm_blocks = Vec::with_capacity(numbers.len());
        for _ in &numbers {
            arm_blocks.push(w.new_block(&[], origin)?.0);
        }
        let mut table: Vec<(u32, BlockId)> =
            numbers.iter().copied().zip(arm_blocks.clone()).collect();
        let mut default_block = None;
        if data.default.is_some() {
            let (block, _) = w.new_block(&[], origin)?;
            default_block = Some(block);
            for number in 0..count(ctors.len()) {
                if !numbers.contains(&number) {
                    table.push((number, block));
                }
            }
        }
        table.sort_by_key(|(number, _)| *number);
        if let Some(niche) = parts.niche {
            self.niche_switch(w, block, niche, &table, origin)?;
        } else {
            // A type with no tag is never switched on: its `match` is one of
            // the constructor its indices leave (`lang.md` 1.3 rule 5).
            let tag = parts
                .tag
                .ok_or_else(|| internal(origin, "a switch on a type that needs no tag"))?;
            let on = memory::one_of(
                w.one(
                    Op::Load {
                        from: block,
                        ty: Ty::Variant(tag),
                        volatile: false,
                        unaligned: parts.loose,
                    },
                    origin,
                )?,
                origin,
            )?;
            w.end(End::Switch { on, arms: table }, origin)?;
        }
        for ((branch, arm), number) in branches.iter().zip(arm_blocks).zip(numbers) {
            w.resume(arm, origin)?;
            let places = parts
                .ctors
                .get(number as usize)
                .ok_or_else(|| internal(origin, "a constructor past its variant"))?;
            let given = Fields::InBlock(block, Block::Ctor(places, parts.loose));
            self.branch(w, data, branch, given, origin, Tail::To(exit), rec)?;
        }
        if let Some(arm) = default_block {
            let default = data
                .default
                .ok_or_else(|| internal(origin, "a switch with no catch-all to go to"))?;
            w.resume(arm, origin)?;
            self.lower(w, default, Tail::To(exit), rec)?;
        }
        match tail {
            Tail::No => w.after_join(exit, origin),
            Tail::To(_) => {
                w.live = false;
                w.block = None;
                Ok(Vec::new())
            }
        }
    }

    /// A `match` on an address (`lang.md` 2.6 and 5). Its scrutinee, the
    /// value in the cell, is erased and never lowered: the address is. A
    /// type with a tag is a load of the tag from the cell and a jump; a type
    /// of one constructor, one laid out as the one it builds and one with no
    /// tag have nothing to read, and the `match` is the branch that fits. No
    /// branch binds a leaf, since its fields are reached by their addresses
    /// in its body, so no field is read here.
    fn place_match(
        &mut self,
        w: &mut Walk<'_, 'r>,
        data: &lus_term::term::MatchData,
        place: InPlace,
        origin: Origin,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let kind = match_kind(self.cx, self.levels, &mut self.scope, data)
            .map_err(|error| self.erased_at_instance(error, origin))?;
        if kind == MatchKind::Switch {
            return self.place_switch(w, data, place, origin, tail, rec);
        }
        // The address is lowered for what it does, as the scrutinee of a
        // `match` with no tag to read is.
        self.lower(w, place.at, Tail::No, rec)?;
        if !w.live {
            return Ok(Vec::new());
        }
        let branches = self.cx.store().branches(data.branches).to_vec();
        let chosen = match kind {
            MatchKind::Refuted => {
                w.end(End::Unreachable, origin)?;
                return Ok(Vec::new());
            }
            MatchKind::Alone(ctor) | MatchKind::OneOf(ctor) => {
                branches.iter().find(|branch| branch.ctor == Some(ctor))
            }
            MatchKind::OneBranch | MatchKind::Switch => branches.first(),
        };
        match (chosen, data.default) {
            (Some(branch), _) => {
                let given = Fields::Leaves(Vec::new());
                self.branch(w, data, branch, given, origin, tail, rec)
            }
            (None, Some(default)) => self.lower(w, default, tail, rec),
            (None, None) => Err(internal(origin, "a match on an address with no branch")),
        }
    }

    /// A `match` on an address of a type with a tag: one load of the word
    /// at the start of the cell, the tag, or the one address of a niche,
    /// null for the constructor that holds nothing, then a switch on it
    /// (`lang.md` 2.6 and 5). The load is that of the variant of the tag
    /// alone ([`Leaves::tag_variant`]), so no field of the cell is read.
    fn place_switch(
        &mut self,
        w: &mut Walk<'_, 'r>,
        data: &lus_term::term::MatchData,
        place: InPlace,
        origin: Origin,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let ty = self.type_here(data.scrutinee, origin)?;
        let Value::TypeCon(type_con, ..) = &ty else {
            return Err(internal(origin, "a switch on a type that is no inductive"));
        };
        let type_con = *type_con;
        let depth = self.scope.depth();
        let cell = self.close_erased(depth, &ty, origin)?;
        let Lay::Leaf(Ty::Variant(variant)) = self.lay_here(w.leaves, depth, &cell, origin)? else {
            return Err(internal(origin, "a switch on a cell that holds no variant"));
        };
        let tag = w
            .leaves
            .tag_variant(variant)
            .map_err(|error| self.leaf_error(error, origin, depth, &cell))?
            .ok_or_else(|| internal(origin, "a switch on a cell of a type with no tag"))?;
        let def = w
            .leaves
            .builder()
            .program()
            .variant(tag)
            .cloned()
            .ok_or_else(|| internal(origin, "a variant the program does not hold"))?;
        // A type of the niche shape is told by its niche, not by a tag
        // (`lang.md` 5). A niche in registers, the one address, is loaded as
        // it is.
        let lookup = |_: Lvl| None;
        let locals = lus_core::class::Locals::Lookup(depth, &lookup);
        let niche = match lus_core::layout::laid(self.cx, locals, &cell)
            .map_err(|error| core_error(origin, error))?
        {
            Some(lus_core::layout::Laid::Niche(records, held, free, _, _))
                if def.niche().is_none() =>
            {
                Some(
                    memory::NicheAt::of_free(records.len(), held, &free)
                        .ok_or_else(|| internal(origin, "a niche past a word"))?,
                )
            }
            _ => None,
        };
        // What the arm of each constructor takes: nothing, but the one
        // address of a niche, which no branch binds.
        let params_of = |number: u32| {
            def.ctors
                .get(number as usize)
                .map(|ctor| ctor.fields.clone())
                .ok_or_else(|| internal(origin, "a constructor past its variant"))
        };
        let ctors = self
            .cx
            .signature()
            .type_con(type_con)
            .map(|decl| decl.ctors.clone())
            .ok_or_else(|| internal(origin, "a type the signature does not hold"))?;
        let branches = self.cx.store().branches(data.branches).to_vec();
        let mut numbers = Vec::with_capacity(branches.len());
        for branch in &branches {
            let ctor = branch
                .ctor
                .ok_or_else(|| internal(origin, "a switch with a branch of a tuple"))?;
            let number = ctors
                .iter()
                .position(|one| *one == ctor)
                .ok_or_else(|| internal(origin, "a branch of a constructor of another type"))?;
            numbers.push(count(number));
        }
        let join = if tail == Tail::No {
            let scrutinee = self.value_here(data.scrutinee, origin)?;
            let env = self.scope.env().push(self.cx.region(), scrutinee);
            let motive =
                eval(self.cx, &env, data.motive).map_err(|error| core_error(origin, error))?;
            Some(self.leaves_of(w.leaves, depth, &motive, origin)?)
        } else {
            None
        };
        let at = self.lower(w, place.at, Tail::No, rec)?;
        if !w.live {
            return Ok(Vec::new());
        }
        let at = memory::one_of(at, origin)?;
        let exit = match (tail, join) {
            (Tail::To(exit), None) => exit,
            (Tail::No, Some(types)) => w.join(types),
            _ => return Err(internal(origin, "a switch whose value goes nowhere")),
        };
        let mut arm_blocks = Vec::with_capacity(numbers.len());
        for number in &numbers {
            arm_blocks.push(w.new_block(&params_of(*number)?, origin)?.0);
        }
        let mut table: Vec<(u32, BlockId)> =
            numbers.iter().copied().zip(arm_blocks.clone()).collect();
        // The constructors with no branch of their own go to the catch-all,
        // each through an edge that drops what its arm takes.
        let mut default_block = None;
        let mut edges = Vec::new();
        if data.default.is_some() {
            let (block, _) = w.new_block(&[], origin)?;
            default_block = Some(block);
            for number in 0..count(ctors.len()) {
                if numbers.contains(&number) {
                    continue;
                }
                let params = params_of(number)?;
                if params.is_empty() {
                    table.push((number, block));
                } else {
                    let (edge, _) = w.new_block(&params, origin)?;
                    edges.push(edge);
                    table.push((number, edge));
                }
            }
        }
        table.sort_by_key(|(number, _)| *number);
        match niche {
            Some(niche) => self.niche_switch(w, at, niche, &table, origin)?,
            None => {
                // The cell is at the alignment of its type, which puts the
                // tag at its start at the alignment of the tag.
                let on = memory::one_of(
                    w.one(
                        Op::Load {
                            from: at,
                            ty: Ty::Variant(tag),
                            volatile: false,
                            unaligned: false,
                        },
                        origin,
                    )?,
                    origin,
                )?;
                w.end(End::Switch { on, arms: table }, origin)?;
            }
        }
        if let Some(to) = default_block {
            for edge in &edges {
                w.resume(*edge, origin)?;
                w.end(
                    End::Jump {
                        to,
                        args: Vec::new(),
                    },
                    origin,
                )?;
            }
        }
        for (branch, arm) in branches.iter().zip(arm_blocks) {
            w.resume(arm, origin)?;
            let given = Fields::Leaves(Vec::new());
            self.branch(w, data, branch, given, origin, Tail::To(exit), rec)?;
        }
        if let Some(arm) = default_block {
            let default = data
                .default
                .ok_or_else(|| internal(origin, "a switch with no catch-all to go to"))?;
            w.resume(arm, origin)?;
            self.lower(w, default, Tail::To(exit), rec)?;
        }
        match tail {
            Tail::No => w.after_join(exit, origin),
            Tail::To(_) => {
                w.live = false;
                w.block = None;
                Ok(Vec::new())
            }
        }
    }

    /// The jump on the niche of a cell of the niche shape at `at` (`lang.md`
    /// 5): one load of the scalar of the niche, then a test of each value
    /// taken, in the order of the constructors, to the arm in `table` of the
    /// constructor whose value it is; any other value goes to the one held.
    /// No other byte of the cell is read. `niche` is the number of
    /// constructors, the one held and the niche.
    fn niche_switch(
        &mut self,
        w: &mut Walk<'_, 'r>,
        at: ValueId,
        niche: memory::NicheAt,
        table: &[(u32, BlockId)],
        origin: Origin,
    ) -> Result<(), LowerError> {
        let arm_of = |number: usize| {
            table
                .iter()
                .find(|(found, _)| *found as usize == number)
                .map(|(_, block)| *block)
                .ok_or_else(|| internal(origin, "a constructor with no arm"))
        };
        let place = match niche.at {
            0 => at,
            by => memory::at_byte(w, at, by, origin)?,
        };
        let ty = niche.ty();
        // The niche may sit inside a field at alignment 1.
        let value = memory::one_of(
            w.one(
                Op::Load {
                    from: place,
                    ty,
                    volatile: false,
                    unaligned: true,
                },
                origin,
            )?,
            origin,
        )?;
        let (value, ty) = match ty {
            Ty::Ptr => (
                memory::one_of(w.one(Op::Address { of: value }, origin)?, origin)?,
                Ty::I64,
            ),
            ty => (value, ty),
        };
        let dec = w
            .leaves
            .niche_test()
            .map_err(|_| internal(origin, "a niche with no test to read it"))?;
        for number in 0..niche.count {
            let Some(bits) = niche.taken(number) else {
                continue;
            };
            let b = memory::one_of(w.one(Op::Const { ty, bits }, origin)?, origin)?;
            let test = memory::one_of(
                w.one(
                    Op::IntCompare {
                        op: crate::rir::Compare::Equal,
                        ty,
                        a: value,
                        b,
                        dec,
                    },
                    origin,
                )?,
                origin,
            )?;
            let (next, _) = w.new_block(&[], origin)?;
            w.end(
                End::Switch {
                    on: test,
                    arms: vec![(0, arm_of(number)?), (1, next)],
                },
                origin,
            )?;
            w.resume(next, origin)?;
        }
        w.end(
            End::Jump {
                to: arm_of(niche.held)?,
                args: Vec::new(),
            },
            origin,
        )
    }

    /// The arms of a switch: each branch's constructor and the leaves it
    /// takes, the constructors that go to the catch-all, and the leaves of
    /// the result when the branches meet in a block.
    fn arms(
        &mut self,
        leaves: &mut Leaves<'r>,
        data: &lus_term::term::MatchData,
        origin: Origin,
        tail: Tail,
    ) -> Result<Arms, LowerError> {
        let ty = self.type_here(data.scrutinee, origin)?;
        let depth = self.scope.depth();
        let motive = if tail == Tail::No {
            let scrutinee = self.value_here(data.scrutinee, origin)?;
            let env = self.scope.env().push(self.cx.region(), scrutinee);
            Some(eval(self.cx, &env, data.motive).map_err(|error| core_error(origin, error))?)
        } else {
            None
        };
        let tys = self.leaves_of(leaves, depth, &ty, origin)?;
        let [Ty::Variant(variant)] = tys.as_slice() else {
            return Err(internal(origin, "a switch on a type that is no variant"));
        };
        let Value::TypeCon(type_con, ..) = ty else {
            return Err(internal(origin, "a switch on a type that is no inductive"));
        };
        let ctors = self
            .cx
            .signature()
            .type_con(type_con)
            .map(|decl| decl.ctors.clone())
            .ok_or_else(|| internal(origin, "a type the signature does not hold"))?;
        let def = leaves
            .builder()
            .program()
            .variant(*variant)
            .cloned()
            .ok_or_else(|| internal(origin, "a variant the program does not hold"))?;
        let fields_of = |number: u32| {
            def.ctors
                .get(number as usize)
                .map(|ctor| ctor.fields.clone())
                .ok_or_else(|| internal(origin, "a constructor past its variant"))
        };
        let branches = self.cx.store().branches(data.branches).to_vec();
        let mut arms = Vec::with_capacity(branches.len());
        let mut taken = Vec::with_capacity(branches.len());
        for branch in &branches {
            let ctor = branch
                .ctor
                .ok_or_else(|| internal(origin, "a switch with a branch of a tuple"))?;
            let number = ctors
                .iter()
                .position(|one| *one == ctor)
                .ok_or_else(|| internal(origin, "a branch of a constructor of another type"))?;
            let number = count(number);
            taken.push(number);
            arms.push((number, fields_of(number)?));
        }
        let mut defaults = Vec::new();
        if data.default.is_some() {
            for number in 0..count(ctors.len()) {
                if !taken.contains(&number) {
                    defaults.push((number, fields_of(number)?));
                }
            }
        }
        let join = match motive {
            Some(motive) => Some(self.leaves_of(leaves, depth, &motive, origin)?),
            None => None,
        };
        Ok(Arms {
            arms,
            defaults,
            join,
        })
    }

    /// A `Fix`: a `loop` is a header block and jumps to it; a local function
    /// is a function of its own, called directly or taken as a value.
    fn fix(
        &mut self,
        w: &mut Walk<'_, 'r>,
        term: TermId,
        id: FixId,
        args: Option<Range<TermId>>,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let origin = self.origin(term);
        let data = self
            .cx
            .store()
            .fix_data(id)
            .ok_or_else(|| internal(origin, "a local function the store does not hold"))?;
        match (data.kind, args) {
            (FixKind::Loop, Some(args)) => self.lower_loop(w, id, args, origin, tail, rec),
            // A loop with no state is the `Fix` itself, with no call around it.
            (FixKind::Loop, None) => self.lower_loop(w, id, Range::empty(), origin, tail, rec),
            (FixKind::Function, None) => {
                let leaves = self.closure_value(w, term, rec)?;
                self.finish_value(w, tail, leaves, origin)
            }
            (FixKind::Function, Some(args)) => {
                let Closed {
                    func, owned, outs, ..
                } = self.build_closed(w, term, rec)?;
                let presences = self.fix_presences(id, origin)?;
                let lowered = self.lower_args(w, args, &presences, origin, rec)?;
                if !w.live {
                    return Ok(Vec::new());
                }
                let mut flat: Vec<ValueId> = Vec::new();
                for (place, leaves) in lowered.iter().enumerate() {
                    let mine = owned.get(place).map_or(&[][..], Vec::as_slice);
                    flat.extend(self.owned_slots(w, leaves, mine, origin)?);
                }
                let passed = self.out_slots(w, &outs, false, origin)?;
                flat.extend(passed.iter().map(|(_, address)| *address));
                let leaves = w.op(Op::Call { func, args: flat }, origin)?;
                let leaves = with(&leaves, &passed);
                self.finish_value(w, tail, leaves, origin)
            }
        }
    }

    /// What each binder of a local function is at runtime, where it is
    /// written.
    fn fix_presences(&mut self, id: FixId, origin: Origin) -> Result<Vec<Presence>, LowerError> {
        let data = self
            .cx
            .store()
            .fix_data(id)
            .ok_or_else(|| internal(origin, "a local function the store does not hold"))?;
        let env = *self.scope.env();
        let binders = self.open_binders(data.telescope, &env, origin)?;
        Ok(binders
            .into_iter()
            .map(|(_, _, presence)| presence)
            .collect())
    }

    /// A `loop`, compiled in place (`lang.md` 5): the states that exist are
    /// the parameters of a header block, a call of its name is a jump there,
    /// and a value in tail position leaves the loop.
    fn lower_loop(
        &mut self,
        w: &mut Walk<'_, 'r>,
        id: FixId,
        args: Range<TermId>,
        origin: Origin,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let data = self
            .cx
            .store()
            .fix_data(id)
            .ok_or_else(|| internal(origin, "a loop the store does not hold"))?;
        let env = *self.scope.env();
        let binders = self.open_binders(data.telescope, &env, origin)?;
        let presences: Vec<Presence> = binders.iter().map(|(_, _, presence)| *presence).collect();
        let depth = self.scope.depth();
        let above = Lvl(depth.0.saturating_add(count(binders.len())));
        let result = if tail == Tail::No {
            let terms = self.cx.store().terms(args).to_vec();
            let values = self.values_here(&terms, origin)?;
            let result = eval(self.cx, &env.extend(self.cx.region(), values), data.result)
                .map_err(|error| core_error(origin, error))?;
            Some(result)
        } else {
            None
        };
        let mut states = Vec::with_capacity(binders.len());
        // The held arrays of the states, by their place among the leaves of
        // all of them.
        let mut held: Outs = Vec::new();
        for (ty, _, presence) in &binders {
            let before: usize = states.iter().map(Vec::len).sum();
            if *presence == Presence::Leaves {
                let found = self.outs_of(w.leaves, above, ty, origin)?;
                held.extend(found.into_iter().map(|(place, lay)| (before + place, lay)));
            }
            states.push(if *presence == Presence::Leaves {
                self.leaves_of(w.leaves, above, ty, origin)?
            } else {
                Vec::new()
            });
        }
        let join = match result {
            Some(result) => Some(self.leaves_of(w.leaves, depth, &result, origin)?),
            None => None,
        };
        let first = self.lower_args(w, args, &presences, origin, rec)?;
        if !w.live {
            return Ok(Vec::new());
        }
        let sizes: Vec<usize> = states.iter().map(Vec::len).collect();
        check_sizes(first.iter().map(Vec::len), &sizes, origin)?;
        let exit = match (tail, join) {
            (Tail::To(exit), None) => exit,
            (Tail::No, Some(types)) => w.join(types),
            _ => return Err(internal(origin, "a loop whose value goes nowhere")),
        };
        // Each held array of a state is in one slot of the frame for the
        // whole loop, which every jump to the top writes the next value
        // into: the slots of the body are made again by each turn
        // (`lang.md` 5).
        let mut slots: Vec<(usize, ValueId, Lay)> = Vec::with_capacity(held.len());
        for (place, lay) in &held {
            let slot = w.one(Op::Slot(lay.clone()), origin)?;
            slots.push((*place, memory::one_of(slot, origin)?, lay.clone()));
        }
        let flat: Vec<Ty> = without(&states.iter().flatten().copied().collect::<Vec<_>>(), &held);
        let first: Vec<ValueId> = first.into_iter().flatten().collect();
        let args = self.write_states(w, &first, &slots, origin)?;
        let (header, values) = w.new_block(&flat, origin)?;
        w.end(End::Jump { to: header, args }, origin)?;
        w.resume(header, origin)?;
        let at_slots: Vec<(usize, ValueId)> = slots
            .iter()
            .map(|(place, slot, _)| (*place, *slot))
            .collect();
        let values = with(&values, &at_slots);
        let len = self.scope.len();
        let names = self.telescope_names(data.telescope, origin)?;
        let mut rest = values.as_slice();
        for (place, ((ty, mark, presence), tys)) in binders.iter().zip(states.iter()).enumerate() {
            let level = self.scope.bind(*ty, *mark, *presence);
            self.origins.insert(level.0, origin);
            if let Some(name) = names.get(place) {
                self.binder_names.insert(level.0, *name);
            }
            let leaves = split(&mut rest, tys.len(), *presence, origin)?;
            w.bind(level, leaves);
        }
        let self_ty = self.fix_type(id, origin)?;
        let level = self.scope.bind(self_ty, Mark::Many, Presence::Erased);
        self.binder_names.insert(level.0, data.name);
        w.selves.push((
            level,
            SelfCall::Loop {
                header,
                presences,
                sizes,
                slots,
            },
        ));
        let body = self.lower(w, data.body, Tail::To(exit), rec);
        w.selves.pop();
        self.scope.truncate(len);
        body?;
        match tail {
            Tail::No => w.after_join(exit, origin),
            Tail::To(_) => {
                w.live = false;
                w.block = None;
                Ok(Vec::new())
            }
        }
    }

    // ---- helpers -------------------------------------------------------------------

    /// The binders of a telescope written in `env`, opened over the levels
    /// they take next in the scope, each with what it is at runtime by the
    /// class of its type, asked above them all: the parameters of a lambda or
    /// a local function, and the states of a loop (`lang.md` 2.14).
    fn open_binders(
        &mut self,
        telescope: lus_term::ids::TelescopeId,
        env: &Env<'r>,
        origin: Origin,
    ) -> Result<Vec<(Value<'r>, Mark, Presence)>, LowerError> {
        let binders = self
            .cx
            .store()
            .telescope(telescope)
            .ok_or_else(|| internal(origin, "a telescope the store does not hold"))?
            .to_vec();
        let depth = self.scope.depth();
        let mut env = *env;
        let mut types = Vec::with_capacity(binders.len());
        for (place, binder) in binders.iter().enumerate() {
            let ty = eval(self.cx, &env, binder.ty).map_err(|error| core_error(origin, error))?;
            let ty = force(self.cx, ty).map_err(|error| core_error(origin, error))?;
            types.push(ty);
            env = env.push(
                self.cx.region(),
                Value::var(Lvl(depth.0.saturating_add(count(place)))),
            );
        }
        let mut out = Vec::with_capacity(binders.len());
        for (binder, ty) in binders.iter().zip(types.iter()) {
            // The class is asked above every binder, so the variables of the
            // later ones are read as the types they have.
            let (class, found) = presence(
                self.cx,
                self.levels,
                self.scope.locals(),
                &types,
                binder.written,
                ty,
            )?;
            out.push((*ty, mark_of(class), found));
        }
        Ok(out)
    }

    /// The function type of a local function, in the scope where it is
    /// written: what its name has in its own body.
    fn fix_type(&mut self, id: FixId, origin: Origin) -> Result<Value<'r>, LowerError> {
        let term = match self.self_types.get(&id) {
            Some(term) => *term,
            None => {
                let data =
                    self.cx.store().fix_data(id).ok_or_else(|| {
                        internal(origin, "a local function the store does not hold")
                    })?;
                let term = self.cx.store_mut().add(
                    Term::Pi(data.telescope, data.result, PiClass::Computed),
                    Origin::CHECKER,
                );
                self.self_types.insert(id, term);
                term
            }
        };
        let value = self.value_here(term, origin)?;
        force(self.cx, value).map_err(|error| core_error(origin, error))
    }

    /// The leaves of the variable at a level: those of its type.
    fn level_leaves(
        &mut self,
        leaves: &mut Leaves<'r>,
        level: Lvl,
        depth: Lvl,
        origin: Origin,
    ) -> Result<Vec<Ty>, LowerError> {
        let ty = self
            .scope
            .locals()
            .ty(level)
            .cloned()
            .ok_or_else(|| internal(origin, "a variable past its scope"))?;
        self.leaves_of(leaves, depth, &ty, origin)
    }

    /// The leaves of a type standing in the scope and then under variables
    /// up to `depth`, each variable of class `ghost` of the scope read as the
    /// closed type of that class (`types.rs`).
    fn leaves_of(
        &mut self,
        leaves: &mut Leaves<'r>,
        depth: Lvl,
        ty: &Value<'r>,
        origin: Origin,
    ) -> Result<Vec<Ty>, LowerError> {
        let ty = self.close_erased(depth, ty, origin)?;
        self.leaves_raw(leaves, depth, &ty, origin)
    }

    /// A type of the scope with each of its variables of class `ghost` replaced
    /// by the closed type of that class, which is what a layout reads.
    fn close_erased(
        &mut self,
        depth: Lvl,
        ty: &Value<'r>,
        origin: Origin,
    ) -> Result<Value<'r>, LowerError> {
        self.instances
            .keys_mut()
            .close_erased(self.cx, self.levels, self.scope.locals(), depth, ty)
            .map_err(|error| core_error(origin, error))
    }

    /// The leaves of a type standing under `depth` variables, as it is: one
    /// of a scope other than the walk's.
    fn leaves_raw(
        &mut self,
        leaves: &mut Leaves<'r>,
        depth: Lvl,
        ty: &Value<'r>,
        origin: Origin,
    ) -> Result<Vec<Ty>, LowerError> {
        leaves
            .leaves_of(self.cx, self.levels, self.names, depth, ty)
            .map_err(|error| self.leaf_error(error, origin, depth, ty))
    }

    /// The leaves of a value of a type standing under `depth` variables, as
    /// it is, that are the address of an array held in memory, each with the
    /// layout of the array (`lang.md` 5).
    fn outs_raw(
        &mut self,
        leaves: &mut Leaves<'r>,
        depth: Lvl,
        ty: &Value<'r>,
        origin: Origin,
    ) -> Result<Outs, LowerError> {
        let held = self.held_raw(leaves, depth, ty, origin)?;
        if !held.contains(&true) {
            return Ok(Vec::new());
        }
        let lay = self.lay_here(leaves, depth, ty, origin)?;
        let paths = memory::leaf_paths(leaves, &lay, origin)?;
        if paths.len() != held.len() {
            return Err(internal(
                origin,
                "a value with other leaves than its cell holds",
            ));
        }
        Ok(paths
            .iter()
            .enumerate()
            .filter_map(|(place, (path, _))| Some((place, memory::held_at(path)?.clone())))
            .collect())
    }

    /// The same of a type of the scope, under variables up to `depth`.
    fn outs_of(
        &mut self,
        leaves: &mut Leaves<'r>,
        depth: Lvl,
        ty: &Value<'r>,
        origin: Origin,
    ) -> Result<Outs, LowerError> {
        let ty = self.close_erased(depth, ty, origin)?;
        self.outs_raw(leaves, depth, &ty, origin)
    }

    /// Binds the slots the caller passed for the held arrays of the result,
    /// the last parameters of the entry, and declares `memcpy`, which
    /// writes them.
    fn take_outs(
        &mut self,
        w: &mut Walk<'_, 'r>,
        outs: &Outs,
        values: &[ValueId],
        origin: Origin,
    ) -> Result<(), LowerError> {
        if outs.len() != values.len() {
            return Err(internal(
                origin,
                "a function given other slots than its result holds",
            ));
        }
        w.outs = outs
            .iter()
            .zip(values)
            .map(|((place, lay), address)| (*place, *address, lay.clone()))
            .collect();
        if !outs.is_empty() {
            self.ready_memcpy(w, origin)?;
        }
        Ok(())
    }

    /// The leaves of an argument of an ordinary call, with each held array
    /// that the binder takes in a slot the caller owns copied into a new
    /// slot of this frame: the callee may write that slot (`lang.md` 5).
    fn owned_slots(
        &mut self,
        w: &mut Walk<'_, 'r>,
        leaves: &[ValueId],
        slots: &[(usize, Lay)],
        origin: Origin,
    ) -> Result<Vec<ValueId>, LowerError> {
        let mut out = leaves.to_vec();
        for (leaf, lay) in slots {
            let value = *out
                .get(*leaf)
                .ok_or_else(|| internal(origin, "a held array past the leaves of its binder"))?;
            let slot = memory::one_of(w.one(Op::Slot(lay.clone()), origin)?, origin)?;
            self.ready_memcpy(w, origin)?;
            memory::copy_held(w, slot, value, lay, origin)?;
            if let Some(at) = out.get_mut(*leaf) {
                *at = slot;
            }
        }
        Ok(out)
    }

    /// The leaves of a jump to the top of a loop, with the held arrays of
    /// the states written into their slots and left out.
    fn write_states(
        &mut self,
        w: &mut Walk<'_, 'r>,
        flat: &[ValueId],
        slots: &[(usize, ValueId, Lay)],
        origin: Origin,
    ) -> Result<Vec<ValueId>, LowerError> {
        let mut writes = Vec::with_capacity(slots.len());
        for (place, slot, lay) in slots {
            let value = *flat
                .get(*place)
                .ok_or_else(|| internal(origin, "a held array past the leaves of the states"))?;
            writes.push((*slot, value, lay.clone()));
        }
        self.write_in_place(w, writes, origin)?;
        let taken: Outs = slots
            .iter()
            .map(|(place, _, lay)| (*place, lay.clone()))
            .collect();
        Ok(without(flat, &taken))
    }

    /// Declares `memcpy` for the function.
    fn ready_memcpy(&mut self, w: &mut Walk<'_, 'r>, origin: Origin) -> Result<(), LowerError> {
        if w.copy.is_none() {
            w.copy = Some(self.externs.memcpy(w.leaves, origin, self.current)?);
        }
        Ok(())
    }

    /// The slot of each held array of a callee's result, by its place among
    /// the leaves the callee returns: a new slot of this frame, or in a
    /// tail call the slot this function was given for the same place.
    fn out_slots(
        &mut self,
        w: &mut Walk<'_, 'r>,
        outs: &Outs,
        tail_call: bool,
        origin: Origin,
    ) -> Result<Vec<(usize, ValueId)>, LowerError> {
        let mut passed = Vec::with_capacity(outs.len());
        for (place, lay) in outs {
            let address = if tail_call {
                w.outs
                    .iter()
                    .find(|(ours, _, held)| ours == place && held == lay)
                    .map(|(_, address, _)| *address)
                    .ok_or_else(|| internal(origin, "a tail call whose result has other slots"))?
            } else {
                let slot = w.one(Op::Slot(lay.clone()), origin)?;
                memory::one_of(slot, origin)?
            };
            passed.push((*place, address));
        }
        Ok(passed)
    }

    /// Which leaves of a type standing under `depth` variables, as it is, are
    /// the address of an array held in memory (`lang.md` 5).
    fn held_raw(
        &mut self,
        leaves: &mut Leaves<'r>,
        depth: Lvl,
        ty: &Value<'r>,
        origin: Origin,
    ) -> Result<Vec<bool>, LowerError> {
        leaves
            .held_leaves(self.cx, self.levels, self.names, depth, ty)
            .map_err(|error| self.leaf_error(error, origin, depth, ty))
    }

    /// Whether a value of a type of the scope, under variables up to
    /// `depth`, holds an array held in memory (`lang.md` 5).
    fn holds_held(
        &mut self,
        leaves: &mut Leaves<'r>,
        depth: Lvl,
        ty: &Value<'r>,
        origin: Origin,
    ) -> Result<bool, LowerError> {
        let ty = self.close_erased(depth, ty, origin)?;
        Ok(self.held_raw(leaves, depth, &ty, origin)?.contains(&true))
    }

    /// The error of the table of leaves about a type: LUS6002 when the type
    /// has no layout, LUS9002 at the limit, and a defect otherwise.
    fn leaf_error(
        &mut self,
        error: LeafError,
        origin: Origin,
        depth: Lvl,
        ty: &Value<'r>,
    ) -> LowerError {
        match error {
            LeafError::NoLayout(why) => {
                let scope = self.scope_names(depth);
                no_layout(self.cx, self.names, (depth, &scope), origin, ty, why)
            }
            LeafError::TooDeep => LowerError::TooDeep { origin },
            // An array or a record past the leaves a value lists is held in
            // memory (`lang.md` 5), so no value lists more.
            LeafError::TooMany => internal(
                origin,
                "a value of more leaves than a value lists that is not held in memory",
            ),
            LeafError::Core(_) => internal(origin, "the core refused a type the lowering asked"),
            LeafError::Build(_) => internal(origin, "the runtime IR refused the layout of a type"),
            LeafError::Internal(what) => internal(origin, what),
        }
    }

    /// The names of the variables of the scope up to `depth`, outermost
    /// first, for printing a type of it. The placeholder of the keys and a
    /// variable bound with no name are written `_`.
    fn scope_names(&self, depth: Lvl) -> Vec<Name> {
        by_level(&self.binder_names, depth)
    }

    /// The type of a term in the scope, forced.
    fn type_here(&mut self, term: TermId, origin: Origin) -> Result<Value<'r>, LowerError> {
        let mut locals = self.scope.locals().clone();
        let ty = type_of_at(self.cx, self.levels, &mut locals, term, 0)
            .map_err(|error| core_error(origin, error))?;
        force(self.cx, ty).map_err(|error| core_error(origin, error))
    }

    /// The value of a term in the scope.
    fn value_here(&self, term: TermId, origin: Origin) -> Result<Value<'r>, LowerError> {
        eval(self.cx, self.scope.env(), term).map_err(|error| core_error(origin, error))
    }

    fn values_here(&self, terms: &[TermId], origin: Origin) -> Result<Vec<Value<'r>>, LowerError> {
        terms
            .iter()
            .map(|term| self.value_here(*term, origin))
            .collect()
    }

    fn eval_closed(&self, term: TermId, origin: Origin) -> Result<Value<'r>, LowerError> {
        let value =
            eval(self.cx, &Env::empty(), term).map_err(|error| core_error(origin, error))?;
        force(self.cx, value).map_err(|error| core_error(origin, error))
    }

    /// The function type of a global, when it has one, and its type.
    fn global_pi(
        &self,
        global: GlobalId,
        origin: Origin,
    ) -> Result<(Option<Closure<'r>>, Value<'r>), LowerError> {
        let ty = self
            .cx
            .signature()
            .global(global)
            .map(|decl| decl.ty)
            .ok_or_else(|| internal(origin, "a global the signature does not hold"))?;
        let value = self.eval_closed(ty, origin)?;
        match &value {
            Value::Pi(pi, _) => Ok((Some(*pi), value)),
            _ => Ok((None, value)),
        }
    }

    /// True when the checker found that the definition runs: an erased one
    /// and a tracked one have no code (`lang.md` 1.2).
    fn runs(&self, global: GlobalId, origin: Origin) -> Result<bool, LowerError> {
        definition_runs(self.info, global, origin)
    }

    /// True when the type of a global is written `tracked function`
    /// (`lang.md` 2.5).
    fn tracked_function(&self, global: GlobalId, origin: Origin) -> Result<bool, LowerError> {
        let (_, ty) = self.global_pi(global, origin)?;
        Ok(matches!(ty, Value::Pi(_, PiClass::Tracked)))
    }

    fn origin(&self, term: TermId) -> Origin {
        self.cx.store().origin(term).unwrap_or(Origin::CHECKER)
    }

    fn origin_of_global(&self, global: GlobalId) -> Origin {
        self.cx
            .signature()
            .global(global)
            .map_or(Origin::CHECKER, |decl| {
                self.origin(decl.body().unwrap_or(decl.ty))
            })
    }

    /// Records where the binders from `from` to `to` of the scope were bound.
    fn bound_at(&mut self, from: Lvl, to: usize, origin: Origin) {
        for level in from.0..count(to) {
            self.origins.insert(level, origin);
        }
    }
}

/// The global a definition stands for: itself, or when its value is another
/// global, as a re-export's is, the global at the end of that chain
/// (`lang.md` 5). A mention of a re-export is a mention of what it names, so
/// it gets no function of its own and no call. A chain longer than the walk
/// goes is left where it stops, which only a malformed signature can make.
fn alias_target<'r>(cx: &Cx<'r>, global: GlobalId) -> GlobalId {
    let mut at = global;
    for _ in 0..MAX_DEPTH {
        let Some(decl) = cx.signature().global(at) else {
            return at;
        };
        if decl.kind != GlobalKind::Def {
            return at;
        }
        match decl.body().and_then(|body| cx.store().term(body)) {
            Some(Term::Global(next, ..)) if next != at => at = next,
            _ => return at,
        }
    }
    at
}

/// The definition one step along the aliases of `global`: the global its
/// value names, or `global` itself when its value is anything else.
fn alias_target_once<'r>(cx: &Cx<'r>, global: GlobalId) -> GlobalId {
    let Some(decl) = cx.signature().global(global) else {
        return global;
    };
    if decl.kind != GlobalKind::Def {
        return global;
    }
    match decl.body().and_then(|body| cx.store().term(body)) {
        Some(Term::Global(next, ..)) => next,
        _ => global,
    }
}

/// Whether the body of a binding gives back the value it bound and does
/// nothing else: the binding itself, or a tuple of the binding's fields in
/// their order, each as it is or cast along an equation, where every other
/// field of either tuple is written `ghost`. Such a tuple has the leaves of the
/// value bound, in order, and an erased field runs nothing. The checker
/// writes one where it gives back a call with what it did in front of a
/// trace (`lang.md` 4.2).
///
/// # Cost
///
/// One read of each field of the two tuples.
fn gives_back<'r>(cx: &Cx<'r>, bound: TermId, body: TermId) -> bool {
    let store = cx.store();
    let (asked, fields) = match store.term(body) {
        Some(Term::Var(Ix(0))) => return true,
        Some(Term::Tuple(ty, fields)) => match store.term(ty) {
            Some(Term::TupleTy(asked, _)) => (asked, store.terms(fields)),
            _ => return false,
        },
        _ => return false,
    };
    let (Some(Term::TupleTy(held, _)), Some(asked)) = (store.term(bound), store.telescope(asked))
    else {
        return false;
    };
    let Some(held) = store.telescope(held) else {
        return false;
    };
    if fields.len() != asked.len() {
        return false;
    }
    let cast = cx.signature().builtins().global(Known::PreludeCast);
    let erased = |binders: &[lus_term::term::Binder]| {
        binders
            .iter()
            .all(|binder| binder.written == Written::Ghost)
    };
    let mut next = 0;
    for (field, binder) in fields.iter().zip(asked) {
        match field_of_bound(cx, cast, *field) {
            Some(at) if at >= next && held.get(next..at).is_some_and(erased) => next = at + 1,
            None if binder.written == Written::Ghost => {}
            _ => return false,
        }
    }
    held.get(next..).is_some_and(erased)
}

/// The number of the field of the innermost binding a term gives: that
/// field, or a cast of it (`cast` of the prelude, whose fifth argument is
/// the value).
fn field_of_bound<'r>(cx: &Cx<'r>, cast: Option<GlobalId>, term: TermId) -> Option<usize> {
    let store = cx.store();
    match store.term(term)? {
        Term::Proj(base, number, _) if store.term(base) == Some(Term::Var(Ix(0))) => {
            usize::try_from(number).ok()
        }
        Term::App(head, args)
            if cast.is_some()
                && matches!(store.term(head), Some(Term::Global(id, _)) if Some(id) == cast) =>
        {
            match store.terms(args) {
                [_, _, _, _, value, _] => field_of_bound(cx, cast, *value),
                _ => None,
            }
        }
        _ => None,
    }
}

/// The next `size` values of a list of leaves, for a binder of this
/// presence: none for an erased one, and an empty list for one of no size.
fn split(
    rest: &mut &[ValueId],
    size: usize,
    presence: Presence,
    origin: Origin,
) -> Result<Option<Vec<ValueId>>, LowerError> {
    match presence {
        Presence::Erased => Ok(None),
        Presence::Empty => Ok(Some(Vec::new())),
        Presence::Leaves => {
            let (taken, others) = rest
                .split_at_checked(size)
                .ok_or_else(|| internal(origin, "fewer leaves than the binders take"))?;
            *rest = others;
            Ok(Some(taken.to_vec()))
        }
    }
}

/// Checks that each field that was lowered has the leaves of its type. A
/// field with more would shift every field after it, so a difference is
/// never let through.
fn check_sizes(
    lowered: impl ExactSizeIterator<Item = usize>,
    sizes: &[usize],
    origin: Origin,
) -> Result<(), LowerError> {
    if lowered.len() != sizes.len() || lowered.zip(sizes.iter()).any(|(len, size)| len != *size) {
        return Err(internal(
            origin,
            "a field with other leaves than its type has",
        ));
    }
    Ok(())
}

/// True for an instruction that writes no memory and calls nothing: one
/// that leaves what a cell holds as it was. An instruction this does not
/// know may write.
fn reads_only(op: &Op) -> bool {
    matches!(
        op,
        Op::ConstI64(_)
            | Op::Const { .. }
            | Op::ConstVector { .. }
            | Op::ConstNull
            | Op::ConstString(_)
            | Op::ConstData(_)
            | Op::ConstDeclared(_)
            | Op::ConstCode(_)
            | Op::SizeOf(_)
            | Op::Equal { .. }
            | Op::Unequal { .. }
            | Op::Int { .. }
            | Op::IntChecked { .. }
            | Op::IntCompare { .. }
            | Op::Convert { .. }
            | Op::ConvertChecked { .. }
            | Op::Make { .. }
            | Op::FieldAddr { .. }
            | Op::ElemAddr { .. }
            | Op::Load {
                volatile: false,
                ..
            }
            | Op::ByteOf { .. }
            | Op::NumberOf { .. }
            | Op::Freeze { .. }
            | Op::Address { .. }
            | Op::Offset { .. }
            | Op::Expose { .. }
            | Op::FromExposed { .. }
            | Op::Slot(_)
            | Op::Alloca { .. }
    )
}

/// The held arrays of a result that are in no binder given back in place,
/// each by its place among the leaves left once those binders are taken
/// out. The cell of such a binder holds its arrays already.
fn outs_after_backs<'g>(outs: &Outs, backs: impl IntoIterator<Item = &'g Given>) -> Outs {
    let mut ranges: Vec<(usize, usize)> = backs
        .into_iter()
        .map(|back| (back.start, back.len()))
        .collect();
    ranges.sort_unstable();
    outs.iter()
        .filter_map(|(place, lay)| {
            let mut before = 0usize;
            for (start, len) in &ranges {
                if place >= start && *place < start.saturating_add(*len) {
                    return None;
                }
                if place >= start {
                    before = before.saturating_add(*len);
                }
            }
            Some((place.checked_sub(before)?, lay.clone()))
        })
        .collect()
}

/// A list without the places of the held arrays of `outs`.
fn without<T: Clone>(list: &[T], outs: &Outs) -> Vec<T> {
    list.iter()
        .enumerate()
        .filter(|(place, _)| !outs.iter().any(|(out, _)| out == place))
        .map(|(_, item)| item.clone())
        .collect()
}

/// The leaves a call returned, with the address of the slot of each held
/// array put back at its place.
fn with(returned: &[ValueId], passed: &[(usize, ValueId)]) -> Vec<ValueId> {
    let mut out = Vec::with_capacity(returned.len().saturating_add(passed.len()));
    let mut rest = returned.iter();
    let total = returned.len().saturating_add(passed.len());
    for place in 0..total {
        match passed.iter().find(|(at, _)| *at == place) {
            Some((_, address)) => out.push(*address),
            None => out.extend(rest.next()),
        }
    }
    out
}

/// The instances each instance reaches by calls in tail position, itself
/// left out.
fn kin_of(calls: &BTreeSet<(Instance, Instance)>) -> Kin {
    let mut next: BTreeMap<&Instance, Vec<&Instance>> = BTreeMap::new();
    for (from, to) in calls {
        next.entry(from).or_default().push(to);
    }
    let mut kin = Kin::new();
    for start in next.keys() {
        let mut reached: BTreeSet<&Instance> = BTreeSet::new();
        let mut queue: Vec<&Instance> = next.get(start).cloned().unwrap_or_default();
        while let Some(one) = queue.pop() {
            if reached.insert(one) {
                queue.extend(next.get(one).cloned().unwrap_or_default());
            }
        }
        reached.remove(start);
        kin.insert((*start).clone(), reached.into_iter().cloned().collect());
    }
    kin
}

/// The cells of the convention of each instance of a recursion cycle
/// (`lang.md` 5). Two instances that call each other in tail position,
/// either way, are of one convention, and so is every instance joined to
/// them so: each gives back in place every field that any of them gives
/// back in place, and takes a cell for each such field no binder of its own
/// gives back. Instances of one convention have one result, since a call in
/// tail position gives back what its callee gives. An instance that needs
/// no cell is left out.
///
/// # Cost
///
/// Near linear in the calls: a union of sets over them, then each instance
/// once.
fn cells_of(
    joined: &BTreeSet<(Instance, Instance)>,
    gives: &BTreeMap<Instance, (Vec<Ty>, Vec<Given>)>,
    origin: Origin,
) -> Result<Cells, LowerError> {
    let mut parent: BTreeMap<&Instance, &Instance> = BTreeMap::new();
    fn root<'i>(
        parent: &BTreeMap<&'i Instance, &'i Instance>,
        mut at: &'i Instance,
    ) -> &'i Instance {
        while let Some(up) = parent.get(at).copied() {
            if up == at {
                break;
            }
            at = up;
        }
        at
    }
    for (from, to) in joined {
        parent.entry(from).or_insert(from);
        parent.entry(to).or_insert(to);
        let (a, b) = (root(&parent, from), root(&parent, to));
        if a != b {
            parent.insert(a, b);
        }
    }
    let mut members: BTreeMap<&Instance, Vec<&Instance>> = BTreeMap::new();
    for one in parent.keys() {
        members.entry(root(&parent, one)).or_default().push(*one);
    }
    let mut cells = Cells::new();
    for group in members.values() {
        let mut whole: Option<&Vec<Ty>> = None;
        let mut fields: BTreeMap<usize, &Given> = BTreeMap::new();
        for one in group {
            let (leaves, own) = gives
                .get(*one)
                .ok_or_else(|| internal(origin, "a function of a cycle that was not declared"))?;
            if whole.is_some_and(|first| first != leaves) {
                return Err(internal(
                    origin,
                    "two functions that call each other in tail position give back two results",
                ));
            }
            whole = Some(leaves);
            for given in own {
                if let Some(found) = fields.insert(given.start, given)
                    && found.slot != given.slot
                {
                    return Err(internal(
                        origin,
                        "two functions of one convention give back one field in two cells",
                    ));
                }
            }
        }
        for one in group {
            let Some((_, own)) = gives.get(*one) else {
                continue;
            };
            let missing: Vec<Given> = fields
                .values()
                .filter(|field| own.iter().all(|given| given.start != field.start))
                .map(|field| (*field).clone())
                .collect();
            if !missing.is_empty() {
                cells.insert((*one).clone(), missing);
            }
        }
    }
    Ok(cells)
}

/// Binds the slot the caller owns of each held array of each binder, from
/// the leaves each binder was bound to.
fn take_owned<'r>(
    w: &mut Walk<'_, 'r>,
    owned: &[Outs],
    bound: &[Option<Vec<ValueId>>],
    origin: Origin,
) -> Result<(), LowerError> {
    for (place, slots) in owned.iter().enumerate() {
        for (leaf, _) in slots {
            let address = bound
                .get(place)
                .and_then(Option::as_ref)
                .and_then(|leaves| leaves.get(*leaf))
                .ok_or_else(|| internal(origin, "a held array of a binder with no slot"))?;
            w.owned.insert((place, *leaf), *address);
        }
    }
    Ok(())
}

/// The leaves of an argument of a jump inside a recursion cycle, with each
/// held array that the binder takes in a slot the frame that entered the
/// cycle owns given as that slot, found in `targets`, and the write of the
/// new value into it noted.
fn in_place(
    targets: &BTreeMap<(usize, usize), ValueId>,
    place: usize,
    leaves: &[ValueId],
    slots: &[(usize, Lay)],
    writes: &mut Vec<(ValueId, ValueId, Lay)>,
    origin: Origin,
) -> Result<Vec<ValueId>, LowerError> {
    let mut out = leaves.to_vec();
    for (leaf, lay) in slots {
        let slot = targets
            .get(&(place, *leaf))
            .copied()
            .ok_or_else(|| internal(origin, "a jump to a function with other binders"))?;
        let value = out
            .get_mut(*leaf)
            .ok_or_else(|| internal(origin, "a held array past the leaves of its binder"))?;
        writes.push((slot, *value, lay.clone()));
        *value = slot;
    }
    Ok(out)
}

fn internal(origin: Origin, what: &'static str) -> LowerError {
    LowerError::Internal { origin, what }
}

/// The fields of the result of a function that are given back in place, in
/// their order in the result, each with the address the function was
/// handed for it: `bound` holds what each binder was bound to, and `cells`
/// the addresses of the cells of its cycle's convention.
fn backs_of(
    declared: &Declared,
    bound: &[Option<Vec<ValueId>>],
    cells: &[ValueId],
    origin: Origin,
) -> Result<Vec<Back>, LowerError> {
    let mut backs = Vec::new();
    if cells.len() != declared.cells.len() {
        return Err(internal(origin, "a cell with no address"));
    }
    for (given, address) in declared.cells.iter().zip(cells) {
        backs.push(Back {
            level: None,
            given: given.clone(),
            address: *address,
        });
    }
    for (place, given) in declared.given.iter().enumerate() {
        let Some(given) = given else {
            continue;
        };
        let address = match bound.get(place) {
            Some(Some(values)) => match values.as_slice() {
                [address] => *address,
                _ => return Err(internal(origin, "an address that is not one leaf")),
            },
            _ => {
                return Err(internal(
                    origin,
                    "a binder given back in place with no address",
                ));
            }
        };
        backs.push(Back {
            level: Some(Lvl(count(place).saturating_add(1))),
            given: given.clone(),
            address,
        });
    }
    backs.sort_by_key(|back| back.given.start);
    Ok(backs)
}

/// The names of the levels below `depth`, outermost first, from names by
/// level. A level with none is written `_`.
fn by_level(names: &BTreeMap<u32, Name>, depth: Lvl) -> Vec<Name> {
    (0..depth.0)
        .map(|level| names.get(&level).copied().unwrap_or(Name(u32::MAX)))
        .collect()
}

/// A length as a `u32`. A term never has more of anything than that.
fn count(length: usize) -> u32 {
    u32::try_from(length).unwrap_or(u32::MAX)
}
