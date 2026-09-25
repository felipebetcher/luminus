//! The body of one instance of a definition, lowered to the blocks of one
//! function: each term becomes the values of its leaves, a `match` on a
//! variant a switch, a `loop` a block and a jump, a lambda a function of its
//! own, and a call in tail position within one recursion cycle a jump
//! (`lang.md` 5).
//!
//! **Two passes, one walk.** A function being built borrows the program, and
//! the program belongs to the table of leaves, which adds a variant or a
//! struct whenever a type is asked about. So each function is walked twice by
//! the same code. The first pass plans: it asks every type its leaves, plans
//! every extern, enters every instance it calls, and builds every lambda it
//! meets as a function of its own. What it learns goes on a tape, in the order
//! the walk asks. The second pass has the function open and reads the tape in
//! the same order while it writes the blocks. Both passes go into the same
//! branches and bind the same names, so a variable has one level in both.
//!
//! **Where a value goes.** A term is lowered to the list of its leaves. In
//! tail position it is not handed back but sent where the value of the
//! function or of a `loop` goes: a `Return`, a jump to the block where the
//! branches of a `match` meet, or a `TailCall`. A block that ends, by a jump,
//! a return or `exit`, leaves the walk with no open block, and nothing after
//! it is walked in either pass: the runtime IR has no block that the entry
//! does not reach.
//!
//! **Erasure.** An argument whose binder is erased is not lowered. One whose
//! binder is named at runtime but has no size is lowered for what it does
//! and gives no leaf, and so is a binding of no size: `world = puts(world,
//! text)` runs `puts`. A `match` on a binding that is erased is lowered by
//! rule 5 of `lang.md` 1.3 without reading it.

use std::collections::BTreeMap;

use lus_core::check::CheckInfo;
use lus_core::check::memory::{Memory, memory_of};
use lus_core::check::typing::type_of_at;
use lus_core::error::MAX_DEPTH;
use lus_core::eval::{Cx, close_body, eval, force};
use lus_core::ids::TermId;
use lus_core::ids::{Class, FixId, GlobalId, Ix, LetId, Lvl, Mark, MatchId, Name, Origin};
use lus_core::level::LevelGraph;
use lus_core::quote::{QuoteMode, quote};
use lus_core::signature::GlobalKind;
use lus_core::term::{FixKind, PiClass, Range, Term};
use lus_core::value::{Closure, Env, Value};

use super::erase::{
    Callee, MatchKind, Presence, Scope, call_presences, core_error, erased_scrutinee, let_presence,
    match_kind, open_fields, presence, runtime_position_check, state_presence,
};
use super::externs::{ExternArg, ExternCall, Externs, Plan, Row};
use super::facts::{FactsOf, facts_of, total};
use super::instance::{Instances, Printer, main_of};
use super::leaves::{LeafError, Leaves};
use super::names::rewrite;
use super::types::children;
use super::{CaptureKey, ClosureKey, Instance, InstanceArg, LowerError};
use crate::rir::build::FunctionBuilder;
use crate::rir::{
    BlockId, End, FuncId, FunctionFacts, Lay, LayoutId, Op, Program, StringId, Ty, ValueId,
};

/// Lowers every instance that a runtime position reaches from `main`, each
/// once, into one program. Every instance that cannot be lowered gives its
/// error, and the program is given only when none failed.
///
/// `names` gives the text of a name and `global_name` the qualified name of a
/// global, `module.name`, which name the functions of the program.
pub fn lower_program(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    info: &CheckInfo,
    names: &dyn Fn(Name) -> String,
    global_name: &dyn Fn(GlobalId) -> String,
    main: GlobalId,
) -> Result<Program, Vec<LowerError>> {
    main_of(cx, levels, info, names, main).map_err(|error| vec![error])?;
    let instances = Instances::new(cx).map_err(|error| vec![error])?;
    let externs = Externs::new(cx, global_name);
    let mut leaves = Leaves::new();
    let mut lowering = Lowering {
        cx,
        levels,
        info,
        names,
        global_name,
        instances,
        externs,
        scope: Scope::new(),
        origins: BTreeMap::new(),
        binder_names: BTreeMap::new(),
        lambda_captures: BTreeMap::new(),
        declared: BTreeMap::new(),
        wrappers: BTreeMap::new(),
        recursive: BTreeMap::new(),
        self_types: BTreeMap::new(),
        lambdas: 0,
        local_cycles: 0,
        current: main,
    };
    let origin = lowering.origin_of_global(main);
    let first = Instance {
        global: main,
        args: vec![InstanceArg::Plain],
    };
    let printer = lowering.printer();
    let number = lowering
        .instances
        .enter(lowering.cx, printer, first, origin)
        .map_err(|error| vec![error])?;
    let mut errors = Vec::new();
    while let Some(instance) = lowering.instances.next() {
        let Some(at) = lowering.instances.number(&instance) else {
            errors.push(internal(
                origin,
                "an instance of the worklist has no number",
            ));
            continue;
        };
        if let Err(error) = lowering.instances.push_stack(&instance) {
            errors.push(error);
            continue;
        }
        let done = lowering.instance_job(&mut leaves, at, &instance);
        lowering.instances.pop_stack();
        if let Err(error) = done {
            errors.push(error);
        }
    }
    if !errors.is_empty() {
        return Err(errors);
    }
    let func = lowering
        .declared
        .get(&number)
        .map(|declared| declared.func)
        .ok_or_else(|| vec![internal(origin, "main has no function")])?;
    let (_, mut builder) = leaves.into_parts();
    builder
        .set_main(func)
        .map_err(|_| vec![internal(origin, "the runtime IR refused main")])?;
    builder
        .finish()
        .map_err(|_| vec![internal(origin, "a function of the program has no body")])
}

// ---- what the walk keeps -----------------------------------------------------

/// The function of an instance, declared the first time a call asks for it.
#[derive(Clone, Debug)]
struct Declared {
    func: FuncId,
    /// The leaves of each binder of the signature, empty for one that has
    /// none, in order.
    params: Vec<Vec<Ty>>,
    /// What each binder of the signature is at runtime.
    presences: Vec<Presence>,
    results: Vec<Ty>,
    /// The recursion cycle the function belongs to (`lang.md` 5).
    cycle: Option<u32>,
}

/// A lambda or a local function built as a function of its own.
#[derive(Clone, Debug)]
struct Closed {
    func: FuncId,
    /// The function whose address the value holds: `func` itself, or for a
    /// local function, which has a cycle of its own, a function without a
    /// cycle that calls it.
    address: FuncId,
    /// The variables of the scope around it that it captures, in order of
    /// their level.
    captures: Vec<Lvl>,
    key: ClosureKey,
}

/// What the planning pass learned at one step of the walk, read back by the
/// emission pass at the same step.
#[derive(Clone, Debug)]
enum Fact {
    /// What each argument of a call is at runtime.
    Presences(Vec<Presence>),
    /// A string constant.
    Str(StringId),
    /// A call of an instance.
    Call {
        func: FuncId,
        presences: Vec<Presence>,
        results: Vec<Ty>,
        cycle: Option<u32>,
    },
    /// A call of an extern.
    Extern {
        plan: Plan,
        presences: Vec<Presence>,
        ended: bool,
    },
    /// A call through a function value.
    Code {
        params: Vec<Ty>,
        results: Vec<Ty>,
        presences: Vec<Presence>,
    },
    /// The address of a function, as a value.
    Address(FuncId),
    /// A lambda or a local function, with the variables it captures.
    Lambda { func: FuncId, captures: Vec<Lvl> },
    /// A constructor: the variant and the number of the constructor when the
    /// type is a variant, what each field is, and how many leaves each field
    /// has by its type.
    Ctor {
        make: Option<(crate::rir::VariantId, u32)>,
        presences: Vec<Presence>,
        sizes: Vec<usize>,
    },
    /// A tuple: what each field is, and how many leaves each has by its type.
    Tuple {
        presences: Vec<Presence>,
        sizes: Vec<usize>,
    },
    /// A field of a record value: where its leaves start and how many.
    Select { start: usize, len: usize },
    /// A field of a record in memory: the struct and the field, or `None`
    /// when the record is one leaf and the field is at the address itself.
    FieldAddr(Option<(LayoutId, u32)>),
    /// A field of a permission: nothing at runtime.
    NoField,
    /// A binding: what it is at runtime, and the closure it holds when it
    /// is a function value.
    Let {
        presence: Presence,
        mark: Mark,
        closure: Option<ClosureKey>,
    },
    /// How a `match` is lowered.
    Kind(MatchKind),
    /// A switch: each branch's constructor and the leaves it takes, the
    /// constructors that go to the catch-all, and the leaves of the result
    /// when the branches meet in a block.
    Switch {
        arms: Vec<(u32, Vec<Ty>)>,
        defaults: Vec<(u32, Vec<Ty>)>,
        join: Option<Vec<Ty>>,
    },
    /// The leaves of each field of a branch, empty for one that has none.
    Fields(Vec<Vec<Ty>>),
    /// A `loop`: what each state is, the leaves of each, and the leaves of
    /// its value when it is not in tail position.
    Loop {
        presences: Vec<Presence>,
        states: Vec<Vec<Ty>>,
        join: Option<Vec<Ty>>,
    },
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
        reached: bool,
        /// The `match` or the `loop` whose value this is.
        place: Origin,
    },
}

/// What a call of a name bound in the body means.
#[derive(Clone, Debug)]
enum SelfCall {
    /// The name of a `loop`: a jump to its header.
    Loop {
        header: Option<BlockId>,
        presences: Vec<Presence>,
        /// How many leaves each state has by its type.
        sizes: Vec<usize>,
        /// Where the loop is written.
        place: Origin,
    },
    /// The name of a local function, inside its own body.
    Function {
        func: Option<FuncId>,
        presences: Vec<Presence>,
        captures: Vec<Lvl>,
        cycle: Option<u32>,
        results: Vec<Ty>,
    },
}

/// Which pass a walk is: the planning pass owns the table of leaves, the
/// emission pass the open function.
enum Out<'b> {
    Plan(&'b mut Leaves),
    Emit(FunctionBuilder<'b>),
}

/// One pass over the body of one function.
struct Walk<'b> {
    out: Out<'b>,
    tape: Vec<Fact>,
    cursor: usize,
    /// False once the block ends: nothing after it runs, and nothing after
    /// it is walked.
    live: bool,
    /// The open block, in the emission pass.
    block: Option<BlockId>,
    /// The leaves of each level that has them, in the emission pass.
    env: Vec<Option<Vec<ValueId>>>,
    exits: Vec<Exit>,
    selves: Vec<(Lvl, SelfCall)>,
    /// The first level of the function's own scope: a level below it is a
    /// capture.
    base: Lvl,
    /// The variables below `base` the body reads, in the planning pass.
    captures: Vec<Lvl>,
    /// The lambdas already built for an argument, by their term.
    built: BTreeMap<TermId, Closed>,
    results: Vec<Ty>,
    cycle: Option<u32>,
    /// What the function's result is written at: its result type, or the
    /// lambda when it writes none.
    result_place: Origin,
}

impl<'b> Walk<'b> {
    fn new(
        out: Out<'b>,
        base: Lvl,
        results: Vec<Ty>,
        cycle: Option<u32>,
        result_place: Origin,
    ) -> Walk<'b> {
        Walk {
            out,
            tape: Vec::new(),
            cursor: 0,
            live: true,
            block: None,
            env: Vec::new(),
            exits: vec![Exit::Return],
            selves: Vec::new(),
            base,
            captures: Vec::new(),
            built: BTreeMap::new(),
            results,
            cycle,
            result_place,
        }
    }

    fn planning(&self) -> bool {
        matches!(self.out, Out::Plan(_))
    }

    /// The next fact of the tape, in the emission pass.
    fn take(&mut self, origin: Origin) -> Result<Fact, LowerError> {
        let fact = self
            .tape
            .get(self.cursor)
            .cloned()
            .ok_or_else(|| disagree(origin))?;
        self.cursor = self.cursor.saturating_add(1);
        Ok(fact)
    }

    /// The leaves bound to a level, in the emission pass.
    fn bind(&mut self, level: Lvl, leaves: Option<Vec<ValueId>>) {
        let at = level.0 as usize;
        if self.env.len() <= at {
            self.env.resize(at.saturating_add(1), None);
        }
        if let Some(slot) = self.env.get_mut(at) {
            *slot = leaves;
        }
    }

    fn builder(&mut self, origin: Origin) -> Result<&mut FunctionBuilder<'b>, LowerError> {
        match &mut self.out {
            Out::Emit(function) => Ok(function),
            Out::Plan(_) => Err(internal(origin, "an instruction written while planning")),
        }
    }

    /// Adds an instruction to the open block, in the emission pass.
    fn op(&mut self, op: Op, origin: Origin) -> Result<Vec<ValueId>, LowerError> {
        if self.planning() {
            return Ok(Vec::new());
        }
        self.builder(origin)?
            .op(op)
            .map_err(|_| internal(origin, "the runtime IR refused an instruction"))
    }

    /// The one value an instruction defines.
    fn one(&mut self, op: Op, origin: Origin) -> Result<Vec<ValueId>, LowerError> {
        let values = self.op(op, origin)?;
        if !self.planning() && values.len() != 1 {
            return Err(internal(origin, "an instruction gave other than one value"));
        }
        Ok(values)
    }

    /// Ends the open block. Nothing after it is walked.
    fn end(&mut self, end: End, origin: Origin) -> Result<(), LowerError> {
        if !self.planning() {
            self.builder(origin)?
                .end(end)
                .map_err(|_| internal(origin, "the runtime IR refused the end of a block"))?;
        }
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
        let open = self.block;
        let function = self.builder(origin)?;
        let made = function
            .block(params)
            .map_err(|_| internal(origin, "the runtime IR refused a block"))?;
        if let Some(open) = open {
            function
                .at(open)
                .map_err(|_| internal(origin, "the runtime IR lost a block"))?;
        }
        Ok(made)
    }

    /// Goes on in a block that a jump or a switch reaches.
    fn resume(&mut self, block: Option<BlockId>, origin: Origin) -> Result<(), LowerError> {
        if let Some(block) = block {
            self.builder(origin)?
                .at(block)
                .map_err(|_| internal(origin, "the runtime IR lost a block"))?;
        }
        self.block = block;
        self.live = true;
        Ok(())
    }

    /// Adds an exit where values meet in a block of these leaves, the value
    /// of the `match` or the `loop` at `place`.
    fn join(&mut self, types: Vec<Ty>, place: Origin) -> usize {
        self.exits.push(Exit::Join {
            block: None,
            types,
            reached: false,
            place,
        });
        self.exits.len().saturating_sub(1)
    }

    /// True when the exit is the function's return.
    fn returns(&self, exit: usize) -> bool {
        matches!(self.exits.get(exit), Some(Exit::Return))
    }

    /// What a value sent to an exit is put in: the function's result, or
    /// the value of a `match` or a `loop`.
    fn place_of(&self, exit: usize) -> Option<Origin> {
        match self.exits.get(exit)? {
            Exit::Return => Some(self.result_place),
            Exit::Join { place, .. } => Some(*place),
        }
    }

    /// Sends a value in tail position to its exit. The block ends.
    fn send(
        &mut self,
        exit: usize,
        leaves: Vec<ValueId>,
        origin: Origin,
    ) -> Result<(), LowerError> {
        if !self.live {
            return Ok(());
        }
        let planning = self.planning();
        let (target, types) = match self.exits.get_mut(exit) {
            Some(Exit::Return) => {
                if !planning && leaves.len() != self.results.len() {
                    return Err(internal(
                        origin,
                        "a value returned with other leaves than the result's type",
                    ));
                }
                return self.end(End::Return(leaves), origin);
            }
            Some(Exit::Join {
                block,
                types,
                reached,
                ..
            }) => {
                *reached = true;
                (block.as_ref().map(|(block, _)| *block), types.clone())
            }
            None => return Err(internal(origin, "a value sent to no exit")),
        };
        if planning {
            self.live = false;
            return Ok(());
        }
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
        let (block, reached) = match self.exits.get(exit) {
            Some(Exit::Join { block, reached, .. }) => (block.clone(), *reached),
            _ => return Err(internal(origin, "a join that is no join")),
        };
        if !reached {
            self.live = false;
            self.block = None;
            return Ok(Vec::new());
        }
        if self.planning() {
            self.live = true;
            return Ok(Vec::new());
        }
        let (block, params) = block.ok_or_else(|| disagree(origin))?;
        self.resume(Some(block), origin)?;
        Ok(params)
    }

    /// Records a variable read below the base: a capture.
    fn read(&mut self, level: Lvl) {
        if level < self.base && !self.captures.contains(&level) {
            self.captures.push(level);
        }
    }

    fn self_call(&self, level: Lvl) -> Option<SelfCall> {
        self.selves
            .iter()
            .rev()
            .find(|(at, _)| *at == level)
            .map(|(_, call)| call.clone())
    }
}

/// The walk of the whole program: the core, the instances, the externs, and
/// the scope of the term being lowered.
struct Lowering<'a> {
    cx: &'a mut Cx,
    levels: &'a mut LevelGraph,
    info: &'a CheckInfo,
    names: &'a dyn Fn(Name) -> String,
    global_name: &'a dyn Fn(GlobalId) -> String,
    instances: Instances,
    externs: Externs,
    scope: Scope,
    /// Where the variable at each level was bound, for the errors.
    origins: BTreeMap<u32, Origin>,
    /// The name of the variable at each level, for the errors.
    binder_names: BTreeMap<u32, Name>,
    /// Where each capture of a lambda is bound and its name, by the body of
    /// the lambda, as its closure names it.
    lambda_captures: BTreeMap<TermId, (Vec<Origin>, Vec<String>)>,
    /// The function of each instance, by its number.
    declared: BTreeMap<u32, Declared>,
    /// The function that takes the address of a function of a cycle.
    wrappers: BTreeMap<FuncId, FuncId>,
    /// Whether each cycle of forward declarations recurses.
    recursive: BTreeMap<u32, bool>,
    /// The function type of each local function, as a term.
    self_types: BTreeMap<FixId, TermId>,
    /// How many lambdas were built: the number in the next one's name.
    lambdas: u32,
    /// How many local functions got a cycle of their own.
    local_cycles: u32,
    /// The global whose instance is being lowered.
    current: GlobalId,
}

impl<'a> Lowering<'a> {
    // ---- jobs ------------------------------------------------------------------

    /// Lowers one instance of a definition into its function.
    fn instance_job(
        &mut self,
        leaves: &mut Leaves,
        number: u32,
        instance: &Instance,
    ) -> Result<(), LowerError> {
        let saved = self.cx.save_defs();
        self.cx.truncate_defs(0);
        let done = self.instance_body(leaves, number, instance);
        self.cx.swap_defs(saved);
        self.scope = Scope::new();
        done
    }

    fn instance_body(
        &mut self,
        leaves: &mut Leaves,
        number: u32,
        instance: &Instance,
    ) -> Result<(), LowerError> {
        let declared = self.declare(leaves, number, instance)?;
        self.current = instance.global;
        let origin = self.origin_of_global(instance.global);
        let decl = *self
            .cx
            .signature()
            .global(instance.global)
            .ok_or_else(|| internal(origin, "a global the signature does not hold"))?;
        let whole = decl
            .body
            .ok_or_else(|| internal(origin, "a definition with no body"))?;
        let (body, names) = match self.cx.store().term(whole) {
            Some(Term::Lam(telescope, body)) => {
                if self.cx.store().telescope_len(telescope) as usize != instance.args.len() {
                    return Err(internal(origin, "a body whose binders are not its type's"));
                }
                (body, self.telescope_names(telescope, origin)?)
            }
            Some(_) if instance.args.is_empty() => (whole, Vec::new()),
            _ => return Err(internal(origin, "a function whose body is no function")),
        };
        let result_place = match self.cx.store().term(decl.ty) {
            Some(Term::Pi(_, result, _)) => self.origin(result),
            _ => origin,
        };
        let (scope, _) = Scope::of_instance(self.cx, self.levels, self.instances.keys(), instance)?;

        self.scope = scope.clone();
        self.bound_at(Lvl(0), scope.len(), origin);
        // The placeholder is at level 0, and the binders follow it.
        for (place, name) in names.iter().enumerate() {
            self.binder_names
                .insert(count(place).saturating_add(1), *name);
        }
        let mut plan = Walk::new(
            Out::Plan(leaves),
            Lvl(0),
            declared.results.clone(),
            declared.cycle,
            result_place,
        );
        self.lower(&mut plan, body, Tail::To(0), 0)?;
        let tape = std::mem::take(&mut plan.tape);
        drop(plan);

        self.scope = scope;
        let facts = facts_of(
            self.cx,
            self.levels,
            self.names,
            self.global_name,
            leaves,
            &FactsOf {
                info: self.info,
                global: instance.global,
                scope: &self.scope,
                params: &declared.params,
                origin,
            },
        )?;
        let function = leaves
            .builder_mut()
            .function(declared.func)
            .map_err(|_| internal(origin, "the runtime IR refused to open a function"))?;
        let mut emit = Walk::new(
            Out::Emit(function),
            Lvl(0),
            declared.results.clone(),
            declared.cycle,
            result_place,
        );
        emit.tape = tape;
        let flat: Vec<Ty> = declared.params.iter().flatten().copied().collect();
        let (entry, values) = emit.new_block(&flat, origin)?;
        emit.resume(Some(entry), origin)?;
        if let Out::Emit(function) = &mut emit.out {
            function
                .set_facts(facts)
                .map_err(|_| internal(origin, "the runtime IR refused the facts of a function"))?;
        }
        let mut rest = values.as_slice();
        for (place, (tys, presence)) in declared
            .params
            .iter()
            .zip(declared.presences.iter())
            .enumerate()
        {
            let level = Lvl(count(place).saturating_add(1));
            emit.bind(level, split(&mut rest, tys.len(), *presence, origin)?);
        }
        if let (Some(cycle), Out::Emit(function)) = (declared.cycle, &mut emit.out) {
            function.set_cycle(cycle);
        }
        self.lower(&mut emit, body, Tail::To(0), 0)?;
        finish(emit, origin)
    }

    /// Builds a lambda, or a local function, as a function of its own: its
    /// captures first, then its own parameters (`lang.md` 5). It is built
    /// while the function around it is being planned, in the scope where it
    /// is written, and gives the function, its captures and its closure.
    ///
    /// A local function calls itself, so it is a recursion cycle of its own
    /// and a call of its name in tail position is a jump (`lang.md` 5),
    /// whether the body around it calls it or passes it on as a value. Its
    /// address is then a function without a cycle that calls it, as for a
    /// global of a cycle.
    fn closed_job(
        &mut self,
        leaves: &mut Leaves,
        term: TermId,
        rec: u32,
    ) -> Result<Closed, LowerError> {
        let origin = self.origin(term);
        let len = self.scope.len();
        let defs = self.cx.def_count();
        let depth = self.scope.depth();
        let (telescope, body, fix, pi, result_place) = match self.cx.store().term(term) {
            Some(Term::Lam(telescope, body)) => {
                let ty = self.type_here(term, origin)?;
                let Value::Pi(pi, _) = ty else {
                    return Err(internal(origin, "a lambda whose type is no function type"));
                };
                (telescope, body, None, pi, origin)
            }
            Some(Term::Fix(id)) => {
                let data =
                    self.cx.store().fix_data(id).ok_or_else(|| {
                        internal(origin, "a local function the store does not hold")
                    })?;
                let ty = self.fix_type(id, origin)?;
                let Value::Pi(pi, _) = ty.clone() else {
                    return Err(internal(origin, "a local function of no binder"));
                };
                let result_place = self.origin(data.result);
                (
                    data.telescope,
                    data.body,
                    Some((ty, data.name)),
                    pi,
                    result_place,
                )
            }
            _ => return Err(internal(origin, "a closure that is no function")),
        };
        let names = self.telescope_names(telescope, origin)?;
        let binders = self.open_binders(telescope, &pi.env, None, origin)?;
        let arity = count(binders.len());
        let fresh: Vec<Value> = (0..arity)
            .map(|place| Value::var(Lvl(depth.0.saturating_add(place))))
            .collect();
        let result =
            close_body(self.cx, &pi, &fresh, 0).map_err(|error| core_error(origin, error))?;
        let under = Lvl(depth.0.saturating_add(arity));
        let results = self.leaves_of(leaves, under, &result, origin)?;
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

        // The planning pass finds the captures.
        let mut plan = Walk::new(
            Out::Plan(leaves),
            depth,
            results.clone(),
            cycle,
            result_place,
        );
        self.bind_binders(&binders, &names, origin);
        if let Some((ty, name)) = &fix {
            let level = self.scope.bind(ty.clone(), Mark::Many, Presence::Erased);
            self.origins.insert(level.0, origin);
            self.binder_names.insert(level.0, *name);
            plan.selves.push((
                level,
                SelfCall::Function {
                    func: None,
                    presences: presences.clone(),
                    captures: Vec::new(),
                    cycle,
                    results: results.clone(),
                },
            ));
        }
        self.lower(&mut plan, body, Tail::To(0), rec)?;
        let mut captures = std::mem::take(&mut plan.captures);
        captures.sort();
        let tape = std::mem::take(&mut plan.tape);
        drop(plan);
        self.scope.truncate(len);
        self.cx.truncate_defs(defs);

        let mut capture_tys = Vec::with_capacity(captures.len());
        for level in &captures {
            capture_tys.push(self.level_leaves(leaves, *level, depth, origin)?);
        }
        let mut params: Vec<Ty> = capture_tys.iter().flatten().copied().collect();
        let mut own: Vec<Vec<Ty>> = Vec::with_capacity(binders.len());
        for (ty, _, presence) in &binders {
            own.push(if *presence == Presence::Leaves {
                self.leaves_of(leaves, under, ty, origin)?
            } else {
                Vec::new()
            });
        }
        params.extend(own.iter().flatten().copied());
        let enclosing = (self.global_name)(self.current);
        let name = rewrite(&format!("{enclosing}.lambda.{}", self.lambdas));
        self.lambdas = self.lambdas.saturating_add(1);
        let func = leaves
            .builder_mut()
            .declare_function(&name, results.clone())
            .map_err(|_| internal(origin, "the runtime IR refused a lambda's function"))?;

        // The emission pass.
        let function = leaves
            .builder_mut()
            .function(func)
            .map_err(|_| internal(origin, "the runtime IR refused to open a function"))?;
        let mut emit = Walk::new(
            Out::Emit(function),
            depth,
            results.clone(),
            cycle,
            result_place,
        );
        emit.tape = tape;
        let (entry, values) = emit.new_block(&params, origin)?;
        emit.resume(Some(entry), origin)?;
        if let (Some(cycle), Out::Emit(function)) = (cycle, &mut emit.out) {
            function.set_cycle(cycle);
        }
        // A lambda or a local function is part of the definition it is
        // written in, and returns when that definition does (`lang.md` 2.8).
        if let Out::Emit(function) = &mut emit.out {
            let facts = FunctionFacts {
                total: total(self.info, self.current),
                params: Vec::new(),
            };
            function
                .set_facts(facts)
                .map_err(|_| internal(origin, "the runtime IR refused the facts of a function"))?;
        }
        let mut rest = values.as_slice();
        for (level, tys) in captures.iter().zip(capture_tys.iter()) {
            let taken = split(&mut rest, tys.len(), Presence::Leaves, origin)?;
            emit.bind(*level, taken);
        }
        self.bind_binders(&binders, &names, origin);
        for (place, (_, _, presence)) in binders.iter().enumerate() {
            let level = Lvl(depth.0.saturating_add(count(place)));
            let size = own.get(place).map_or(0, Vec::len);
            emit.bind(level, split(&mut rest, size, *presence, origin)?);
        }
        if let Some((ty, _)) = &fix {
            let level = self.scope.bind(ty.clone(), Mark::Many, Presence::Erased);
            emit.selves.push((
                level,
                SelfCall::Function {
                    func: Some(func),
                    presences: presences.clone(),
                    captures: captures.clone(),
                    cycle,
                    results: results.clone(),
                },
            ));
        }
        let emitted = self.lower(&mut emit, body, Tail::To(0), rec);
        self.scope.truncate(len);
        self.cx.truncate_defs(defs);
        emitted?;
        finish(emit, origin)?;

        let captured: Vec<(Lvl, Origin)> = captures
            .iter()
            .map(|level| {
                let bound = self
                    .origins
                    .get(&level.0)
                    .copied()
                    .unwrap_or(Origin::CHECKER);
                (*level, bound)
            })
            .collect();
        let key = self.instances.lambda_key(
            self.cx,
            self.levels,
            &self.scope,
            body,
            origin,
            &captured,
        )?;
        let texts = captures.iter().map(|level| self.name_at(*level)).collect();
        let bound = captured.iter().map(|(_, bound)| *bound).collect();
        self.lambda_captures.insert(body, (bound, texts));
        let address = match cycle {
            Some(_) => self.wrapper(leaves, func, &params, &results, origin)?,
            None => func,
        };
        Ok(Closed {
            func,
            address,
            captures,
            key,
        })
    }

    /// Brings the binders of a lambda or a local function into scope, with
    /// no leaves bound yet.
    fn bind_binders(
        &mut self,
        binders: &[(Value, Mark, Presence)],
        names: &[Name],
        origin: Origin,
    ) {
        for (place, (ty, mark, presence)) in binders.iter().enumerate() {
            let level = self.scope.bind(ty.clone(), *mark, *presence);
            self.origins.insert(level.0, origin);
            if let Some(name) = names.get(place) {
                self.binder_names.insert(level.0, *name);
            }
        }
    }

    /// The name of each binder of a telescope, in order.
    fn telescope_names(
        &self,
        telescope: lus_core::ids::TelescopeId,
        origin: Origin,
    ) -> Result<Vec<Name>, LowerError> {
        self.cx
            .store()
            .telescope(telescope)
            .map(|binders| binders.iter().map(|binder| binder.name).collect())
            .ok_or_else(|| internal(origin, "a telescope the store does not hold"))
    }

    /// The name of the variable at a level, as the source wrote it, or `_`
    /// when the walk has none for it.
    fn name_at(&self, level: Lvl) -> String {
        self.binder_names
            .get(&level.0)
            .map_or_else(|| "_".to_string(), |name| (self.names)(*name))
    }

    /// The texts of the errors are written with the names the caller gave.
    fn printer(&self) -> Printer<'a> {
        Printer {
            names: self.names,
            global_name: self.global_name,
        }
    }

    // ---- declarations ------------------------------------------------------------

    /// The function of an instance: declared the first time, with the leaves
    /// of its binders and of its result read under the instance.
    fn declare(
        &mut self,
        leaves: &mut Leaves,
        number: u32,
        instance: &Instance,
    ) -> Result<Declared, LowerError> {
        if let Some(found) = self.declared.get(&number) {
            return Ok(found.clone());
        }
        // The instance's scope has levels of its own; what a branch of the
        // caller taught about its levels is not in force there.
        let saved = self.cx.save_defs();
        self.cx.truncate_defs(0);
        let made = self.declare_new(leaves, instance);
        self.cx.swap_defs(saved);
        let made = made?;
        self.declared.insert(number, made.clone());
        Ok(made)
    }

    fn declare_new(
        &mut self,
        leaves: &mut Leaves,
        instance: &Instance,
    ) -> Result<Declared, LowerError> {
        let origin = self.origin_of_global(instance.global);
        let (scope, result) =
            Scope::of_instance(self.cx, self.levels, self.instances.keys(), instance)?;
        let presences = scope.binder_presences();
        let depth = scope.depth();
        let mut params = Vec::with_capacity(presences.len());
        for (place, presence) in presences.iter().enumerate() {
            let level = Lvl(count(place).saturating_add(1));
            if *presence != Presence::Leaves {
                params.push(Vec::new());
                continue;
            }
            let tys = match scope.closure(level) {
                Some(key) => self.closure_leaves(leaves, key, origin, 0)?,
                None => {
                    let ty = scope
                        .locals()
                        .ty(level)
                        .cloned()
                        .ok_or_else(|| internal(origin, "a binder past its scope"))?;
                    self.leaves_of(leaves, depth, &ty, origin)?
                }
            };
            params.push(tys);
        }
        let results = self.leaves_of(leaves, depth, &result, origin)?;
        let name = self.instances.name(self.global_name, instance);
        let cycle = if self.recursive(instance.global, origin)? {
            self.instances.group_of(instance.global)
        } else {
            None
        };
        let func = leaves
            .builder_mut()
            .declare_function(&name, results.clone())
            .map_err(|_| internal(origin, "the runtime IR refused the function of an instance"))?;
        Ok(Declared {
            func,
            params,
            presences,
            results,
            cycle,
        })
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
            .and_then(|decl| decl.body)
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
            if term == Term::Global(global) {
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
        leaves: &mut Leaves,
        declared: &Declared,
        origin: Origin,
    ) -> Result<FuncId, LowerError> {
        if declared.cycle.is_none() {
            return Ok(declared.func);
        }
        let flat: Vec<Ty> = declared.params.iter().flatten().copied().collect();
        self.wrapper(leaves, declared.func, &flat, &declared.results, origin)
    }

    /// The function without a cycle that calls `func` with its parameters
    /// and returns what it gives: the address of a function of a cycle, made
    /// once for each.
    fn wrapper(
        &mut self,
        leaves: &mut Leaves,
        func: FuncId,
        params: &[Ty],
        results: &[Ty],
        origin: Origin,
    ) -> Result<FuncId, LowerError> {
        if let Some(found) = self.wrappers.get(&func) {
            return Ok(*found);
        }
        let name = leaves
            .builder()
            .program()
            .function(func)
            .map(|function| format!("{}_dcode", function.name))
            .ok_or_else(|| internal(origin, "a function the program does not hold"))?;
        let refused = |_| internal(origin, "the runtime IR refused the address of a function");
        let builder = leaves.builder_mut();
        let made = builder
            .declare_function(&name, results.to_vec())
            .map_err(refused)?;
        let mut function = builder.function(made).map_err(refused)?;
        let (_, values) = function.block(params).map_err(refused)?;
        // It does nothing but call `func`, so it returns when `func` does:
        // the facts of the whole program settle that.
        function
            .set_facts(FunctionFacts {
                total: true,
                params: Vec::new(),
            })
            .map_err(refused)?;
        let given = function
            .op(Op::Call { func, args: values })
            .map_err(refused)?;
        function.end(End::Return(given)).map_err(refused)?;
        function.finish().map_err(refused)?;
        self.wrappers.insert(func, made);
        Ok(made)
    }

    // ---- the walk ------------------------------------------------------------------

    /// Lowers a term to its leaves, or sends them to the exit when it is in
    /// tail position.
    fn lower(
        &mut self,
        w: &mut Walk<'_>,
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
        if w.planning() {
            runtime_position_check(self.cx, &self.scope, term)?;
            // A function value in tail position is the result of the function
            // or the value of a `match` or a `loop`, where a function is a
            // code address (`lang.md` 5).
            if let Tail::To(exit) = tail {
                let place = w
                    .place_of(exit)
                    .ok_or_else(|| internal(origin, "a value sent to no exit"))?;
                self.check_stored(w, term, place, rec)?;
            }
        }
        let node = self
            .cx
            .store()
            .term(term)
            .ok_or_else(|| internal(origin, "a term the store does not hold"))?;
        match node {
            Term::Var(ix) => {
                let leaves = self.var(w, ix, origin)?;
                self.finish_value(w, tail, leaves, origin)
            }
            Term::U64(number) => {
                let leaves = w.one(Op::ConstI64(number), origin)?;
                self.finish_value(w, tail, leaves, origin)
            }
            Term::Str(id) => {
                let string = match &mut w.out {
                    Out::Plan(leaves) => {
                        let bytes = self
                            .cx
                            .store()
                            .str_bytes(id)
                            .ok_or_else(|| internal(origin, "a string the store does not hold"))?
                            .to_vec();
                        let string = leaves.builder_mut().string(&bytes);
                        w.tape.push(Fact::Str(string));
                        string
                    }
                    Out::Emit(_) => match w.take(origin)? {
                        Fact::Str(string) => string,
                        _ => return Err(disagree(origin)),
                    },
                };
                let leaves = w.one(Op::ConstString(string), origin)?;
                self.finish_value(w, tail, leaves, origin)
            }
            Term::Global(global) => self.global_value(w, term, global, tail, rec),
            Term::Ctor(ctor) => self.ctor(w, term, ctor, Range::empty(), tail, rec),
            Term::App(head, args) => self.app(w, term, head, args, tail, rec),
            Term::Lam(..) => {
                let leaves = self.closure_value(w, term, rec)?;
                self.finish_value(w, tail, leaves, origin)
            }
            Term::Let(id) => self.lower_let(w, id, origin, tail, rec),
            Term::Tuple(ty, fields) => self.tuple(w, ty, fields, origin, tail, rec),
            Term::Proj(base, field, _) => self.proj(w, base, field, origin, tail, rec),
            Term::Match(id) => self.lower_match(w, id, origin, tail, rec),
            Term::Fix(id) => self.fix(w, term, id, None, tail, rec),
            _ => Err(internal(
                origin,
                "a term with no runtime form in a runtime position",
            )),
        }
    }

    /// Hands a value back, or sends it to the exit in tail position.
    fn finish_value(
        &mut self,
        w: &mut Walk<'_>,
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
        w: &mut Walk<'_>,
        ix: Ix,
        origin: Origin,
    ) -> Result<Vec<ValueId>, LowerError> {
        let level = Lvl::of_index(self.scope.depth(), ix)
            .ok_or_else(|| internal(origin, "a variable past its scope"))?;
        let presence = self.scope.presence(level);
        if w.planning() {
            if presence == Some(Presence::Leaves) {
                w.read(level);
            }
            return Ok(Vec::new());
        }
        match w.env.get(level.0 as usize) {
            Some(Some(leaves)) => Ok(leaves.clone()),
            _ if presence == Some(Presence::Empty) => Ok(Vec::new()),
            _ => Err(internal(origin, "a variable whose leaves are not known")),
        }
    }

    /// A global that is not applied: a constant, the address of a named
    /// function, or nothing for what has no runtime form.
    fn global_value(
        &mut self,
        w: &mut Walk<'_>,
        term: TermId,
        global: GlobalId,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let origin = self.origin(term);
        let decl = *self
            .cx
            .signature()
            .global(global)
            .ok_or_else(|| internal(origin, "a global the signature does not hold"))?;
        let ty = self.eval_closed(decl.ty, origin)?;
        match (decl.kind, &ty) {
            (GlobalKind::Axiom, _) => self.finish_value(w, tail, Vec::new(), origin),
            (GlobalKind::Def, _) if self.erased(global) => {
                self.finish_value(w, tail, Vec::new(), origin)
            }
            (_, Value::Pi(pi, _)) => {
                if decl.kind == GlobalKind::Extern {
                    return Err(internal(origin, "an extern used as a function value"));
                }
                let func = match &mut w.out {
                    Out::Plan(leaves) => {
                        let depth = self.scope.depth();
                        let arity = self.cx.store().telescope_len(pi.telescope);
                        let fresh: Vec<Value> = (0..arity)
                            .map(|place| Value::var(Lvl(depth.0.saturating_add(place))))
                            .collect();
                        let instance = self.instances.instance_of(
                            self.cx,
                            self.levels,
                            &self.scope,
                            global,
                            &fresh,
                            &[],
                        )?;
                        let printer = self.printer();
                        let number =
                            self.instances
                                .enter(self.cx, printer, instance.clone(), origin)?;
                        let declared = self.declare(leaves, number, &instance)?;
                        let func = self.address_of(leaves, &declared, origin)?;
                        w.tape.push(Fact::Address(func));
                        func
                    }
                    Out::Emit(_) => match w.take(origin)? {
                        Fact::Address(func) => func,
                        _ => return Err(disagree(origin)),
                    },
                };
                let leaves = w.one(Op::ConstCode(func), origin)?;
                self.finish_value(w, tail, leaves, origin)
            }
            _ => self.call_global(w, term, global, Range::empty(), tail, rec),
        }
    }

    /// A call: of a global, of a constructor, of a `loop` or a local
    /// function, of the name of one, or through a function value.
    fn app(
        &mut self,
        w: &mut Walk<'_>,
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
            Term::Global(global) => self.call_global(w, term, global, args, tail, rec),
            Term::Ctor(ctor) => self.ctor(w, term, ctor, args, tail, rec),
            Term::Fix(id) => self.fix(w, head, id, Some(args), tail, rec),
            Term::Var(ix) => {
                let level = Lvl::of_index(self.scope.depth(), ix)
                    .ok_or_else(|| internal(origin, "a variable past its scope"))?;
                match w.self_call(level) {
                    Some(call) => self.call_self(w, call, args, origin, tail, rec),
                    None => self.call_code(w, term, head, args, tail, rec),
                }
            }
            _ => self.call_code(w, term, head, args, tail, rec),
        }
    }

    /// A call of a global: an instance of a definition, an extern, or an
    /// axiom or an erased definition, which produce nothing.
    fn call_global(
        &mut self,
        w: &mut Walk<'_>,
        term: TermId,
        global: GlobalId,
        args: Range<TermId>,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let origin = self.origin(term);
        let kind = self
            .cx
            .signature()
            .global(global)
            .map(|decl| decl.kind)
            .ok_or_else(|| internal(origin, "a global the signature does not hold"))?;
        match kind {
            GlobalKind::Extern => self.call_extern(w, global, args, origin, tail, rec),
            GlobalKind::Axiom => self.call_nothing(w, global, args, origin, tail, rec),
            GlobalKind::Def if self.erased(global) => {
                self.finish_value(w, tail, Vec::new(), origin)
            }
            GlobalKind::Def => self.call_instance(w, global, args, origin, tail, rec),
        }
    }

    /// A call of an axiom: it produces nothing (`lang.md` 5), and its
    /// arguments are lowered for what they do.
    fn call_nothing(
        &mut self,
        w: &mut Walk<'_>,
        global: GlobalId,
        args: Range<TermId>,
        origin: Origin,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let presences = if w.planning() {
            let (pi, _) = self.global_pi(global, origin)?;
            let presences = match &pi {
                Some(pi) => call_presences(
                    self.cx,
                    self.levels,
                    &Callee::Function {
                        pi,
                        depth: self.scope.depth(),
                    },
                )?,
                None => Vec::new(),
            };
            w.tape.push(Fact::Presences(presences.clone()));
            presences
        } else {
            match w.take(origin)? {
                Fact::Presences(presences) => presences,
                _ => return Err(disagree(origin)),
            }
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
        w: &mut Walk<'_>,
        global: GlobalId,
        args: Range<TermId>,
        origin: Origin,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let terms = self.cx.store().terms(args).to_vec();
        let (func, presences, results, cycle) = if w.planning() {
            let closures = self.arg_closures(w, global, &terms, origin, rec)?;
            let values = self.values_here(&terms, origin)?;
            let instance = self.instances.instance_of(
                self.cx,
                self.levels,
                &self.scope,
                global,
                &values,
                &closures,
            )?;
            let printer = self.printer();
            let number = self
                .instances
                .enter(self.cx, printer, instance.clone(), origin)?;
            let Out::Plan(leaves) = &mut w.out else {
                return Err(disagree(origin));
            };
            let declared = self.declare(leaves, number, &instance)?;
            w.tape.push(Fact::Call {
                func: declared.func,
                presences: declared.presences.clone(),
                results: declared.results.clone(),
                cycle: declared.cycle,
            });
            (
                declared.func,
                declared.presences,
                declared.results,
                declared.cycle,
            )
        } else {
            match w.take(origin)? {
                Fact::Call {
                    func,
                    presences,
                    results,
                    cycle,
                } => (func, presences, results, cycle),
                _ => return Err(disagree(origin)),
            }
        };
        let lowered = self.lower_args(w, args, &presences, origin, rec)?;
        if !w.live {
            return Ok(Vec::new());
        }
        let flat: Vec<ValueId> = lowered.into_iter().flatten().collect();
        let tail_call = match tail {
            Tail::To(exit) => {
                w.returns(exit) && cycle.is_some() && w.cycle == cycle && w.results == results
            }
            Tail::No => false,
        };
        if tail_call {
            w.end(End::TailCall { func, args: flat }, origin)?;
            return Ok(Vec::new());
        }
        let leaves = w.op(Op::Call { func, args: flat }, origin)?;
        self.finish_value(w, tail, leaves, origin)
    }

    /// The closure of each argument that is a lambda or a local function in
    /// a runtime position of the callee's type: the function is built now,
    /// so that the instance knows what it captures.
    fn arg_closures(
        &mut self,
        w: &mut Walk<'_>,
        global: GlobalId,
        terms: &[TermId],
        origin: Origin,
        rec: u32,
    ) -> Result<Vec<Option<ClosureKey>>, LowerError> {
        let mut closures = vec![None; terms.len()];
        let wanted = terms.iter().any(|term| {
            matches!(
                self.cx.store().term(*term),
                Some(Term::Lam(..) | Term::Fix(_))
            )
        });
        if !wanted {
            return Ok(closures);
        }
        let (Some(pi), _) = self.global_pi(global, origin)? else {
            return Ok(closures);
        };
        let presences = call_presences(
            self.cx,
            self.levels,
            &Callee::Function {
                pi: &pi,
                depth: self.scope.depth(),
            },
        )?;
        for ((term, presence), slot) in terms.iter().zip(presences.iter()).zip(closures.iter_mut())
        {
            if *presence == Presence::Erased {
                continue;
            }
            *slot = self.closure_of_term(w, *term, rec)?;
        }
        Ok(closures)
    }

    /// The closure a function value is, when the walk knows it: a lambda or
    /// a local function, built now, or a variable bound to one. `None` when
    /// the term is no function the walk builds.
    fn closure_of_term(
        &mut self,
        w: &mut Walk<'_>,
        term: TermId,
        rec: u32,
    ) -> Result<Option<ClosureKey>, LowerError> {
        let origin = self.origin(term);
        match self.cx.store().term(term) {
            Some(Term::Var(ix)) => {
                let level = Lvl::of_index(self.scope.depth(), ix)
                    .ok_or_else(|| internal(origin, "a variable past its scope"))?;
                Ok(Some(
                    self.scope
                        .closure(level)
                        .cloned()
                        .unwrap_or(ClosureKey::Named),
                ))
            }
            Some(Term::Lam(..)) => Ok(Some(self.build_closed(w, term, rec)?.key)),
            Some(Term::Fix(id)) if self.fix_kind(id, origin)? == FixKind::Function => {
                Ok(Some(self.build_closed(w, term, rec)?.key))
            }
            _ => Ok(None),
        }
    }

    /// LUS6007: a function value put in a field, a result, the value of a
    /// `match` or a state of a `loop` is a code address there, so it may
    /// not be a lambda with runtime captures (`lang.md` 5). A parameter of
    /// function type is refused at an instance where it was given one. Any
    /// other function value, a named function or a call's result, is a code
    /// address already.
    fn check_stored(
        &mut self,
        w: &mut Walk<'_>,
        term: TermId,
        place: Origin,
        rec: u32,
    ) -> Result<(), LowerError> {
        let Some(ClosureKey::Lambda {
            term: body, origin, ..
        }) = self.closure_of_term(w, term, rec)?
        else {
            return Ok(());
        };
        let (captures, names) = self.lambda_captures.get(&body).cloned().unwrap_or_default();
        Err(LowerError::CapturesStored {
            origin,
            captures,
            names,
            place,
        })
    }

    /// The function of a lambda or of a local function met in the planning
    /// pass: built once, the first time it is asked for.
    fn build_closed(
        &mut self,
        w: &mut Walk<'_>,
        term: TermId,
        rec: u32,
    ) -> Result<Closed, LowerError> {
        if let Some(found) = w.built.get(&term) {
            return Ok(found.clone());
        }
        let origin = self.origin(term);
        let Out::Plan(leaves) = &mut w.out else {
            return Err(disagree(origin));
        };
        let closed = self.closed_job(leaves, term, rec)?;
        w.built.insert(term, closed.clone());
        Ok(closed)
    }

    /// A lambda or a local function as a value: its address, then the
    /// leaves of what it captures (`lang.md` 5).
    fn closure_value(
        &mut self,
        w: &mut Walk<'_>,
        term: TermId,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let origin = self.origin(term);
        let (func, captures) = if w.planning() {
            let closed = self.build_closed(w, term, rec)?;
            for level in &closed.captures {
                if self.scope.presence(*level) == Some(Presence::Leaves) {
                    w.read(*level);
                }
            }
            w.tape.push(Fact::Lambda {
                func: closed.address,
                captures: closed.captures.clone(),
            });
            (closed.address, closed.captures)
        } else {
            match w.take(origin)? {
                Fact::Lambda { func, captures } => (func, captures),
                _ => return Err(disagree(origin)),
            }
        };
        let mut leaves = w.one(Op::ConstCode(func), origin)?;
        if !w.planning() {
            for level in captures {
                match w.env.get(level.0 as usize) {
                    Some(Some(found)) => leaves.extend(found.iter().copied()),
                    _ => return Err(internal(origin, "a capture whose leaves are not known")),
                }
            }
        }
        Ok(leaves)
    }

    /// A call of an extern: an instruction of the table, or a C symbol.
    fn call_extern(
        &mut self,
        w: &mut Walk<'_>,
        global: GlobalId,
        args: Range<TermId>,
        origin: Origin,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let terms = self.cx.store().terms(args).to_vec();
        let (plan, presences, ended) = if w.planning() {
            let values = self.values_here(&terms, origin)?;
            let (pi, ty) = self.global_pi(global, origin)?;
            let depth = self.scope.depth();
            let (presences, extern_args, result) = match &pi {
                Some(pi) => {
                    let presences =
                        call_presences(self.cx, self.levels, &Callee::Function { pi, depth })?;
                    let opened = lus_core::eval::open_telescope(self.cx, pi, &values, 0)
                        .map_err(|error| core_error(origin, error))?;
                    let extern_args: Vec<ExternArg> = opened
                        .into_iter()
                        .zip(presences.iter())
                        .zip(values.iter())
                        .map(|((binder, presence), value)| ExternArg {
                            presence: *presence,
                            ty: binder.ty,
                            value: Some(value.clone()),
                        })
                        .collect();
                    let result = close_body(self.cx, pi, &values, 0)
                        .map_err(|error| core_error(origin, error))?;
                    (presences, extern_args, result)
                }
                None => (Vec::new(), Vec::new(), ty),
            };
            let call = ExternCall {
                extern_id: global,
                origin,
                depth,
                args: &extern_args,
                result: &result,
            };
            let Out::Plan(leaves) = &mut w.out else {
                return Err(disagree(origin));
            };
            let plan = self
                .externs
                .plan(self.cx, self.levels, self.names, leaves, &call)?;
            let ended = self.externs.row(global) == Some(Row::Exit);
            w.tape.push(Fact::Extern {
                plan: plan.clone(),
                presences: presences.clone(),
                ended,
            });
            (plan, presences, ended)
        } else {
            match w.take(origin)? {
                Fact::Extern {
                    plan,
                    presences,
                    ended,
                } => (plan, presences, ended),
                _ => return Err(disagree(origin)),
            }
        };
        let lowered = self.lower_args(w, args, &presences, origin, rec)?;
        if !w.live {
            return Ok(Vec::new());
        }
        if w.planning() {
            if ended {
                w.live = false;
                return Ok(Vec::new());
            }
            return self.finish_value(w, tail, Vec::new(), origin);
        }
        let at = w.block.ok_or_else(|| disagree(origin))?;
        let done = {
            let function = w.builder(origin)?;
            plan.emit(function, at, &lowered)?
        };
        if done.ended != ended {
            return Err(disagree(origin));
        }
        if done.ended {
            w.live = false;
            w.block = None;
            return Ok(Vec::new());
        }
        w.block = Some(done.block);
        self.finish_value(w, tail, done.leaves, origin)
    }

    /// The arguments of a call, each by what its binder is: an erased one is
    /// not lowered, one with no size is lowered for what it does and gives
    /// no leaf.
    fn lower_args(
        &mut self,
        w: &mut Walk<'_>,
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
            let leaves = match presence {
                Presence::Erased => Vec::new(),
                Presence::Empty => {
                    self.lower(w, *term, Tail::No, rec)?;
                    Vec::new()
                }
                Presence::Leaves => self.lower(w, *term, Tail::No, rec)?,
            };
            out.push(leaves);
        }
        Ok(out)
    }

    /// A call through a function value: its address and its captures, then
    /// the arguments (`lang.md` 5).
    fn call_code(
        &mut self,
        w: &mut Walk<'_>,
        term: TermId,
        head: TermId,
        args: Range<TermId>,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let origin = self.origin(term);
        let (params, results, presences) = if w.planning() {
            let ty = self.type_here(head, origin)?;
            let Value::Pi(pi, _) = ty else {
                return Err(internal(origin, "a call of a value that is no function"));
            };
            let depth = self.scope.depth();
            let presences =
                call_presences(self.cx, self.levels, &Callee::Function { pi: &pi, depth })?;
            let key = self
                .closure_of_term(w, head, rec)?
                .unwrap_or(ClosureKey::Named);
            let Out::Plan(leaves) = &mut w.out else {
                return Err(disagree(origin));
            };
            let captured = self.closure_leaves(leaves, &key, origin, 0)?;
            let mut params: Vec<Ty> = captured.into_iter().skip(1).collect();
            let fields = open_fields(self.cx, self.levels, pi.telescope, pi.env.clone(), depth)
                .map_err(|error| core_error(origin, error))?;
            let above = fields
                .last()
                .map_or(depth, |last| Lvl(last.level.0.saturating_add(1)));
            let fresh: Vec<Value> = fields.iter().map(|field| Value::var(field.level)).collect();
            for field in &fields {
                if field.presence == Presence::Leaves {
                    params.extend(self.leaves_of(leaves, above, &field.ty, origin)?);
                }
            }
            let result =
                close_body(self.cx, &pi, &fresh, 0).map_err(|error| core_error(origin, error))?;
            let results = self.leaves_of(leaves, above, &result, origin)?;
            w.tape.push(Fact::Code {
                params: params.clone(),
                results: results.clone(),
                presences: presences.clone(),
            });
            (params, results, presences)
        } else {
            match w.take(origin)? {
                Fact::Code {
                    params,
                    results,
                    presences,
                } => (params, results, presences),
                _ => return Err(disagree(origin)),
            }
        };
        let callee = self.lower(w, head, Tail::No, rec)?;
        if !w.live {
            return Ok(Vec::new());
        }
        let lowered = self.lower_args(w, args, &presences, origin, rec)?;
        if !w.live {
            return Ok(Vec::new());
        }
        if w.planning() {
            return self.finish_value(w, tail, Vec::new(), origin);
        }
        let Some((code, captures)) = callee.split_first() else {
            return Err(internal(origin, "a function value with no address"));
        };
        let mut flat: Vec<ValueId> = captures.to_vec();
        flat.extend(lowered.into_iter().flatten());
        let leaves = w.op(
            Op::CallCode {
                code: *code,
                params,
                results,
                args: flat,
            },
            origin,
        )?;
        self.finish_value(w, tail, leaves, origin)
    }

    /// A call of the name of a `loop` or of a local function, inside its
    /// body: a jump to the loop's header, or a call of the function.
    fn call_self(
        &mut self,
        w: &mut Walk<'_>,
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
                place,
            } => {
                if tail == Tail::No {
                    return Err(internal(
                        origin,
                        "a loop's name called out of tail position",
                    ));
                }
                if w.planning() {
                    self.check_states(w, args, &presences, place, rec)?;
                }
                let lowered = self.lower_args(w, args, &presences, origin, rec)?;
                if !w.live {
                    return Ok(Vec::new());
                }
                check_sizes(w, &lowered, &sizes, origin)?;
                if w.planning() {
                    w.live = false;
                    return Ok(Vec::new());
                }
                let to = header.ok_or_else(|| disagree(origin))?;
                w.end(
                    End::Jump {
                        to,
                        args: lowered.into_iter().flatten().collect(),
                    },
                    origin,
                )?;
                Ok(Vec::new())
            }
            SelfCall::Function {
                func,
                presences,
                captures,
                cycle,
                results,
            } => {
                let lowered = self.lower_args(w, args, &presences, origin, rec)?;
                if !w.live {
                    return Ok(Vec::new());
                }
                let tail_call = match tail {
                    Tail::To(exit) => {
                        w.returns(exit)
                            && cycle.is_some()
                            && w.cycle == cycle
                            && w.results == results
                    }
                    Tail::No => false,
                };
                if w.planning() {
                    if tail_call {
                        w.live = false;
                        return Ok(Vec::new());
                    }
                    return self.finish_value(w, tail, Vec::new(), origin);
                }
                let func = func.ok_or_else(|| disagree(origin))?;
                let mut flat = Vec::new();
                for level in &captures {
                    match w.env.get(level.0 as usize) {
                        Some(Some(found)) => flat.extend(found.iter().copied()),
                        _ => return Err(internal(origin, "a capture whose leaves are not known")),
                    }
                }
                flat.extend(lowered.into_iter().flatten());
                if tail_call {
                    w.end(End::TailCall { func, args: flat }, origin)?;
                    return Ok(Vec::new());
                }
                let leaves = w.op(Op::Call { func, args: flat }, origin)?;
                self.finish_value(w, tail, leaves, origin)
            }
        }
    }

    /// A constructor applied to the parameters of its type and its fields:
    /// the leaves of the fields that exist, or a `Make` of its variant.
    fn ctor(
        &mut self,
        w: &mut Walk<'_>,
        term: TermId,
        ctor: lus_core::ids::CtorId,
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
                self.cx.store().telescope_len(type_decl.params) as usize,
                type_decl.ctors.len() >= 2,
            )
        };
        let terms = self.cx.store().terms(args).to_vec();
        let fields = self.cx.store().telescope_len(decl.fields) as usize;
        if terms.len() != arity.saturating_add(fields) {
            return Err(internal(origin, "a constructor not given every argument"));
        }
        let (make, presences, sizes) = if w.planning() {
            let params_terms = terms.get(..arity).unwrap_or(&[]);
            let params = self.values_here(params_terms, origin)?;
            let depth = self.scope.depth();
            let fields = open_fields(
                self.cx,
                self.levels,
                decl.fields,
                Env::empty().extend(params),
                depth,
            )
            .map_err(|error| core_error(origin, error))?;
            let presences: Vec<Presence> = fields.iter().map(|field| field.presence).collect();
            let places = self.field_places(decl.fields, origin)?;
            for ((term, presence), place) in terms
                .iter()
                .skip(arity)
                .zip(presences.iter())
                .zip(places.iter())
            {
                if *presence == Presence::Leaves {
                    self.check_stored(w, *term, *place, rec)?;
                }
            }
            let ty = self.type_here(term, origin)?;
            let Out::Plan(leaves) = &mut w.out else {
                return Err(disagree(origin));
            };
            let tys = self.leaves_of(leaves, depth, &ty, origin)?;
            let make = match tys.as_slice() {
                [Ty::Variant(id)] if several => Some((*id, decl.number)),
                _ => None,
            };
            let sizes = self.field_sizes(leaves, &fields, depth, origin)?;
            w.tape.push(Fact::Ctor {
                make,
                presences: presences.clone(),
                sizes: sizes.clone(),
            });
            (make, presences, sizes)
        } else {
            match w.take(origin)? {
                Fact::Ctor {
                    make,
                    presences,
                    sizes,
                } => (make, presences, sizes),
                _ => return Err(disagree(origin)),
            }
        };
        let mut all = vec![Presence::Erased; arity];
        all.extend(presences);
        let lowered = self.lower_args(w, args, &all, origin, rec)?;
        if !w.live {
            return Ok(Vec::new());
        }
        let own = lowered.get(arity..).unwrap_or(&[]);
        check_sizes(w, own, &sizes, origin)?;
        let flat: Vec<ValueId> = lowered.into_iter().flatten().collect();
        let leaves = match make {
            Some((variant, number)) => w.one(
                Op::Make {
                    variant,
                    ctor: number,
                    fields: flat,
                },
                origin,
            )?,
            None => flat,
        };
        self.finish_value(w, tail, leaves, origin)
    }

    /// A tuple: the leaves of its fields that exist.
    fn tuple(
        &mut self,
        w: &mut Walk<'_>,
        ty: TermId,
        fields: Range<TermId>,
        origin: Origin,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let (presences, sizes) = if w.planning() {
            let value = self.value_here(ty, origin)?;
            let forced = force(self.cx, value).map_err(|error| core_error(origin, error))?;
            let Value::TupleTy(closure, _) = forced else {
                return Err(internal(origin, "a tuple whose type is no tuple type"));
            };
            let depth = self.scope.depth();
            let opened = open_fields(
                self.cx,
                self.levels,
                closure.telescope,
                closure.env.clone(),
                depth,
            )
            .map_err(|error| core_error(origin, error))?;
            let presences: Vec<Presence> = opened.iter().map(|field| field.presence).collect();
            let terms = self.cx.store().terms(fields).to_vec();
            for (term, presence) in terms.iter().zip(presences.iter()) {
                if *presence == Presence::Leaves {
                    self.check_stored(w, *term, origin, rec)?;
                }
            }
            let Out::Plan(leaves) = &mut w.out else {
                return Err(disagree(origin));
            };
            let sizes = self.field_sizes(leaves, &opened, depth, origin)?;
            w.tape.push(Fact::Tuple {
                presences: presences.clone(),
                sizes: sizes.clone(),
            });
            (presences, sizes)
        } else {
            match w.take(origin)? {
                Fact::Tuple { presences, sizes } => (presences, sizes),
                _ => return Err(disagree(origin)),
            }
        };
        let lowered = self.lower_args(w, fields, &presences, origin, rec)?;
        if !w.live {
            return Ok(Vec::new());
        }
        check_sizes(w, &lowered, &sizes, origin)?;
        let flat = lowered.into_iter().flatten().collect();
        self.finish_value(w, tail, flat, origin)
    }

    /// A field: its leaves among the record's, or on a `Ptr` the address of
    /// the field (`lang.md` 5 and 2.10).
    fn proj(
        &mut self,
        w: &mut Walk<'_>,
        base: TermId,
        field: u32,
        origin: Origin,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let fact = if w.planning() {
            let fact = self.plan_proj(w, base, field, origin)?;
            w.tape.push(fact.clone());
            fact
        } else {
            w.take(origin)?
        };
        let lowered = self.lower(w, base, Tail::No, rec)?;
        if !w.live {
            return Ok(Vec::new());
        }
        if w.planning() {
            return self.finish_value(w, tail, Vec::new(), origin);
        }
        let leaves = match fact {
            Fact::Select { start, len } => lowered
                .get(start..start.saturating_add(len))
                .map(<[ValueId]>::to_vec)
                .ok_or_else(|| internal(origin, "a field past the leaves of its record"))?,
            Fact::FieldAddr(at) => {
                let [base] = lowered.as_slice() else {
                    return Err(internal(origin, "an address that is not one leaf"));
                };
                match at {
                    Some((of, field)) => w.one(
                        Op::FieldAddr {
                            base: *base,
                            of,
                            field,
                        },
                        origin,
                    )?,
                    None => vec![*base],
                }
            }
            Fact::NoField => Vec::new(),
            _ => return Err(disagree(origin)),
        };
        self.finish_value(w, tail, leaves, origin)
    }

    fn plan_proj(
        &mut self,
        w: &mut Walk<'_>,
        base: TermId,
        field: u32,
        origin: Origin,
    ) -> Result<Fact, LowerError> {
        let ty = self.type_here(base, origin)?;
        let depth = self.scope.depth();
        let Out::Plan(leaves) = &mut w.out else {
            return Err(disagree(origin));
        };
        match memory_of(self.cx, &ty) {
            Some(Memory::Pointer(record)) => {
                let lay = leaves
                    .lay_of(self.cx, self.levels, self.names, depth, &record)
                    .map_err(|error| self.leaf_error(error, origin, depth, &record))?;
                match lay {
                    Lay::Struct(of) => {
                        let index = leaves
                            .field_index(self.cx, self.levels, self.names, depth, &record, field)
                            .map_err(|error| self.leaf_error(error, origin, depth, &record))?
                            .ok_or_else(|| internal(origin, "a path to a field with no cell"))?;
                        Ok(Fact::FieldAddr(Some((of, index))))
                    }
                    Lay::Leaf(_) | Lay::Array { .. } => Ok(Fact::FieldAddr(None)),
                }
            }
            Some(Memory::Permission(_)) => Ok(Fact::NoField),
            None => {
                let fields = self.record_fields(&ty, depth, origin)?;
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
                        return Ok(Fact::Select { start, len: size });
                    }
                    start = start.saturating_add(size);
                }
                Err(internal(origin, "a field past the end of its record"))
            }
        }
    }

    /// How many leaves each field of a constructor or a tuple has by its
    /// type: none for a field that does not exist.
    fn field_sizes(
        &mut self,
        leaves: &mut Leaves,
        fields: &[super::erase::Field],
        depth: Lvl,
        origin: Origin,
    ) -> Result<Vec<usize>, LowerError> {
        let above = fields
            .last()
            .map_or(depth, |last| Lvl(last.level.0.saturating_add(1)));
        let mut sizes = Vec::with_capacity(fields.len());
        for field in fields {
            sizes.push(if field.presence == Presence::Leaves {
                self.leaves_of(leaves, above, &field.ty, origin)?.len()
            } else {
                0
            });
        }
        Ok(sizes)
    }

    /// Where each field of a constructor is declared: the type written for
    /// it.
    fn field_places(
        &self,
        telescope: lus_core::ids::TelescopeId,
        origin: Origin,
    ) -> Result<Vec<Origin>, LowerError> {
        let binders = self
            .cx
            .store()
            .telescope(telescope)
            .ok_or_else(|| internal(origin, "a telescope the store does not hold"))?;
        Ok(binders
            .iter()
            .map(|binder| self.origin(binder.ty))
            .collect())
    }

    /// The fields of a record type, a tuple type or a type of one
    /// constructor, opened over fresh variables.
    fn record_fields(
        &mut self,
        ty: &Value,
        depth: Lvl,
        origin: Origin,
    ) -> Result<Vec<super::erase::Field>, LowerError> {
        let fail = |error| core_error(origin, error);
        match ty {
            Value::TupleTy(closure, _) => open_fields(
                self.cx,
                self.levels,
                closure.telescope,
                closure.env.clone(),
                depth,
            )
            .map_err(fail),
            Value::TypeCon(id, args) => {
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
                let arity = self.cx.store().telescope_len(decl.params) as usize;
                let fields = self
                    .cx
                    .signature()
                    .ctor(*only)
                    .ok_or_else(|| internal(origin, "a constructor the signature does not hold"))?
                    .fields;
                let params = args.get(..arity).unwrap_or(&[]).to_vec();
                open_fields(
                    self.cx,
                    self.levels,
                    fields,
                    Env::empty().extend(params),
                    depth,
                )
                .map_err(fail)
            }
            _ => Err(internal(origin, "a field of a value that is no record")),
        }
    }

    /// A binding: its value lowered when it is named at runtime, then the
    /// body with the name bound to its leaves.
    fn lower_let(
        &mut self,
        w: &mut Walk<'_>,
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
        let (presence, mark, closure) = if w.planning() {
            let presence =
                let_presence(self.cx, self.levels, self.info, self.scope.depth(), id, &ty)?;
            let mark = self
                .info
                .let_marks
                .get(id.index() as usize)
                .copied()
                .ok_or_else(|| internal(origin, "a binding usage gave no mark"))?;
            let forced = force(self.cx, ty.clone()).map_err(|error| core_error(origin, error))?;
            let closure = if presence == Presence::Leaves && matches!(forced, Value::Pi(_, _)) {
                Some(
                    self.closure_of_term(w, data.value, rec)?
                        .unwrap_or(ClosureKey::Named),
                )
            } else {
                None
            };
            w.tape.push(Fact::Let {
                presence,
                mark,
                closure: closure.clone(),
            });
            (presence, mark, closure)
        } else {
            match w.take(origin)? {
                Fact::Let {
                    presence,
                    mark,
                    closure,
                } => (presence, mark, closure),
                _ => return Err(disagree(origin)),
            }
        };
        let leaves = match presence {
            Presence::Erased => None,
            Presence::Empty => {
                self.lower(w, data.value, Tail::No, rec)?;
                Some(Vec::new())
            }
            Presence::Leaves => Some(self.lower(w, data.value, Tail::No, rec)?),
        };
        if !w.live {
            return Ok(Vec::new());
        }
        let len = self.scope.len();
        let level = match closure {
            Some(key) => self.scope.bind_closure(ty, mark, presence, key),
            None => {
                let value = self.value_here(data.value, origin)?;
                self.scope.define(ty, value, presence)
            }
        };
        self.origins.insert(level.0, origin);
        self.binder_names.insert(level.0, data.name);
        w.bind(level, leaves);
        let body = self.lower(w, data.body, tail, rec);
        self.scope.truncate(len);
        body
    }

    /// A `match`, by its kind (`lang.md` 5 and 1.3 rule 5).
    fn lower_match(
        &mut self,
        w: &mut Walk<'_>,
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
        let kind = if w.planning() {
            let kind = match_kind(self.cx, self.levels, &mut self.scope, &data)?;
            w.tape.push(Fact::Kind(kind));
            kind
        } else {
            match w.take(origin)? {
                Fact::Kind(kind) => kind,
                _ => return Err(disagree(origin)),
            }
        };
        match kind {
            MatchKind::Switch => self.switch(w, &data, origin, tail, rec),
            MatchKind::Refuted => {
                self.scrutinee(w, data.scrutinee, rec)?;
                if w.live {
                    w.end(End::Unreachable, origin)?;
                }
                Ok(Vec::new())
            }
            MatchKind::OneBranch => {
                let leaves = self.scrutinee(w, data.scrutinee, rec)?;
                if !w.live {
                    return Ok(Vec::new());
                }
                let branches = self.cx.store().branches(data.branches).to_vec();
                match (branches.first(), data.default) {
                    (Some(branch), _) => {
                        self.branch(w, &data, branch, Some(leaves), origin, tail, rec)
                    }
                    (None, Some(default)) => self.lower(w, default, tail, rec),
                    (None, None) => Err(internal(origin, "a match of one branch with none")),
                }
            }
            MatchKind::OneOf(ctor) => {
                self.scrutinee(w, data.scrutinee, rec)?;
                if !w.live {
                    return Ok(Vec::new());
                }
                let branches = self.cx.store().branches(data.branches).to_vec();
                match (
                    branches.iter().find(|branch| branch.ctor == Some(ctor)),
                    data.default,
                ) {
                    (Some(branch), _) => {
                        self.branch(w, &data, branch, Some(Vec::new()), origin, tail, rec)
                    }
                    (None, Some(default)) => self.lower(w, default, tail, rec),
                    (None, None) => {
                        Err(internal(origin, "the constructor that fits has no branch"))
                    }
                }
            }
        }
    }

    /// The scrutinee of a `match` that is no switch: lowered for its leaves
    /// and what it does, unless it holds nothing to read, a path rooted at an
    /// erased binder, which a runtime `match` takes apart without reading
    /// (`lang.md` 1.3 rule 5).
    fn scrutinee(
        &mut self,
        w: &mut Walk<'_>,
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
        w: &mut Walk<'_>,
        data: &lus_core::term::MatchData,
        branch: &lus_core::term::BranchData,
        leaves: Option<Vec<ValueId>>,
        origin: Origin,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let entered = self
            .scope
            .enter_branch(self.cx, self.levels, data, branch)?;
        let fields = entered.fields.clone();
        let names = self.branch_names(branch, fields.len());
        for ((level, _), name) in fields.iter().zip(names) {
            match name {
                Some(name) => self.binder_names.insert(level.0, name),
                None => self.binder_names.remove(&level.0),
            };
        }
        let result = self.branch_body(w, &fields, leaves, branch.body, origin, tail, rec);
        self.scope.leave_branch(self.cx, entered);
        result
    }

    /// The name of each field of a branch: as its pattern names it, or as
    /// its constructor declares it when the pattern gives none.
    fn branch_names(&self, branch: &lus_core::term::BranchData, count: usize) -> Vec<Option<Name>> {
        let written = self.cx.store().names(branch.names);
        let declared: Vec<Name> = branch
            .ctor
            .and_then(|ctor| self.cx.signature().ctor(ctor))
            .and_then(|decl| self.cx.store().telescope(decl.fields))
            .map(|binders| binders.iter().map(|binder| binder.name).collect())
            .unwrap_or_default();
        (0..count)
            .map(|place| written.get(place).or_else(|| declared.get(place)).copied())
            .collect()
    }

    #[allow(clippy::too_many_arguments)]
    fn branch_body(
        &mut self,
        w: &mut Walk<'_>,
        fields: &[(Lvl, Class)],
        leaves: Option<Vec<ValueId>>,
        body: TermId,
        origin: Origin,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let sizes = self.field_leaves(w, fields, origin)?;
        for (level, _) in fields {
            self.origins.insert(level.0, origin);
        }
        if !w.planning() {
            let leaves = leaves.unwrap_or_default();
            let total: usize = sizes.iter().map(Vec::len).sum();
            if total != leaves.len() {
                return Err(internal(
                    origin,
                    "a branch whose fields have other leaves than its scrutinee",
                ));
            }
            let mut rest = leaves.as_slice();
            for ((level, _), tys) in fields.iter().zip(sizes.iter()) {
                let presence = self.scope.presence(*level).unwrap_or(Presence::Erased);
                w.bind(*level, split(&mut rest, tys.len(), presence, origin)?);
            }
        }
        self.lower(w, body, tail, rec)
    }

    /// The leaves of each field of the branch the scope is in.
    fn field_leaves(
        &mut self,
        w: &mut Walk<'_>,
        fields: &[(Lvl, Class)],
        origin: Origin,
    ) -> Result<Vec<Vec<Ty>>, LowerError> {
        if !w.planning() {
            return match w.take(origin)? {
                Fact::Fields(sizes) => Ok(sizes),
                _ => Err(disagree(origin)),
            };
        }
        let depth = self.scope.depth();
        let Out::Plan(leaves) = &mut w.out else {
            return Err(disagree(origin));
        };
        let mut sizes = Vec::with_capacity(fields.len());
        for (level, _) in fields {
            if self.scope.presence(*level) != Some(Presence::Leaves) {
                sizes.push(Vec::new());
                continue;
            }
            sizes.push(self.level_leaves(leaves, *level, depth, origin)?);
        }
        w.tape.push(Fact::Fields(sizes.clone()));
        Ok(sizes)
    }

    /// A `match` on a variant: a switch on its tag, one block for each
    /// branch, and the branches meeting in a block unless the `match` is in
    /// tail position.
    fn switch(
        &mut self,
        w: &mut Walk<'_>,
        data: &lus_core::term::MatchData,
        origin: Origin,
        tail: Tail,
        rec: u32,
    ) -> Result<Vec<ValueId>, LowerError> {
        let fact = if w.planning() {
            let fact = self.plan_switch(w, data, origin, tail)?;
            w.tape.push(fact.clone());
            fact
        } else {
            w.take(origin)?
        };
        let Fact::Switch {
            arms,
            defaults,
            join,
        } = fact
        else {
            return Err(disagree(origin));
        };
        let tag = self.lower(w, data.scrutinee, Tail::No, rec)?;
        if !w.live {
            return Ok(Vec::new());
        }
        let exit = match (tail, join) {
            (Tail::To(exit), None) => exit,
            (Tail::No, Some(types)) => w.join(types, origin),
            _ => return Err(disagree(origin)),
        };
        // The blocks of the arms, made before the switch that reaches them.
        let mut arm_blocks = Vec::with_capacity(arms.len());
        let mut edges = Vec::with_capacity(defaults.len());
        let mut default_block = None;
        if !w.planning() {
            for (_, params) in &arms {
                arm_blocks.push(w.new_block(params, origin)?);
            }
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
            for edge in &edges {
                w.resume(Some(*edge), origin)?;
                let to = default_block.ok_or_else(|| disagree(origin))?;
                w.end(
                    End::Jump {
                        to,
                        args: Vec::new(),
                    },
                    origin,
                )?;
            }
        } else {
            w.live = false;
        }
        let branches = self.cx.store().branches(data.branches).to_vec();
        if branches.len() != arms.len() {
            return Err(disagree(origin));
        }
        for (place, branch) in branches.iter().enumerate() {
            let (block, params) = match arm_blocks.get(place) {
                Some((block, params)) => (Some(*block), Some(params.clone())),
                None => (None, None),
            };
            w.resume(block, origin)?;
            self.branch(w, data, branch, params, origin, Tail::To(exit), rec)?;
        }
        if !defaults.is_empty() {
            let default = data
                .default
                .ok_or_else(|| internal(origin, "a switch with no catch-all to go to"))?;
            w.resume(default_block, origin)?;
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

    fn plan_switch(
        &mut self,
        w: &mut Walk<'_>,
        data: &lus_core::term::MatchData,
        origin: Origin,
        tail: Tail,
    ) -> Result<Fact, LowerError> {
        let ty = self.type_here(data.scrutinee, origin)?;
        let depth = self.scope.depth();
        let motive = if tail == Tail::No {
            let scrutinee = self.value_here(data.scrutinee, origin)?;
            let env = self.scope.env().push(scrutinee);
            Some(eval(self.cx, &env, data.motive).map_err(|error| core_error(origin, error))?)
        } else {
            None
        };
        let Out::Plan(leaves) = &mut w.out else {
            return Err(disagree(origin));
        };
        let tys = self.leaves_of(leaves, depth, &ty, origin)?;
        let [Ty::Variant(variant)] = tys.as_slice() else {
            return Err(internal(origin, "a switch on a type that is no variant"));
        };
        let Value::TypeCon(type_con, _) = ty else {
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
        Ok(Fact::Switch {
            arms,
            defaults,
            join,
        })
    }

    /// A `Fix`: a `loop` is a header block and jumps to it; a local function
    /// is a function of its own, called directly or taken as a value.
    fn fix(
        &mut self,
        w: &mut Walk<'_>,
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
                let (func, captures, presences) = if w.planning() {
                    let closed = self.build_closed(w, term, rec)?;

                    for level in &closed.captures {
                        if self.scope.presence(*level) == Some(Presence::Leaves) {
                            w.read(*level);
                        }
                    }
                    let presences = self.fix_presences(id, origin)?;
                    w.tape.push(Fact::Lambda {
                        func: closed.func,
                        captures: closed.captures.clone(),
                    });
                    w.tape.push(Fact::Presences(presences.clone()));
                    (closed.func, closed.captures, presences)
                } else {
                    let (func, captures) = match w.take(origin)? {
                        Fact::Lambda { func, captures } => (func, captures),
                        _ => return Err(disagree(origin)),
                    };
                    let presences = match w.take(origin)? {
                        Fact::Presences(presences) => presences,
                        _ => return Err(disagree(origin)),
                    };
                    (func, captures, presences)
                };
                let lowered = self.lower_args(w, args, &presences, origin, rec)?;
                if !w.live {
                    return Ok(Vec::new());
                }
                if w.planning() {
                    return self.finish_value(w, tail, Vec::new(), origin);
                }
                let mut flat = Vec::new();
                for level in &captures {
                    match w.env.get(level.0 as usize) {
                        Some(Some(found)) => flat.extend(found.iter().copied()),
                        _ => return Err(internal(origin, "a capture whose leaves are not known")),
                    }
                }
                flat.extend(lowered.into_iter().flatten());
                let leaves = w.op(Op::Call { func, args: flat }, origin)?;
                self.finish_value(w, tail, leaves, origin)
            }
        }
    }

    /// LUS6007 for each state of a `loop` that exists, as the loop starts
    /// or goes around: a state is a place where a function is a code address
    /// (`lang.md` 5).
    fn check_states(
        &mut self,
        w: &mut Walk<'_>,
        args: Range<TermId>,
        presences: &[Presence],
        place: Origin,
        rec: u32,
    ) -> Result<(), LowerError> {
        let terms = self.cx.store().terms(args).to_vec();
        for (term, presence) in terms.iter().zip(presences.iter()) {
            if *presence == Presence::Leaves {
                self.check_stored(w, *term, place, rec)?;
            }
        }
        Ok(())
    }

    /// What each binder of a local function is at runtime, where it is
    /// written.
    fn fix_presences(&mut self, id: FixId, origin: Origin) -> Result<Vec<Presence>, LowerError> {
        let data = self
            .cx
            .store()
            .fix_data(id)
            .ok_or_else(|| internal(origin, "a local function the store does not hold"))?;
        let env = self.scope.env().clone();
        let binders = self.open_binders(data.telescope, &env, None, origin)?;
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
        w: &mut Walk<'_>,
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
        let env = self.scope.env().clone();
        let binders = self.open_binders(data.telescope, &env, Some(id), origin)?;
        let (presences, states, join) = if w.planning() {
            let presences: Vec<Presence> =
                binders.iter().map(|(_, _, presence)| *presence).collect();
            let depth = self.scope.depth();
            let above = Lvl(depth.0.saturating_add(count(binders.len())));
            let join = if tail == Tail::No {
                let terms = self.cx.store().terms(args).to_vec();
                let values = self.values_here(&terms, origin)?;
                let result = eval(self.cx, &env.extend(values), data.result)
                    .map_err(|error| core_error(origin, error))?;
                Some(result)
            } else {
                None
            };
            let Out::Plan(leaves) = &mut w.out else {
                return Err(disagree(origin));
            };
            let mut states = Vec::with_capacity(binders.len());
            for (ty, _, presence) in &binders {
                states.push(if *presence == Presence::Leaves {
                    self.leaves_of(leaves, above, ty, origin)?
                } else {
                    Vec::new()
                });
            }
            let join = match join {
                Some(result) => Some(self.leaves_of(leaves, depth, &result, origin)?),
                None => None,
            };
            w.tape.push(Fact::Loop {
                presences: presences.clone(),
                states: states.clone(),
                join: join.clone(),
            });
            (presences, states, join)
        } else {
            match w.take(origin)? {
                Fact::Loop {
                    presences,
                    states,
                    join,
                } => (presences, states, join),
                _ => return Err(disagree(origin)),
            }
        };
        if w.planning() {
            self.check_states(w, args, &presences, origin, rec)?;
        }
        let first = self.lower_args(w, args, &presences, origin, rec)?;
        if !w.live {
            return Ok(Vec::new());
        }
        let sizes: Vec<usize> = states.iter().map(Vec::len).collect();
        check_sizes(w, &first, &sizes, origin)?;
        let exit = match (tail, join) {
            (Tail::To(exit), None) => exit,
            (Tail::No, Some(types)) => w.join(types, origin),
            _ => return Err(disagree(origin)),
        };
        let mut header = None;
        let mut values = Vec::new();
        if !w.planning() {
            let flat: Vec<Ty> = states.iter().flatten().copied().collect();
            let (block, params) = w.new_block(&flat, origin)?;
            w.end(
                End::Jump {
                    to: block,
                    args: first.into_iter().flatten().collect(),
                },
                origin,
            )?;
            w.resume(Some(block), origin)?;
            header = Some(block);
            values = params;
        }
        let len = self.scope.len();
        let names = self.telescope_names(data.telescope, origin)?;
        let mut rest = values.as_slice();
        for (place, ((ty, mark, presence), tys)) in binders.iter().zip(states.iter()).enumerate() {
            let level = self.scope.bind(ty.clone(), *mark, *presence);
            self.origins.insert(level.0, origin);
            if let Some(name) = names.get(place) {
                self.binder_names.insert(level.0, *name);
            }
            if !w.planning() {
                w.bind(level, split(&mut rest, tys.len(), *presence, origin)?);
            }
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
                place: origin,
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
    /// they take next in the scope, each with what it is at runtime asked
    /// above them all: by the marks usage inferred for a loop's states, and by
    /// its own mark otherwise.
    fn open_binders(
        &mut self,
        telescope: lus_core::ids::TelescopeId,
        env: &Env,
        states_of: Option<FixId>,
        origin: Origin,
    ) -> Result<Vec<(Value, Mark, Presence)>, LowerError> {
        let binders = self
            .cx
            .store()
            .telescope(telescope)
            .ok_or_else(|| internal(origin, "a telescope the store does not hold"))?
            .to_vec();
        let depth = self.scope.depth();
        let mut env = env.clone();
        let mut types = Vec::with_capacity(binders.len());
        for (place, binder) in binders.iter().enumerate() {
            let ty = eval(self.cx, &env, binder.ty).map_err(|error| core_error(origin, error))?;
            let ty = force(self.cx, ty).map_err(|error| core_error(origin, error))?;
            types.push(ty);
            env = env.push(Value::var(Lvl(depth.0.saturating_add(count(place)))));
        }
        let above = Lvl(depth.0.saturating_add(count(binders.len())));
        let mut out = Vec::with_capacity(binders.len());
        for (place, (binder, ty)) in binders.iter().zip(types).enumerate() {
            let (mark, found) = match states_of {
                Some(fix) => {
                    let found =
                        state_presence(self.cx, self.levels, self.info, fix, place, above, &ty)?;
                    let mark = self
                        .info
                        .loop_marks
                        .get(fix.index() as usize)
                        .and_then(|marks| marks.get(place))
                        .copied()
                        .unwrap_or(binder.mark_shim());
                    (mark, found)
                }
                None => (
                    binder.mark_shim(),
                    presence(self.cx, self.levels, above, binder.mark_shim(), &ty)?,
                ),
            };
            out.push((ty, mark, found));
        }
        Ok(out)
    }

    /// The function type of a local function, in the scope where it is
    /// written: what its name has in its own body.
    fn fix_type(&mut self, id: FixId, origin: Origin) -> Result<Value, LowerError> {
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

    fn fix_kind(&self, id: FixId, origin: Origin) -> Result<FixKind, LowerError> {
        self.cx
            .store()
            .fix_data(id)
            .map(|data| data.kind)
            .ok_or_else(|| internal(origin, "a local function the store does not hold"))
    }

    /// The leaves of the variable at a level: those of its closure when it
    /// is a function value with one, those of its type otherwise.
    fn level_leaves(
        &mut self,
        leaves: &mut Leaves,
        level: Lvl,
        depth: Lvl,
        origin: Origin,
    ) -> Result<Vec<Ty>, LowerError> {
        if let Some(key) = self.scope.closure(level).cloned() {
            return self.closure_leaves(leaves, &key, origin, 0);
        }
        let ty = self
            .scope
            .locals()
            .ty(level)
            .cloned()
            .ok_or_else(|| internal(origin, "a variable past its scope"))?;
        self.leaves_of(leaves, depth, &ty, origin)
    }

    /// The leaves of a function value of this closure: its address, then
    /// the leaves of each capture (`lang.md` 5).
    fn closure_leaves(
        &mut self,
        leaves: &mut Leaves,
        key: &ClosureKey,
        origin: Origin,
        rec: u32,
    ) -> Result<Vec<Ty>, LowerError> {
        if rec >= MAX_DEPTH {
            return Err(LowerError::TooDeep { origin });
        }
        let mut out = vec![Ty::Code];
        let ClosureKey::Lambda { captures, .. } = key else {
            return Ok(out);
        };
        for capture in captures {
            match capture {
                CaptureKey::Type(key) => {
                    let value = self
                        .instances
                        .keys()
                        .value(*key)
                        .cloned()
                        .ok_or_else(|| internal(origin, "a type key of another table"))?;
                    // A key's type stands under the one binder of its
                    // placeholder.
                    out.extend(self.leaves_of(leaves, Lvl(1), &value, origin)?);
                }
                CaptureKey::Closure { key, .. } => {
                    out.extend(self.closure_leaves(leaves, key, origin, rec.saturating_add(1))?);
                }
            }
        }
        Ok(out)
    }

    /// The leaves of a type standing under `depth` variables.
    fn leaves_of(
        &mut self,
        leaves: &mut Leaves,
        depth: Lvl,
        ty: &Value,
        origin: Origin,
    ) -> Result<Vec<Ty>, LowerError> {
        leaves
            .leaves_of(self.cx, self.levels, self.names, depth, ty)
            .map_err(|error| self.leaf_error(error, origin, depth, ty))
    }

    /// The error of the table of leaves about a type: LUS6002 when the type
    /// has no layout, LUS9002 at the limit, and a defect otherwise.
    fn leaf_error(
        &mut self,
        error: LeafError,
        origin: Origin,
        depth: Lvl,
        ty: &Value,
    ) -> LowerError {
        match error {
            LeafError::NoLayout(why) => {
                let forced = force(self.cx, ty.clone()).unwrap_or_else(|_| ty.clone());
                match quote(self.cx, depth, &forced, QuoteMode::Folded) {
                    Ok(term) => LowerError::NoLayout {
                        origin,
                        ty: term,
                        why,
                    },
                    Err(_) => internal(origin, "a type with no layout could not be written"),
                }
            }
            LeafError::TooDeep => LowerError::TooDeep { origin },
            LeafError::Core(_) => internal(origin, "the core refused a type the lowering asked"),
            LeafError::Build(_) => internal(origin, "the runtime IR refused the layout of a type"),
            LeafError::Internal(what) => internal(origin, what),
        }
    }

    /// The type of a term in the scope, forced.
    fn type_here(&mut self, term: TermId, origin: Origin) -> Result<Value, LowerError> {
        let mut locals = self.scope.locals().clone();
        let ty = type_of_at(self.cx, self.levels, &mut locals, term, 0)
            .map_err(|error| core_error(origin, error))?;
        force(self.cx, ty).map_err(|error| core_error(origin, error))
    }

    /// The value of a term in the scope.
    fn value_here(&self, term: TermId, origin: Origin) -> Result<Value, LowerError> {
        eval(self.cx, self.scope.env(), term).map_err(|error| core_error(origin, error))
    }

    fn values_here(&self, terms: &[TermId], origin: Origin) -> Result<Vec<Value>, LowerError> {
        terms
            .iter()
            .map(|term| self.value_here(*term, origin))
            .collect()
    }

    fn eval_closed(&self, term: TermId, origin: Origin) -> Result<Value, LowerError> {
        let value =
            eval(self.cx, &Env::empty(), term).map_err(|error| core_error(origin, error))?;
        force(self.cx, value).map_err(|error| core_error(origin, error))
    }

    /// The function type of a global, when it has one, and its type.
    fn global_pi(
        &self,
        global: GlobalId,
        origin: Origin,
    ) -> Result<(Option<Closure>, Value), LowerError> {
        let ty = self
            .cx
            .signature()
            .global(global)
            .map(|decl| decl.ty)
            .ok_or_else(|| internal(origin, "a global the signature does not hold"))?;
        let value = self.eval_closed(ty, origin)?;
        match &value {
            Value::Pi(pi, _) => Ok((Some(pi.clone()), value)),
            _ => Ok((None, value)),
        }
    }

    /// True when the checker found the definition erased (`lang.md` 1.2).
    fn erased(&self, global: GlobalId) -> bool {
        self.info
            .erased
            .get(global.index() as usize)
            .copied()
            .unwrap_or(false)
    }

    fn origin(&self, term: TermId) -> Origin {
        self.cx.store().origin(term).unwrap_or(Origin::CHECKER)
    }

    fn origin_of_global(&self, global: GlobalId) -> Origin {
        self.cx
            .signature()
            .global(global)
            .map_or(Origin::CHECKER, |decl| {
                self.origin(decl.body.unwrap_or(decl.ty))
            })
    }

    /// Records where the binders from `from` to `to` of the scope were bound.
    fn bound_at(&mut self, from: Lvl, to: usize, origin: Origin) {
        for level in from.0..count(to) {
            self.origins.insert(level, origin);
        }
    }
}

/// Ends the emission pass: every fact was read, and the function is written.
fn finish(walk: Walk<'_>, origin: Origin) -> Result<(), LowerError> {
    if walk.cursor != walk.tape.len() {
        return Err(disagree(origin));
    }
    match walk.out {
        Out::Emit(function) => function
            .finish()
            .map_err(|_| internal(origin, "the runtime IR refused a function")),
        Out::Plan(_) => Err(disagree(origin)),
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

/// Checks that each field that was lowered has the leaves its type was
/// planned with. A field with more would shift every field after it, so a
/// difference is never let through.
fn check_sizes(
    w: &Walk<'_>,
    lowered: &[Vec<ValueId>],
    sizes: &[usize],
    origin: Origin,
) -> Result<(), LowerError> {
    if w.planning() {
        return Ok(());
    }
    if lowered.len() != sizes.len()
        || lowered
            .iter()
            .zip(sizes.iter())
            .any(|(values, size)| values.len() != *size)
    {
        return Err(internal(
            origin,
            "a field with other leaves than its type was planned with",
        ));
    }
    Ok(())
}

/// The error of the two passes over one function reading different things,
/// which a defect of the lowering alone can give.
fn disagree(origin: Origin) -> LowerError {
    internal(origin, "the two passes over a function disagree")
}

fn internal(origin: Origin, what: &'static str) -> LowerError {
    LowerError::Internal { origin, what }
}

/// A length as a `u32`. A term never has more of anything than that.
fn count(length: usize) -> u32 {
    u32::try_from(length).unwrap_or(u32::MAX)
}
