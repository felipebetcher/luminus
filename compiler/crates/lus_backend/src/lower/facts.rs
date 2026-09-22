//! The facts of a function, read from the types of its instance alone: that
//! it returns, and what an address it takes is known to point at.
//!
//! **`total`.** A definition ends unless it may not end (`lang.md` 2.8): it
//! has an `unbounded` loop in it, or mentions a definition that may not end.
//! The checker answers that for every global, and a lambda or a local
//! function takes the answer of the definition it is written in. That is
//! where `total` starts, and it is not enough: 2.8 counts a loop against the
//! caller that mentions it, so `apply(f, x) { f(x) }` ends for the checker
//! and still never returns when `f` does not. Nor does a call of `exit`
//! return. So [`settle`] reads the whole program once every function is
//! built: a function stays total only when everything it calls is a total
//! function or a symbol that returns, and it calls nothing through a code
//! address.
//!
//! **An address and what is over it.** A permission or a block is over an
//! address that an allocation gave (`lang.md` 4.2), so a runtime `Ptr`
//! parameter over which the same function receives one is not null. The
//! permission says how many cells it covers, and when that number is closed
//! the bytes are there to read, as long as the function frees nothing:
//! LLVM takes `dereferenceable` for the whole call, so a function that may
//! free, by [`settle`], loses it. A permission whose part is `frozen` is
//! never made whole again (`lang.md` 4.6), so nothing writes through the
//! address while it is held.
//!
//! Two facts are never written. An owned `whole` permission does not make
//! the address `noalias`: a permission follows the value of an address, and
//! `eq_ptr` with `cast` moves it to another name of the same address, which
//! LLVM takes for another object. A part that is a variable does not make it
//! `readonly`: an equation in scope can make that part `whole`, and then the
//! function writes.
//!
//! The permissions looked at are those the function receives next to the
//! address: an erased binder of the same telescope, or an erased field of
//! the record whose runtime field the address is. The address is a
//! parameter, or a field of a record parameter one level down. A permission
//! received through a deeper path, or an address that is a field of a field,
//! gives nothing: the fact is left off, which is always sound. A loop is
//! lowered in place, so its state is no parameter of any function and takes
//! no fact either.
//!
//! Every fact here is off unless the types give it. A parameter that is not
//! an address gets none, since the runtime IR refuses a fact on it.

use lus_core::check::CheckInfo;
use lus_core::check::memory::{Memory, memory_of};
use lus_core::conv::{Conv, ConvAt, ConvMode, NoSolving, convert_at};
use lus_core::error::CoreError;
use lus_core::eval::{Cx, eval, force, project};
use lus_core::ids::{CtorId, GlobalId, Lvl, Name, Origin, TypeConId};
use lus_core::level::LevelGraph;
use lus_core::signature::GlobalKind;
use lus_core::value::{Elim, Env, Head, Value};

use super::LowerError;
use super::erase::{Field, Presence, Scope, core_error, open_fields};
use super::leaves::Leaves;
use crate::layout::{Layouts, Target};
use crate::rir::{End, Function, FunctionFacts, Lay, Op, ParamFacts, Program, Ty};

/// The qualified name of the type of the right to free a block
/// (`lang.md` 4.2). The checker has no builtin for it, so it is found by
/// name, as the externs of the library are.
const BLOCK: &str = "memory.Block";

/// How many cells of a list, or steps of a number, are counted before the
/// count gives up. A count that gives up gives no fact.
const MAX_COUNT: u64 = 1 << 16;

/// The targets a size is asked on. The lowering does not know its target, so
/// a size is the least over every target, which is true on each.
const TARGETS: [Target; 2] = [Target::Arm64Apple, Target::X8664Linux];

/// The instance whose facts are asked, as the lowering of its body has it.
#[derive(Clone, Copy)]
pub struct FactsOf<'a> {
    /// What the checker inferred of the program.
    pub info: &'a CheckInfo,
    /// The definition the instance is of.
    pub global: GlobalId,
    /// The scope of the instance: the placeholder, then each binder of the
    /// signature, with the types the instance gives them.
    pub scope: &'a Scope,
    /// The leaves of each binder of the signature, empty for one that has
    /// none, in order. Their concatenation is the parameters of the function.
    pub params: &'a [Vec<Ty>],
    /// Where the definition is, for the errors.
    pub origin: Origin,
}

/// Whether the checker says a definition ends (`lang.md` 2.8), which is
/// where `total` starts before [`settle`] reads what it calls. A global the
/// table does not reach is not known to end.
pub fn total(info: &CheckInfo, global: GlobalId) -> bool {
    info.may_not_end.get(global.index() as usize) == Some(&false)
}

/// The facts of the function of one instance: where `total` starts, and for
/// each runtime `Ptr` parameter what the permissions and blocks over it give.
/// `names` gives the text of a name and `global_name` the qualified name of a
/// global.
pub fn facts_of(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    names: &dyn Fn(Name) -> String,
    global_name: &dyn Fn(GlobalId) -> String,
    leaves: &mut Leaves,
    of: &FactsOf<'_>,
) -> Result<FunctionFacts, LowerError> {
    let origin = of.origin;
    let fail = |error| core_error(origin, error);
    let known = Known::new(cx, names, global_name).map_err(fail)?;
    let mut ask = Ask {
        cx,
        levels,
        names,
        leaves,
        known,
    };
    let depth = of.scope.depth();
    let width: usize = of.params.iter().map(Vec::len).sum();
    let mut params = vec![ParamFacts::default(); width];
    let binders = binders_of(of.scope, of.params.len());
    let mut offset = 0usize;
    for (place, tys) in of.params.iter().enumerate() {
        let level = level_of(place);
        let at = offset;
        offset = offset.saturating_add(tys.len());
        if of.scope.presence(level) != Some(Presence::Leaves) || of.scope.closure(level).is_some() {
            continue;
        }
        let Some(ty) = of.scope.locals().ty(level).cloned() else {
            return Err(internal(origin, "a binder past its scope"));
        };
        let forced = force(ask.cx, ty).map_err(fail)?;
        if let Some(Memory::Pointer(_)) = memory_of(ask.cx, &forced) {
            if tys.as_slice() != [Ty::Ptr] {
                return Err(internal(origin, "an address that is not one leaf"));
            }
            let address = Value::var(level);
            let found = over_in_telescope(&mut ask, &binders, depth, &address).map_err(fail)?;
            if let Some(slot) = params.get_mut(at) {
                *slot = decide(&mut ask, &found);
            }
            continue;
        }
        let Some(record) = record_fields(&mut ask, depth, &forced).map_err(fail)? else {
            continue;
        };
        record_facts(
            &mut ask,
            &binders,
            depth,
            level,
            &record,
            tys,
            at,
            &mut params,
        )
        .map_err(fail)?;
    }
    Ok(FunctionFacts {
        total: total(of.info, of.global),
        params,
    })
}

// ---- what is known of the library -------------------------------------------

/// The names of `memory.lus` a fact is read by, found once for each instance.
struct Known {
    /// `Block`, the right to free a block.
    block: Option<GlobalId>,
    /// `frozen`, the fraction that is never made whole again.
    frozen: Option<CtorId>,
}

impl Known {
    /// Finds `Block` by its qualified name, and `frozen` among the
    /// constructors of the type of the last binder of `CellPerm`.
    fn new(
        cx: &Cx,
        names: &dyn Fn(Name) -> String,
        global_name: &dyn Fn(GlobalId) -> String,
    ) -> Result<Known, CoreError> {
        let signature = cx.signature();
        let block = (0..signature.global_count()).map(GlobalId::new).find(|id| {
            signature
                .global(*id)
                .is_some_and(|decl| decl.kind == GlobalKind::Axiom)
                && global_name(*id) == BLOCK
        });
        let frozen = match fraction_of(cx)? {
            Some(fraction) => signature.type_con(fraction).and_then(|decl| {
                decl.ctors.iter().copied().find(|ctor| {
                    signature
                        .ctor(*ctor)
                        .is_some_and(|decl| names(decl.name) == "frozen")
                })
            }),
            None => None,
        };
        Ok(Known { block, frozen })
    }
}

/// The type former of the part of a permission: the type of the last binder
/// of `CellPerm`, which `lang.md` 4.6 calls a `Fraction`.
fn fraction_of(cx: &Cx) -> Result<Option<TypeConId>, CoreError> {
    let Some(id) = cx.signature().builtins().cell_perm else {
        return Ok(None);
    };
    let Some(decl) = cx.signature().global(id) else {
        return Ok(None);
    };
    let ty = force(cx, eval(cx, &Env::empty(), decl.ty)?)?;
    let Value::Pi(closure) = ty else {
        return Ok(None);
    };
    let Some(binders) = cx.store().telescope(closure.telescope) else {
        return Ok(None);
    };
    let binders = binders.to_vec();
    let Some(last) = binders.last() else {
        return Ok(None);
    };
    // The binders before it stand for variables: a type former is closed.
    let mut env = closure.env.clone();
    for place in 0..binders.len().saturating_sub(1) {
        env = env.push(Value::var(level_of(place)));
    }
    match force(cx, eval(cx, &env, last.ty)?)? {
        Value::TypeCon(fraction, _) => Ok(Some(fraction)),
        _ => Ok(None),
    }
}

// ---- the permissions over an address ------------------------------------------

/// What one step of the reading needs.
struct Ask<'a> {
    cx: &'a mut Cx,
    levels: &'a mut LevelGraph,
    names: &'a dyn Fn(Name) -> String,
    leaves: &'a mut Leaves,
    known: Known,
}

/// One binder of the telescope, as the search for permissions reads it.
struct Bound {
    ty: Value,
}

/// A permission or a block over an address, as its type says it.
struct Over {
    kind: Kind,
    /// The type of a cell.
    cell: Value,
    /// How many binders the type stands under.
    depth: Lvl,
}

/// What stands over an address.
enum Kind {
    /// `CellPerm(T, p, state, part)`: one cell.
    Cell { part: Value },
    /// `ArrayPerm(T, p, cells, part)`: as many cells as `cells` has.
    Array { cells: Value, part: Value },
    /// `Block(T, p, count)`: `count` cells, and the right to free them.
    Block { count: Value },
}

/// Every binder of the signature that is no runtime address itself, with its
/// type in the scope of the instance.
fn binders_of(scope: &Scope, count: usize) -> Vec<Bound> {
    let mut found = Vec::with_capacity(count);
    for place in 0..count {
        let level = level_of(place);
        let Some(ty) = scope.locals().ty(level) else {
            continue;
        };
        // A permission has no size, so it is never a binder with leaves.
        if scope.presence(level) == Some(Presence::Leaves) {
            continue;
        }
        found.push(Bound { ty: ty.clone() });
    }
    found
}

/// Every binder of the telescope whose type is a permission or a block over
/// `address`.
fn over_in_telescope(
    ask: &mut Ask<'_>,
    binders: &[Bound],
    depth: Lvl,
    address: &Value,
) -> Result<Vec<Over>, CoreError> {
    let mut found = Vec::new();
    for bound in binders {
        if let Some(over) = over_of(ask, depth, &bound.ty, address)? {
            found.push(over);
        }
    }
    Ok(found)
}

/// The permission or the block a type is, when it is one over `address`.
fn over_of(
    ask: &mut Ask<'_>,
    depth: Lvl,
    ty: &Value,
    address: &Value,
) -> Result<Option<Over>, CoreError> {
    let forced = force(ask.cx, ty.clone())?;
    let (cell, ptr, kind) = match memory_of(ask.cx, &forced) {
        Some(Memory::Permission(perm)) => (perm.record, perm.ptr, Kind::Cell { part: perm.part }),
        Some(Memory::Pointer(_)) => return Ok(None),
        None => {
            let Value::Rigid(Head::Global(id), spine) = &forced else {
                return Ok(None);
            };
            let [Elim::App(args)] = spine.as_slice() else {
                return Ok(None);
            };
            let builtins = ask.cx.signature().builtins();
            if builtins.array_perm == Some(*id) {
                let [cell, ptr, cells, part] = &args[..] else {
                    return Ok(None);
                };
                (
                    cell.clone(),
                    ptr.clone(),
                    Kind::Array {
                        cells: cells.clone(),
                        part: part.clone(),
                    },
                )
            } else if ask.known.block == Some(*id) {
                let [cell, ptr, count] = &args[..] else {
                    return Ok(None);
                };
                (
                    cell.clone(),
                    ptr.clone(),
                    Kind::Block {
                        count: count.clone(),
                    },
                )
            } else {
                return Ok(None);
            }
        }
    };
    if !same(ask, depth, &ptr, address)? {
        return Ok(None);
    }
    Ok(Some(Over { kind, cell, depth }))
}

/// Whether two values are convertible under `depth` binders. Nothing is
/// solved: an address is the same address or it is not.
fn same(ask: &mut Ask<'_>, depth: Lvl, left: &Value, right: &Value) -> Result<bool, CoreError> {
    let at = ConvAt {
        depth,
        mode: ConvMode::Full,
        origin: Origin::CHECKER,
    };
    let answer = convert_at(ask.cx, ask.levels, at, left, right, &mut NoSolving, 0)?;
    Ok(matches!(answer, Conv::Equal))
}

// ---- a record parameter -------------------------------------------------------

/// The fields of a record type, opened over fresh variables, with the name of
/// each: a tuple type or a type of one constructor. `None` for any other
/// type.
struct Record {
    fields: Vec<Field>,
    names: Vec<Name>,
    /// How many binders the types of the fields stand under.
    above: Lvl,
}

/// Opens the fields of a forced record type, or says it is no record.
fn record_fields(
    ask: &mut Ask<'_>,
    depth: Lvl,
    forced: &Value,
) -> Result<Option<Record>, CoreError> {
    let (telescope, env) = match forced {
        Value::TupleTy(closure, _) => (closure.telescope, closure.env.clone()),
        Value::TypeCon(id, args) => {
            let Some(decl) = ask.cx.signature().type_con(*id) else {
                return Err(CoreError::BadId);
            };
            let [ctor] = decl.ctors.as_slice() else {
                return Ok(None);
            };
            let params = ask.cx.store().telescope_len(decl.params) as usize;
            let Some(given) = args.get(..params) else {
                return Err(CoreError::Malformed);
            };
            let Some(ctor) = ask.cx.signature().ctor(*ctor) else {
                return Err(CoreError::BadId);
            };
            (ctor.fields, Env::empty().extend(given.iter().cloned()))
        }
        _ => return Ok(None),
    };
    let names: Vec<Name> = ask
        .cx
        .store()
        .telescope(telescope)
        .ok_or(CoreError::BadId)?
        .iter()
        .map(|binder| binder.name)
        .collect();
    let fields = open_fields(ask.cx, ask.levels, telescope, env, depth)?;
    let above = fields
        .iter()
        .map(|field| field.level.0.saturating_add(1))
        .max()
        .map_or(depth, Lvl);
    Ok(Some(Record {
        fields,
        names,
        above,
    }))
}

/// The facts of each runtime `Ptr` field of a record parameter at `level`,
/// whose leaves start at `at`. The permissions over a field are the erased
/// fields of the same record over it, and the binders of the telescope over
/// its path, `record.field`.
#[allow(clippy::too_many_arguments)]
fn record_facts(
    ask: &mut Ask<'_>,
    binders: &[Bound],
    depth: Lvl,
    level: Lvl,
    record: &Record,
    tys: &[Ty],
    at: usize,
    params: &mut [ParamFacts],
) -> Result<(), CoreError> {
    let mut offset = 0usize;
    for (number, field) in record.fields.iter().enumerate() {
        if !field.presence.exists() {
            continue;
        }
        let width = ask
            .leaves
            .leaves_of(ask.cx, ask.levels, ask.names, record.above, &field.ty)
            .map(|found| found.len())
            .map_err(|_| CoreError::Malformed)?;
        let start = offset;
        offset = offset.saturating_add(width);
        let Some(Memory::Pointer(_)) = memory_of(ask.cx, &field.ty) else {
            continue;
        };
        if width != 1 || tys.get(start) != Some(&Ty::Ptr) {
            return Err(CoreError::Malformed);
        }
        let mut found = Vec::new();
        let variable = Value::var(field.level);
        for other in &record.fields {
            if other.presence.exists() {
                continue;
            }
            if let Some(over) = over_of(ask, record.above, &other.ty, &variable)? {
                found.push(over);
            }
        }
        let number = u32::try_from(number).map_err(|_| CoreError::Malformed)?;
        let name = *record
            .names
            .get(number as usize)
            .ok_or(CoreError::Malformed)?;
        let path = project(ask.cx, Value::var(level), number, name)?;
        found.extend(over_in_telescope(ask, binders, depth, &path)?);
        if let Some(slot) = params.get_mut(at.saturating_add(start)) {
            *slot = decide(ask, &found);
        }
    }
    // The leaves of the fields are the leaves of the parameter.
    if offset != tys.len() {
        return Err(CoreError::Malformed);
    }
    Ok(())
}

// ---- the facts ---------------------------------------------------------------

/// What the permissions and blocks over one address give.
fn decide(ask: &mut Ask<'_>, found: &[Over]) -> ParamFacts {
    let frozen = ask.known.frozen;
    let is_frozen = |ask: &mut Ask<'_>, part: &Value| -> bool {
        match force(ask.cx, part.clone()) {
            Ok(Value::Ctor(ctor, _)) => Some(ctor) == frozen,
            _ => false,
        }
    };
    let mut perms = 0usize;
    let mut blocks = 0usize;
    let mut all_frozen = true;
    let mut dereferenceable = 0u64;
    for over in found {
        let cells = match &over.kind {
            Kind::Cell { part } | Kind::Array { part, .. } => {
                perms = perms.saturating_add(1);
                all_frozen &= is_frozen(ask, part);
                match &over.kind {
                    Kind::Array { cells, .. } => list_length(ask.cx, cells),
                    _ => Some(1),
                }
            }
            Kind::Block { count } => {
                blocks = blocks.saturating_add(1);
                closed_nat(ask.cx, count)
            }
        };
        if let Some(bytes) = cells.and_then(|cells| bytes_of(ask, over, cells)) {
            dereferenceable = dereferenceable.max(bytes);
        }
    }
    ParamFacts {
        noalias: false,
        // A block is the right to free, which is no read.
        readonly: perms > 0 && all_frozen && blocks == 0,
        nonnull: !found.is_empty(),
        dereferenceable,
    }
}

/// How many bytes `cells` cells of the permission's type take, on every
/// target. `None` when the type has no layout here or the product does not
/// fit.
fn bytes_of(ask: &mut Ask<'_>, over: &Over, cells: u64) -> Option<u64> {
    let lay = ask
        .leaves
        .lay_of(ask.cx, ask.levels, ask.names, over.depth, &over.cell)
        .ok()?;
    let mut least: Option<u64> = None;
    for target in TARGETS {
        let size = match lay {
            Lay::Leaf(Ty::Variant(_)) | Lay::Struct(_) => {
                let layouts = Layouts::new(ask.leaves.builder().program(), target).ok()?;
                layouts.of_lay(lay)?.size
            }
            Lay::Leaf(ty) => target.scalar(ty)?.size,
        };
        least = Some(least.map_or(size, |seen| seen.min(size)));
    }
    let bytes = cells.checked_mul(least?)?;
    (bytes > 0).then_some(bytes)
}

/// A closed `Nat` as a number, or `None` when it is not closed, does not fit
/// in a `u64`, or is a chain of `succ` longer than the count goes.
fn closed_nat(cx: &Cx, value: &Value) -> Option<u64> {
    let builtins = cx.signature().builtins();
    let mut total = 0u64;
    let mut at = value.clone();
    for _ in 0..MAX_COUNT {
        match force(cx, at).ok()? {
            Value::Nat(number) => {
                let number = u64::try_from(number).ok()?;
                return total.checked_add(number);
            }
            Value::Ctor(ctor, args) if Some(ctor) == builtins.zero && args.is_empty() => {
                return Some(total);
            }
            Value::Ctor(ctor, args) if Some(ctor) == builtins.succ => {
                let [inner] = &args[..] else {
                    return None;
                };
                total = total.checked_add(1)?;
                at = inner.clone();
            }
            _ => return None,
        }
    }
    None
}

/// How many cells a list of cell states has, when evaluation gives every one
/// of them: the list is built of a constructor with no field and one with
/// two, the second the rest of the list. `None` when a tail is stuck, as the
/// cells of a `Vec` are on its elements.
fn list_length(cx: &Cx, value: &Value) -> Option<u64> {
    let mut count = 0u64;
    let mut at = value.clone();
    for _ in 0..MAX_COUNT {
        let Value::Ctor(ctor, args) = force(cx, at).ok()? else {
            return None;
        };
        let decl = cx.signature().ctor(ctor)?;
        let fields = cx.store().telescope_len(decl.fields);
        match fields {
            0 => return Some(count),
            2 => {
                count = count.checked_add(1)?;
                at = args.last()?.clone();
            }
            _ => return None,
        }
    }
    None
}

// ---- the whole program -------------------------------------------------------

/// The C symbols that return to their caller. `exit` does not.
const RETURNS: [&str; 5] = ["puts", "putchar", "malloc", "free", "memmove"];

/// The C symbols that free nothing. Any other may, since a symbol a program
/// declares is C code the lowering cannot look into.
const FREES_NOTHING: [&str; 5] = ["puts", "putchar", "malloc", "memmove", "exit"];

/// What the blocks of one function call.
struct Calls {
    /// The functions called by `call` or `tailcall`, by index.
    funcs: Vec<usize>,
    /// The names of the C symbols called.
    symbols: Vec<String>,
    /// A call through a code address: it may go to any function.
    code: bool,
}

/// Settles the facts that depend on the functions a function calls, once
/// every function of the program is built.
///
/// `total` is kept only where it holds of every callee: the greatest set of
/// functions that the checker says end, that call only functions of the set
/// and symbols that return, and that call nothing through a code address.
/// "May free" is the least set of functions that call `free`, call through a
/// code address, or call a function of the set, and a function of it loses
/// every `dereferenceable`: LLVM reads that fact for the whole call.
pub fn settle(program: &mut Program) {
    let calls: Vec<Calls> = program
        .functions
        .iter()
        .map(|function| calls_of(program, function))
        .collect();
    let mut total: Vec<bool> = program
        .functions
        .iter()
        .map(|function| function.facts.total)
        .collect();
    // Each turn drops at least one function or ends, so this ends.
    loop {
        let mut dropped = false;
        for (index, called) in calls.iter().enumerate() {
            if !total.get(index).copied().unwrap_or(false) {
                continue;
            }
            let holds = !called.code
                && called
                    .symbols
                    .iter()
                    .all(|name| RETURNS.contains(&name.as_str()))
                && called
                    .funcs
                    .iter()
                    .all(|callee| total.get(*callee).copied().unwrap_or(false));
            if !holds && let Some(slot) = total.get_mut(index) {
                *slot = false;
                dropped = true;
            }
        }
        if !dropped {
            break;
        }
    }
    let mut frees = vec![false; calls.len()];
    // Each turn adds at least one function or ends, so this ends.
    loop {
        let mut added = false;
        for (index, called) in calls.iter().enumerate() {
            if frees.get(index).copied().unwrap_or(true) {
                continue;
            }
            let may = called.code
                || called
                    .symbols
                    .iter()
                    .any(|name| !FREES_NOTHING.contains(&name.as_str()))
                || called
                    .funcs
                    .iter()
                    .any(|callee| frees.get(*callee).copied().unwrap_or(true));
            if may && let Some(slot) = frees.get_mut(index) {
                *slot = true;
                added = true;
            }
        }
        if !added {
            break;
        }
    }
    for (index, function) in program.functions.iter_mut().enumerate() {
        function.facts.total = total.get(index).copied().unwrap_or(false);
        if frees.get(index).copied().unwrap_or(true) {
            for param in &mut function.facts.params {
                param.dereferenceable = 0;
            }
        }
        // Facts that say nothing come out empty, so a program has one form.
        if function
            .facts
            .params
            .iter()
            .all(|param| *param == ParamFacts::default())
        {
            function.facts.params.clear();
        }
    }
}

/// What the blocks of a function call.
fn calls_of(program: &Program, function: &Function) -> Calls {
    let mut calls = Calls {
        funcs: Vec::new(),
        symbols: Vec::new(),
        code: false,
    };
    for block in &function.blocks {
        for inst in &block.insts {
            match &inst.op {
                Op::Call { func, .. } => calls.funcs.push(func.index() as usize),
                Op::CallCode { .. } => calls.code = true,
                Op::CallSymbol { symbol, .. } => {
                    let name = program
                        .symbols
                        .get(symbol.index() as usize)
                        .map(|symbol| symbol.name.clone())
                        // A symbol the program does not hold is one nothing
                        // is known of.
                        .unwrap_or_default();
                    calls.symbols.push(name);
                }
                _ => {}
            }
        }
        if let End::TailCall { func, .. } = &block.end {
            calls.funcs.push(func.index() as usize);
        }
    }
    calls
}

// ---- small things ------------------------------------------------------------

/// The level of a binder of the signature: the placeholder is at level 0 and
/// the binders follow it.
fn level_of(place: usize) -> Lvl {
    Lvl(u32::try_from(place).unwrap_or(u32::MAX).saturating_add(1))
}

fn internal(origin: Origin, what: &'static str) -> LowerError {
    LowerError::Internal { origin, what }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_definition_the_table_does_not_reach_is_not_total() {
        let info = CheckInfo {
            may_not_end: vec![false, true],
            ..CheckInfo::default()
        };
        assert!(total(&info, GlobalId::new(0)));
        assert!(!total(&info, GlobalId::new(1)));
        assert!(!total(&info, GlobalId::new(2)));
    }

    #[test]
    fn the_levels_of_the_signature_follow_the_placeholder() {
        assert_eq!(level_of(0), Lvl(1));
        assert_eq!(level_of(4), Lvl(5));
    }
}
