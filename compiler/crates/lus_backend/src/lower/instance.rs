//! The instances of the program: the table of every instance of a definition
//! that a runtime position reaches from `main`, each lowered once, and the
//! stack of instances being lowered, which is where a definition that calls
//! itself at a larger type is found (`lang.md` 5, LUS6004).
//!
//! **The worklist** is the table in the order instances were first seen: an
//! instance is lowered once, after every instance seen before it.
//!
//! **What an instance fixes.** A `Type` binder, a binder of a family type
//! and a key (`lang.md` 2.15) get the key of their argument, with every variable of the caller folded
//! into one placeholder (`types.rs`): the layout cannot depend on an erased
//! value, so `Vec(u64, items)` and `Vec(u64, other)` are one instance. A
//! variable of the caller whose sort is `0 Type` keeps its class there. A
//! parameter of function type fixes nothing: a function value is a code
//! address whatever function it is, since a lambda captures erased variables
//! only (`lang.md` 5).
//!
//! **Polymorphic recursion.** The lowering of one instance only asks for the
//! instances it calls; it lowers none of them in place. So a recursion that
//! runs through several instances is found by remembering, for each instance,
//! the one that first asked for it when both are of one cycle of forward
//! declarations (`lang.md` 2.8), and reading that chain back from the
//! instance being lowered. Two tests read it (`lang.md` 5). A call to an
//! instance of a definition on the chain whose `Type` arguments are larger
//! at every place and strictly larger at one is refused: going on would
//! make a larger instance at every turn. A swap, `f(A, B)` calling
//! `f(B, A)`, is not larger and ends. A growth that no place shows alone is
//! caught by the length of the chain: more than [`MAX_CHAIN`] instances of
//! one cycle is refused the same way.
//!
//! **Names.** An instance is named `NAME` when it fixes nothing and `NAME.N`
//! otherwise, `N` its number in the order instances were first seen, and
//! `NAME` the qualified name of the global (`vec.new`). The text is then
//! rewritten by `names.rs`, whose rewriting is injective, so no two
//! functions share a name.

use std::collections::BTreeMap;
use std::rc::Rc;

use lus_core::check::CheckInfo;
use lus_core::conv::{ConvAt, ConvMode, NoSolving, convert};
use lus_core::error::CoreError;
use lus_core::eval::{Cx, close_body, eval, force, open_telescope};
use lus_core::ids::{GlobalId, Lvl, Name, Origin, TermId, TypeConId};
use lus_core::level::LevelGraph;
use lus_core::print::print_term;
use lus_core::signature::GlobalKind;
use lus_core::store::TermStore;
use lus_core::term::{LendKind, PiClass, Term, Written};
use lus_core::value::{Env, Head, PlaceValue, Value};

use super::erase::{Scope, core_error, global_exists, internal, is_type_or_family, origin_of};
use super::names::rewrite;
use super::types::{TypeKeys, children};
use super::{Instance, InstanceArg, LowerError, TypeKey};

/// How many instances of one cycle of forward declarations a chain may hold
/// before monomorphization is taken not to end (`lang.md` 5, LUS6004).
pub const MAX_CHAIN: usize = 256;

/// What the texts of an error are written with: the core holds no text for
/// a name, so the caller of the lowering hands both over.
#[derive(Clone, Copy)]
pub struct Printer<'a> {
    /// The text of a name.
    pub names: &'a dyn Fn(Name) -> String,
    /// The qualified name of a global, `module.name`.
    pub global_name: &'a dyn Fn(GlobalId) -> String,
}

/// One instance of the table.
struct Entry {
    instance: Instance,
    /// The instance that first asked for this one, when both are of one cycle
    /// of forward declarations.
    parent: Option<u32>,
}

/// The table of instances, the worklist, the stack of instances being
/// lowered, and the table of keys their arguments are made of.
pub struct Instances {
    table: BTreeMap<Instance, u32>,
    entries: Vec<Entry>,
    cursor: usize,
    stack: Vec<u32>,
    keys: TypeKeys,
    groups: Vec<u32>,
}

impl Instances {
    /// An empty table for the globals of `cx`, with the cycles of forward
    /// declarations found from which body mentions which global.
    pub fn new(cx: &Cx) -> Result<Instances, LowerError> {
        let groups = groups(cx).map_err(|error| core_error(Origin::CHECKER, error))?;
        Ok(Instances {
            table: BTreeMap::new(),
            entries: Vec::new(),
            cursor: 0,
            stack: Vec::new(),
            keys: TypeKeys::new(),
            groups,
        })
    }

    /// The keys the arguments of the instances are made of.
    pub fn keys(&self) -> &TypeKeys {
        &self.keys
    }

    /// The same, to intern more types.
    pub fn keys_mut(&mut self) -> &mut TypeKeys {
        &mut self.keys
    }

    /// The number of the cycle of forward declarations a global belongs to.
    /// A global in no cycle is a cycle of its own.
    pub fn group_of(&self, global: GlobalId) -> Option<u32> {
        self.groups.get(global.index() as usize).copied()
    }

    /// How many instances the table holds.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// True when it holds none.
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// The number of an instance, when the table holds it.
    pub fn number(&self, instance: &Instance) -> Option<u32> {
        self.table.get(instance).copied()
    }

    /// The instance of a number.
    pub fn instance(&self, number: u32) -> Option<&Instance> {
        self.entries
            .get(number as usize)
            .map(|entry| &entry.instance)
    }

    /// The instance of `global` that a call with these arguments asks for.
    /// `args` are the call's arguments evaluated in the caller's scope, one
    /// for each binder of the global's signature.
    ///
    /// A `Type` binder or a family binder gives the key of its argument,
    /// with the caller's variables folded (`lang.md` 5), and a key gives the
    /// key of its closed value (`lang.md` 2.15). Every other binder is
    /// `Plain`.
    pub fn instance_of(
        &mut self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        scope: &Scope,
        global: GlobalId,
        args: &[Value],
    ) -> Result<Instance, LowerError> {
        let decl = *cx.signature().global(global).ok_or(internal(
            Origin::CHECKER,
            "a global the signature does not hold",
        ))?;
        let origin = origin_of(cx, decl.ty);
        let fail = |error| core_error(origin, error);
        let ty = force(cx, eval(cx, &Env::empty(), decl.ty).map_err(fail)?).map_err(fail)?;
        let Value::Pi(closure, _) = ty else {
            if args.is_empty() {
                return Ok(Instance {
                    global,
                    args: Vec::new(),
                });
            }
            return Err(internal(origin, "a call of a global that takes nothing"));
        };
        let binders = open_telescope(cx, &closure, args, 0).map_err(fail)?;
        let written: Vec<bool> = cx
            .store()
            .telescope(closure.telescope)
            .ok_or(internal(origin, "a telescope the store does not hold"))?
            .iter()
            .map(|binder| binder.key)
            .collect();
        let depth = scope.depth();
        let mut out = Vec::with_capacity(binders.len());
        for (place, (binder, arg)) in binders.iter().zip(args.iter()).enumerate() {
            let binder_ty = force(cx, binder.ty.clone()).map_err(fail)?;
            let key = written.get(place).copied().unwrap_or(false);
            let made = if key || is_type_or_family(cx, depth, &binder_ty).map_err(fail)? {
                // A variable of the caller of class `0` keeps its class in
                // the key (`types.rs`). A key's value is closed, so it names
                // no runtime variable of the caller (`lang.md` 2.15).
                let arg = self
                    .keys
                    .close_erased(cx, levels, scope.locals(), depth, arg)
                    .map_err(fail)?;
                let made = self.type_key(cx, levels, depth, &arg, origin)?;
                if key {
                    InstanceArg::Key(made)
                } else {
                    InstanceArg::Type(made)
                }
            } else {
                InstanceArg::Plain
            };
            out.push(made);
        }
        Ok(Instance { global, args: out })
    }

    /// True when a global has one instance, the one that fixes nothing: no
    /// binder of its signature is a `Type` binder, a family binder or a key.
    /// Only such a definition has one C type (`lang.md` 5).
    pub fn has_one_instance(&self, cx: &mut Cx, global: GlobalId) -> Result<bool, LowerError> {
        let decl = *cx.signature().global(global).ok_or(internal(
            Origin::CHECKER,
            "a global the signature does not hold",
        ))?;
        let origin = origin_of(cx, decl.ty);
        let fail = |error| core_error(origin, error);
        let ty = force(cx, eval(cx, &Env::empty(), decl.ty).map_err(fail)?).map_err(fail)?;
        let Value::Pi(closure, _) = ty else {
            return Ok(true);
        };
        let written: Vec<bool> = cx
            .store()
            .telescope(closure.telescope)
            .ok_or(internal(origin, "a telescope the store does not hold"))?
            .iter()
            .map(|binder| binder.key)
            .collect();
        let arity = cx.store().telescope_len(closure.telescope);
        let fresh: Vec<Value> = (0..arity).map(|place| Value::var(Lvl(place))).collect();
        let binders = open_telescope(cx, &closure, &fresh, 0).map_err(fail)?;
        let depth = Lvl(arity);
        for (binder, key) in binders.iter().zip(&written) {
            let binder_ty = force(cx, binder.ty.clone()).map_err(fail)?;
            if *key || is_type_or_family(cx, depth, &binder_ty).map_err(fail)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Takes an instance a call asks for: its number, new or known, and onto
    /// the worklist when it is new.
    ///
    /// Before that it is held against the instances being lowered and the
    /// chain of instances of their cycle that asked for them (`lang.md` 5):
    /// an instance of a definition on the chain that the new one is larger
    /// than, or a chain that would grow past [`MAX_CHAIN`], is LUS6004.
    /// The instances an error names are written with `printer`.
    pub fn enter(
        &mut self,
        cx: &Cx,
        printer: Printer<'_>,
        instance: Instance,
        call: Origin,
    ) -> Result<u32, LowerError> {
        self.check_recursion(cx, printer, &instance, call)?;
        if let Some(number) = self.table.get(&instance) {
            return Ok(*number);
        }
        let parent = self.caller_in_cycle(&instance);
        if let Some(parent) = parent {
            let (length, first) = self.chain(parent);
            if length >= MAX_CHAIN {
                let first = first.unwrap_or_else(|| instance.clone());
                return Err(LowerError::GrowingChain {
                    call,
                    first_text: self.text(cx, printer, &first),
                    asked_text: self.text(cx, printer, &instance),
                    first,
                    asked: instance,
                });
            }
        }
        let number = u32::try_from(self.entries.len())
            .map_err(|_| internal(call, "more instances than a table holds"))?;
        self.table.insert(instance.clone(), number);
        self.entries.push(Entry { instance, parent });
        Ok(number)
    }

    /// The next instance to lower, in the order they were first seen.
    // The worklist grows while it is read: lowering one instance enters
    // more. An `Iterator` would hold the table borrowed the whole time.
    #[allow(clippy::should_implement_trait)]
    pub fn next(&mut self) -> Option<Instance> {
        let entry = self.entries.get(self.cursor)?;
        self.cursor = self.cursor.saturating_add(1);
        Some(entry.instance.clone())
    }

    /// Marks an instance of the table as being lowered.
    pub fn push_stack(&mut self, instance: &Instance) -> Result<(), LowerError> {
        let number = self.number(instance).ok_or(internal(
            Origin::CHECKER,
            "an instance the table does not hold",
        ))?;
        self.stack.push(number);
        Ok(())
    }

    /// Ends the lowering of the instance last pushed, and gives it.
    pub fn pop_stack(&mut self) -> Option<Instance> {
        let number = self.stack.pop()?;
        self.instance(number).cloned()
    }

    /// The name of an instance's function in the runtime IR: the qualified
    /// name of its global that `global_name` gives, with `.N` after it when
    /// the instance fixes something, rewritten by `names.rs`. An instance the
    /// table does not hold gets `.?`.
    pub fn name(&self, global_name: &dyn Fn(GlobalId) -> String, instance: &Instance) -> String {
        let base = global_name(instance.global);
        let number = self.number(instance);
        let plain = instance.args.iter().all(|arg| *arg == InstanceArg::Plain);
        // Two globals of one qualified name cannot come out of a checked
        // program, but a name is never given twice whatever the core holds.
        let shared = number.is_some_and(|number| {
            self.entries.iter().take(number as usize).any(|entry| {
                entry.instance.global != instance.global
                    && global_name(entry.instance.global) == base
            })
        });
        let text = match number {
            Some(_) if plain && !shared => base,
            Some(number) => format!("{base}.{number}"),
            None => format!("{base}.?"),
        };
        rewrite(&text)
    }

    /// An instance as a reader writes it: `name(arg, ..)` with the qualified
    /// name of its global, each type in the surface syntax, `_` for a binder
    /// the instance does not depend on. An
    /// instance that fixes nothing is its name.
    pub fn text(&self, cx: &Cx, printer: Printer<'_>, instance: &Instance) -> String {
        let name = (printer.global_name)(instance.global);
        if instance.args.iter().all(|arg| *arg == InstanceArg::Plain) {
            return name;
        }
        let args: Vec<String> = instance
            .args
            .iter()
            .map(|arg| match arg {
                InstanceArg::Plain => "_".to_string(),
                InstanceArg::Type(key) | InstanceArg::Key(key) => {
                    self.keys.text(cx, printer.names, *key)
                }
            })
            .collect();
        format!("{name}({})", args.join(", "))
    }

    /// The key of a type argument, standing under
    /// `depth` variables of the caller.
    fn type_key(
        &mut self,
        cx: &mut Cx,
        levels: &mut LevelGraph,
        depth: Lvl,
        ty: &Value,
        origin: Origin,
    ) -> Result<TypeKey, LowerError> {
        match self.keys.key(cx, levels, depth, ty) {
            Ok(key) => Ok(key),
            Err(CoreError::Malformed) => Err(internal(
                origin,
                "a type argument is not a type of the caller's scope",
            )),
            Err(error) => Err(core_error(origin, error)),
        }
    }

    /// The instance being lowered, when it is of the same cycle of forward
    /// declarations as `asked`: the call is then a recursive one.
    fn caller_in_cycle(&self, asked: &Instance) -> Option<u32> {
        let group = self.group_of(asked.global);
        self.stack.last().copied().filter(|top| {
            self.entries
                .get(*top as usize)
                .is_some_and(|entry| self.group_of(entry.instance.global) == group)
        })
    }

    /// The length of the chain that ends at `last`, and the instance it
    /// started at.
    fn chain(&self, last: u32) -> (usize, Option<Instance>) {
        let mut length = 0usize;
        let mut at = Some(last);
        let mut first = last;
        while let Some(number) = at {
            let Some(entry) = self.entries.get(number as usize) else {
                break;
            };
            length = length.saturating_add(1);
            first = number;
            // A chain is at most as long as the table, since each link
            // points at an instance seen before.
            if length > self.entries.len() {
                break;
            }
            at = entry.parent;
        }
        (length, self.instance(first).cloned())
    }

    /// LUS6004: the new instance against every instance of its definition on
    /// the chains of the instances being lowered.
    fn check_recursion(
        &self,
        cx: &Cx,
        printer: Printer<'_>,
        asked: &Instance,
        call: Origin,
    ) -> Result<(), LowerError> {
        let group = self.group_of(asked.global);
        let new = type_args(asked);
        for &top in self.stack.iter().rev() {
            let mut at = Some(top);
            let mut steps = 0usize;
            while let Some(number) = at {
                let Some(entry) = self.entries.get(number as usize) else {
                    break;
                };
                if self.group_of(entry.instance.global) != group {
                    break;
                }
                if entry.instance.global == asked.global {
                    let old = type_args(&entry.instance);
                    let larger = self
                        .keys
                        .larger(cx, &new, &old)
                        .map_err(|error| core_error(call, error))?;
                    if larger {
                        return Err(LowerError::PolymorphicRecursion {
                            call,
                            building: entry.instance.clone(),
                            asked: asked.clone(),
                            building_text: self.text(cx, printer, &entry.instance),
                            asked_text: self.text(cx, printer, asked),
                        });
                    }
                }
                steps = steps.saturating_add(1);
                if steps > self.entries.len() {
                    break;
                }
                at = entry.parent;
            }
        }
        Ok(())
    }
}

/// The key of each place of an instance that a `Type`, a family or a key
/// fixes, and `None` at every other place: keys count in an instance as its
/// `Type` arguments do (`lang.md` 5).
fn type_args(instance: &Instance) -> Vec<Option<TypeKey>> {
    instance
        .args
        .iter()
        .map(|arg| match arg {
            InstanceArg::Type(key) | InstanceArg::Key(key) => Some(*key),
            InstanceArg::Plain => None,
        })
        .collect()
}

/// The type `main` has where the library declares `Ref`: it takes the `Host`
/// and gives it back (`lang.md` 4.2).
pub const MAIN_TYPE: &str = "function (host: Host) -> (host)";

/// The type `main` has where the library lends: a reader of the `Host`.
pub const LENT_MAIN_TYPE: &str = "function (host: Ref Host)";

/// The type `main` has to have, written as the source writes it: the one of
/// the library whose names the signature holds.
pub fn main_type(cx: &Cx) -> &'static str {
    if cx.signature().builtins().ref_type.is_some() {
        MAIN_TYPE
    } else {
        LENT_MAIN_TYPE
    }
}

/// Checks that `main` is a definition of the type the library in use gives
/// it (`lang.md` 4.2 and 5), or gives LUS6005.
///
/// Where the library declares `Ref`, an address is a value and the `Host` a
/// token: `main` is `function (host: Host) -> (host)`, one explicit binder
/// with no mark and a tuple of the one `Host` as the result. The token is
/// erased, so the function takes nothing and gives nothing. Where it does
/// not, `main` is `function (host: Ref Host)`, with no value: in the core
/// the lend written with a type is over a cell of its own, so a hidden
/// erased binder `c: Place` stands before `host`, whose type is `Ref(Host,
/// c)`, and the result is the `Unit` of a function with no value.
///
/// `Host` is the declared type the elaborator records in the builtins; a
/// `Host` a program declares itself is another type. The types are compared
/// by conversion, so an alias of one is the same type. The error writes the
/// type `main` has through `names`, and the type it should have.
pub fn main_of(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    info: &CheckInfo,
    names: &dyn Fn(Name) -> String,
    main: GlobalId,
) -> Result<(), LowerError> {
    let decl = *cx.signature().global(main).ok_or(internal(
        Origin::CHECKER,
        "a global the signature does not hold",
    ))?;
    let origin = origin_of(cx, decl.body.unwrap_or(decl.ty));
    let wrong = LowerError::WrongMain {
        origin,
        found: decl.ty,
        found_text: print_term(cx.store(), cx.signature(), names, decl.ty),
        expected: main_type(cx),
    };
    if decl.kind != GlobalKind::Def || !global_exists(cx, levels, info, main)? {
        return Err(wrong);
    }
    let builtins = *cx.signature().builtins();
    let Some(host) = builtins.host else {
        return Err(wrong);
    };
    let fits = if builtins.ref_type.is_some() {
        takes_and_gives_host(cx, levels, decl.ty, host)
    } else {
        let (Some(unit), Some(place)) = (builtins.unit, builtins.place) else {
            return Err(wrong);
        };
        has_main_type(cx, levels, decl.ty, Known { host, unit, place })
    };
    if fits.map_err(|error| core_error(origin, error))? {
        Ok(())
    } else {
        Err(wrong)
    }
}

// ---- main ----------------------------------------------------------------------

/// The declarations the type of `main` is made of.
#[derive(Clone, Copy)]
struct Known {
    host: GlobalId,
    unit: TypeConId,
    place: GlobalId,
}

/// Whether a closed type is `function (host: Ref Host)`: a hidden erased
/// binder of type `Place`, then one explicit binder with no mark whose type
/// lends `Host` over that place, and `Unit` as the result.
fn has_main_type(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    ty: TermId,
    known: Known,
) -> Result<bool, CoreError> {
    let Value::Pi(closure, _) = force(cx, eval(cx, &Env::empty(), ty)?)? else {
        return Ok(false);
    };
    let binders = cx
        .store()
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?;
    let [cell, binder] = binders else {
        return Ok(false);
    };
    if cell.written != Written::Ghost || cell.key {
        return Ok(false);
    }
    if binder.written != Written::None || binder.implicit || binder.key {
        return Ok(false);
    }
    let params = [Value::var(Lvl(0)), Value::var(Lvl(1))];
    let open = open_telescope(cx, &closure, &params, 0)?;
    let [cell_ty, param_ty] = open.as_slice() else {
        return Ok(false);
    };
    let (cell_ty, param_ty) = (cell_ty.ty.clone(), param_ty.ty.clone());
    let place = Value::Rigid(Head::Global(known.place), Vec::new());
    if !same(cx, levels, Lvl(0), &cell_ty, &place)? {
        return Ok(false);
    }
    let result = close_body(cx, &closure, &params, 0)?;
    let unit = Value::TypeCon(known.unit, Rc::from(Vec::new()));
    if !same(cx, levels, Lvl(2), &result, &unit)? {
        return Ok(false);
    }
    let host = Value::Rigid(Head::Global(known.host), Vec::new());
    lends_host(cx, levels, &param_ty, &host, &params[0])
}

/// Whether a closed type is `function (host: Host) -> (host)`: a function
/// that runs, of one explicit binder with no mark whose type is `Host`, to
/// the tuple of one field of that type.
fn takes_and_gives_host(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    ty: TermId,
    host: GlobalId,
) -> Result<bool, CoreError> {
    let Value::Pi(closure, class) = force(cx, eval(cx, &Env::empty(), ty)?)? else {
        return Ok(false);
    };
    if matches!(class, PiClass::Zero | PiClass::Tracked) {
        return Ok(false);
    }
    let binders = cx
        .store()
        .telescope(closure.telescope)
        .ok_or(CoreError::BadId)?;
    // Whether a call writes the token or leaves it to be found is the
    // checker's; the type says only what the function takes.
    let [binder] = binders else {
        return Ok(false);
    };
    if binder.written != Written::None || binder.key {
        return Ok(false);
    }
    let params = [Value::var(Lvl(0))];
    let open = open_telescope(cx, &closure, &params, 0)?;
    let [taken] = open.as_slice() else {
        return Ok(false);
    };
    let taken = taken.ty.clone();
    let host = Value::Rigid(Head::Global(host), Vec::new());
    if !same(cx, levels, Lvl(0), &taken, &host)? {
        return Ok(false);
    }
    let result = close_body(cx, &closure, &params, 0)?;
    let Value::TupleTy(fields, _) = force(cx, result)? else {
        return Ok(false);
    };
    let binders = cx
        .store()
        .telescope(fields.telescope)
        .ok_or(CoreError::BadId)?;
    let [field] = binders else {
        return Ok(false);
    };
    if field.written != Written::None {
        return Ok(false);
    }
    let field = field.ty;
    let given = eval(cx, &fields.env, field)?;
    same(cx, levels, Lvl(1), &given, &host)
}

/// Whether a type is `Ref(Host, c)`: a reader of `Host` over the cell `c`,
/// the hidden binder before it.
fn lends_host(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    ty: &Value,
    host: &Value,
    cell: &Value,
) -> Result<bool, CoreError> {
    let Value::Lent(LendKind::Ref, lent) = force(cx, ty.clone())? else {
        return Ok(false);
    };
    let (held, at) = &*lent;
    let PlaceValue::Abstract(at) = at else {
        return Ok(false);
    };
    Ok(same(cx, levels, Lvl(2), held, host)? && same(cx, levels, Lvl(2), at, cell)?)
}

/// Whether two values are one by conversion, with nothing solved.
fn same(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    depth: Lvl,
    one: &Value,
    other: &Value,
) -> Result<bool, CoreError> {
    let at = ConvAt {
        depth,
        mode: ConvMode::Full,
        origin: Origin::CHECKER,
    };
    Ok(convert(cx, levels, at, one, other, &mut NoSolving)?.is_equal())
}

// ---- the cycles ------------------------------------------------------------------

/// The cycle of forward declarations of each global, by `GlobalId`: the
/// strongly connected components of "the body of `a` mentions `b`"
/// (`lang.md` 2.8), numbered callees first.
fn groups(cx: &Cx) -> Result<Vec<u32>, CoreError> {
    let count = cx.signature().global_count() as usize;
    let mut edges = Vec::with_capacity(count);
    for index in 0..count {
        let id = GlobalId::new(u32::try_from(index).map_err(|_| CoreError::TooDeep)?);
        let body = cx.signature().global(id).ok_or(CoreError::BadId)?.body;
        edges.push(match body {
            Some(body) => mentions(cx.store(), body)?,
            None => Vec::new(),
        });
    }
    let mut out = vec![0u32; count];
    for (number, group) in components(count, &edges).iter().enumerate() {
        let number = u32::try_from(number).map_err(|_| CoreError::TooDeep)?;
        for &member in group {
            if let Some(slot) = out.get_mut(member) {
                *slot = number;
            }
        }
    }
    Ok(out)
}

/// The globals a term mentions, each once, in order of their ids.
fn mentions(store: &TermStore, root: TermId) -> Result<Vec<usize>, CoreError> {
    let mut seen = vec![false; store.term_count() as usize];
    let mut todo = vec![root];
    let mut out = Vec::new();
    while let Some(id) = todo.pop() {
        let Some(slot) = seen.get_mut(id.index() as usize) else {
            return Err(CoreError::BadId);
        };
        if *slot {
            continue;
        }
        *slot = true;
        let term = store.term(id).ok_or(CoreError::BadId)?;
        if let Term::Global(global) = term {
            out.push(global.index() as usize);
        }
        children(store, &term, &mut todo)?;
    }
    out.sort_unstable();
    out.dedup();
    Ok(out)
}

/// The strongly connected components of a graph over `0..count`, callees
/// first. This is Tarjan's algorithm with a stack of its own, so thousands of
/// definitions never go deep on the machine stack.
fn components(count: usize, edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let mut index: Vec<Option<usize>> = vec![None; count];
    let mut low = vec![0usize; count];
    let mut on_stack = vec![false; count];
    let mut stack: Vec<usize> = Vec::new();
    let mut next = 0usize;
    let mut out = Vec::new();
    for start in 0..count {
        if index.get(start).copied().flatten().is_some() {
            continue;
        }
        let mut work: Vec<(usize, usize)> = vec![(start, 0)];
        open(
            start,
            &mut index,
            &mut low,
            &mut on_stack,
            &mut stack,
            &mut next,
        );
        while let Some((node, at)) = work.pop() {
            let neighbours = edges.get(node).map(Vec::as_slice).unwrap_or(&[]);
            if let Some(&to) = neighbours.get(at) {
                work.push((node, at.saturating_add(1)));
                match index.get(to).copied().flatten() {
                    None if to < count => {
                        open(
                            to,
                            &mut index,
                            &mut low,
                            &mut on_stack,
                            &mut stack,
                            &mut next,
                        );
                        work.push((to, 0));
                    }
                    None => {}
                    Some(number) if on_stack.get(to).copied().unwrap_or(false) => {
                        lower(&mut low, node, number);
                    }
                    Some(_) => {}
                }
                continue;
            }
            let node_low = low.get(node).copied().unwrap_or(0);
            if index.get(node).copied().flatten() == Some(node_low) {
                let mut group = Vec::new();
                while let Some(top) = stack.pop() {
                    if let Some(flag) = on_stack.get_mut(top) {
                        *flag = false;
                    }
                    group.push(top);
                    if top == node {
                        break;
                    }
                }
                group.sort_unstable();
                out.push(group);
            }
            if let Some(&(parent, _)) = work.last() {
                lower(&mut low, parent, node_low);
            }
        }
    }
    out
}

/// Gives a node its number and puts it on the stack of the walk above.
fn open(
    node: usize,
    index: &mut [Option<usize>],
    low: &mut [usize],
    on_stack: &mut [bool],
    stack: &mut Vec<usize>,
    next: &mut usize,
) {
    if let Some(slot) = index.get_mut(node) {
        *slot = Some(*next);
    }
    if let Some(slot) = low.get_mut(node) {
        *slot = *next;
    }
    if let Some(slot) = on_stack.get_mut(node) {
        *slot = true;
    }
    stack.push(node);
    *next = next.saturating_add(1);
}

/// Lowers the low link of a node to `value` when that is lower.
fn lower(low: &mut [usize], node: usize, value: usize) {
    if let Some(slot) = low.get_mut(node) {
        *slot = (*slot).min(value);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_components_come_callees_first() {
        // 0 -> 1 -> 2 -> 1, and 3 alone.
        let edges = vec![vec![1], vec![2], vec![1], vec![]];
        let found = components(4, &edges);
        assert_eq!(found, vec![vec![1, 2], vec![0], vec![3]]);
    }

    #[test]
    fn an_edge_past_the_graph_is_left_out() {
        let edges = vec![vec![7]];
        assert_eq!(components(1, &edges), vec![vec![0]]);
    }
}
