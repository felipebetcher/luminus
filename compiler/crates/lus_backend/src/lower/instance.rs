//! The instances of the program: the table of every instance of a definition
//! that a runtime position reaches from `main`, each lowered once. They are
//! finite: no instance binder grows back into itself along a cycle of
//! forward declarations, which the checker refuses at the definition
//! (`lang.md` 2.15 and 5, LUS6004), so the table has no bound of its own.
//!
//! **The worklist** is the table in the order instances were first seen: an
//! instance is lowered once, after every instance seen before it.
//!
//! **What an instance fixes.** A `Type` binder, a binder of a family type
//! and a key (`lang.md` 2.15) get the key of their argument, with every variable of the caller folded
//! into one placeholder (`types.rs`): the layout cannot depend on an erased
//! value, so `ArrayList(u64, items)` and `ArrayList(u64, other)` are one instance. A
//! variable of the caller whose sort is `ghost Type` keeps its class there. A
//! parameter of function type fixes nothing: a function value is a code
//! address whatever function it is, since a lambda captures erased variables
//! only (`lang.md` 5).
//!
//! **Names.** An instance is named `NAME` when it fixes nothing and `NAME.N`
//! otherwise, `N` its number in the order instances were first seen, and
//! `NAME` the qualified name of the global (`vec.new`). The text is then
//! rewritten by `names.rs`, whose rewriting is injective, so no two
//! functions share a name.

use std::collections::BTreeMap;

use lus_core::components::components;
use lus_core::eval::{Cx, close_body, eval, force, open_telescope};
use lus_core::level::LevelGraph;
use lus_core::print::print_term;
use lus_core::value::{Env, Head, UnfoldHead, Value};
use lus_term::check::CheckInfo;
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{GlobalId, Lvl, Name, Origin, TermId, TypeConId};
use lus_term::library::Known;
use lus_term::signature::GlobalKind;
use lus_term::store::TermStore;
use lus_term::term::{PiClass, Term, Written};

use super::erase::{Scope, core_error, global_exists, internal, is_type_or_family, origin_of};
use super::names::rewrite;
use super::types::{TypeKeys, children};
use super::{Instance, InstanceArg, LowerError, TypeKey};

/// The value a key stands for in its instance: its argument, as it runs
/// (`lang.md` 2.15). A key given a constant is the constant as its name
/// unfolds, through any aliases: each array in it, at any depth, is the list
/// of its full cells (`lang.md` 2.10), which is how the core reads an array,
/// and the lowering writes it back as the literal it is. A function names
/// nothing, and stays as it is.
fn key_value<'r>(cx: &Cx<'r>, arg: &Value<'r>) -> Result<Value<'r>, CoreError> {
    let mut at = *arg;
    for _ in 0..MAX_DEPTH {
        let Value::Unfold(UnfoldHead::Global(id, ..), spine, work) = &at else {
            return Ok(at);
        };
        let Some(decl) = cx.signature().global(*id) else {
            return Ok(at);
        };
        let body = match decl.body() {
            Some(body) if spine.is_empty() && decl.kind == GlobalKind::Def => body,
            _ => return Ok(at),
        };
        if matches!(cx.store().term(body), Some(Term::Lam(..) | Term::Fix(_))) {
            return Ok(at);
        }
        at = work.get(cx, 0)?;
    }
    Err(CoreError::TooDeep)
}

/// The table of instances, the worklist, and the table of keys their
/// arguments are made of.
pub struct Instances<'r> {
    table: BTreeMap<Instance, u32>,
    entries: Vec<Instance>,
    cursor: usize,
    keys: TypeKeys<'r>,
    groups: Vec<u32>,
}

impl<'r> Instances<'r> {
    /// An empty table for the globals of `cx`, with the cycles of forward
    /// declarations found from which body mentions which global.
    pub fn new(cx: &Cx<'r>) -> Result<Instances<'r>, LowerError> {
        let groups = groups(cx).map_err(|error| core_error(Origin::CHECKER, error))?;
        Ok(Instances {
            table: BTreeMap::new(),
            entries: Vec::new(),
            cursor: 0,
            keys: TypeKeys::new(),
            groups,
        })
    }

    /// The keys the arguments of the instances are made of.
    pub fn keys(&self) -> &TypeKeys<'r> {
        &self.keys
    }

    /// The same, to intern more types.
    pub fn keys_mut(&mut self) -> &mut TypeKeys<'r> {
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
        self.entries.get(number as usize)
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
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        scope: &Scope<'r>,
        global: GlobalId,
        args: &[Value<'r>],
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
            let binder_ty = force(cx, binder.ty).map_err(fail)?;
            let key = written.get(place).copied().unwrap_or(false);
            let made = if key || is_type_or_family(cx, depth, &binder_ty).map_err(fail)? {
                // A variable of the caller of class `ghost` keeps its class in
                // the key (`types.rs`). A key's value is closed, so it names
                // no runtime variable of the caller (`lang.md` 2.15).
                let arg = match key {
                    true => key_value(cx, arg).map_err(fail)?,
                    false => *arg,
                };
                let arg = self
                    .keys
                    .close_erased(cx, levels, scope.locals(), depth, &arg)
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
    pub fn has_one_instance(&self, cx: &mut Cx<'r>, global: GlobalId) -> Result<bool, LowerError> {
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
            let binder_ty = force(cx, binder.ty).map_err(fail)?;
            if *key || is_type_or_family(cx, depth, &binder_ty).map_err(fail)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Takes an instance a call asks for: its number, new or known, and onto
    /// the worklist when it is new.
    pub fn enter(&mut self, instance: Instance, call: Origin) -> Result<u32, LowerError> {
        if let Some(number) = self.table.get(&instance) {
            return Ok(*number);
        }
        let number = u32::try_from(self.entries.len())
            .map_err(|_| internal(call, "more instances than a table holds"))?;
        self.table.insert(instance.clone(), number);
        self.entries.push(instance);
        Ok(number)
    }

    /// The next instance to lower, in the order they were first seen.
    // The worklist grows while it is read: lowering one instance enters
    // more. An `Iterator` would hold the table borrowed the whole time.
    #[allow(clippy::should_implement_trait)]
    pub fn next(&mut self) -> Option<Instance> {
        let entry = self.entries.get(self.cursor)?;
        self.cursor = self.cursor.saturating_add(1);
        Some(entry.clone())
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
            self.entries
                .iter()
                .take(number as usize)
                .any(|entry| entry.global != instance.global && global_name(entry.global) == base)
        });
        let text = match number {
            Some(_) if plain && !shared => base,
            Some(number) => format!("{base}.{number}"),
            None => format!("{base}.?"),
        };
        rewrite(&text)
    }

    /// The key of a type argument, standing under
    /// `depth` variables of the caller.
    fn type_key(
        &mut self,
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        depth: Lvl,
        ty: &Value<'r>,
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
}

/// The types `main` may have: it takes the `Host` with nothing done, and
/// gives it back with whatever was done, or an `Exited`, or either in a
/// `Result` (`lang.md` 4.2).
pub const MAIN_TYPE: &str = "function (host: Host(.Nil)) -> (host: Host(_)), or -> Exited, or -> Result((host: Host(_)), Exited)";

/// Checks that `main` is a definition of the type the language gives it
/// (`lang.md` 4.2 and 5), or gives LUS6005.
///
/// An address is a value and the `Host` a token: `main` is
/// `function (host: Host(.Nil)) -> (host: Host(_))`, one explicit binder
/// with no mark and a tuple of the trace and the `Host` as the result. The
/// token and the trace are erased, so the function takes nothing and gives
/// nothing.
///
/// `Host` is the declared type the elaborator records in the builtins; a
/// `Host` a program declares itself is another type. The types are compared
/// by conversion, so an alias of one is the same type. The error writes the
/// type `main` has through `names`, and the type it should have.
pub fn main_of<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    info: &CheckInfo,
    names: &dyn Fn(Name) -> String,
    main: GlobalId,
) -> Result<(), LowerError> {
    let decl = *cx.signature().global(main).ok_or(internal(
        Origin::CHECKER,
        "a global the signature does not hold",
    ))?;
    let origin = origin_of(cx, decl.body().unwrap_or(decl.ty));
    let wrong = LowerError::WrongMain {
        origin,
        found: decl.ty,
        found_text: print_term(cx.store(), cx.signature(), names, decl.ty),
        expected: MAIN_TYPE,
    };
    if decl.kind != GlobalKind::Def || !global_exists(cx, levels, info, main)? {
        return Err(wrong);
    }
    let builtins = cx.signature().builtins();
    let Some(host) = builtins.global(Known::EffectsHost) else {
        return Err(wrong);
    };
    let ends = (
        builtins.type_con(Known::EffectsExited),
        builtins.type_con(Known::PreludeResult),
    );
    let fits = takes_and_gives_host(cx, decl.ty, host, ends);
    if fits.map_err(|error| core_error(origin, error))? {
        Ok(())
    } else {
        Err(wrong)
    }
}

// ---- main ----------------------------------------------------------------------

/// Whether a closed type is `function (host: Host(.Nil)) -> (host:
/// Host(_))`: a function that runs, of one explicit binder with no mark whose
/// type is the `Host` with nothing done, to the tuple of an erased trace and
/// the `Host` at it, or to `Exited`, or to the `Result` of the two.
fn takes_and_gives_host<'r>(
    cx: &mut Cx<'r>,
    ty: TermId,
    host: GlobalId,
    (exited, result): (Option<TypeConId>, Option<TypeConId>),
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
    let taken = taken.ty;
    let nil = cx.signature().builtins().ctor(Known::PreludeListNil);
    let at_start = |cx: &Cx<'r>, done: &Value<'r>| -> Result<bool, CoreError> {
        Ok(matches!(force(cx, *done)?, Value::Ctor(id, _, ..) if Some(id) == nil))
    };
    match host_at(cx, &taken, host)? {
        Some(done) if at_start(cx, &done)? => {}
        _ => return Ok(false),
    }
    let given = force(cx, close_body(cx, &closure, &params, 0)?)?;
    let is_exited = |ty: &Value<'r>| matches!(ty, Value::TypeCon(id, args, ..) if Some(*id) == exited && args.is_empty());
    let given = match given {
        Value::TypeCon(id, args, ..) if Some(id) == result && args.len() == 2 => {
            if !is_exited(&force(cx, args[1])?) {
                return Ok(false);
            }
            force(cx, args[0])?
        }
        other if is_exited(&other) => return Ok(true),
        other => other,
    };
    let Value::TupleTy(fields, _) = given else {
        return Ok(false);
    };
    let binders = cx
        .store()
        .telescope(fields.telescope)
        .ok_or(CoreError::BadId)?;
    // The trace is the field the `_` of `Host(_)` adds, in front of the
    // `Host` (`lang.md` 2.3).
    let [_, field] = binders else {
        return Ok(false);
    };
    if field.written != Written::None {
        return Ok(false);
    }
    let field = field.ty;
    let env = fields.env.push(cx.region(), Value::var(Lvl(1)));
    let given = eval(cx, &env, field)?;
    Ok(match host_at(cx, &given, host)? {
        Some(done) => matches!(
            force(cx, done)?,
            Value::Rigid(Head::Var(Lvl(1)), spine) if spine.is_empty()
        ),
        None => false,
    })
}

/// The trace a type of the `Host` is at, or `None` for any other type.
fn host_at<'r>(
    cx: &Cx<'r>,
    ty: &Value<'r>,
    host: GlobalId,
) -> Result<Option<Value<'r>>, CoreError> {
    let ty = force(cx, *ty)?;
    let Some((id, [lus_core::value::Elim::App(args)])) = ty.global_spine() else {
        return Ok(None);
    };
    Ok(match (id == host, &**args) {
        (true, [done]) => Some(*done),
        _ => None,
    })
}

// ---- the cycles ------------------------------------------------------------------

/// The cycle of forward declarations of each global, by `GlobalId`: the
/// strongly connected components of "the body of `a` mentions `b`"
/// (`lang.md` 2.8), numbered callees first.
fn groups<'r>(cx: &Cx<'r>) -> Result<Vec<u32>, CoreError> {
    let count = cx.signature().global_count() as usize;
    let mut edges = Vec::with_capacity(count);
    for index in 0..count {
        let id = GlobalId::new(u32::try_from(index).map_err(|_| CoreError::TooDeep)?);
        let body = cx.signature().global(id).ok_or(CoreError::BadId)?.body();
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
        if let Term::Global(global, ..) = term {
            out.push(global.index() as usize);
        }
        children(store, &term, &mut todo)?;
    }
    out.sort_unstable();
    out.dedup();
    Ok(out)
}
