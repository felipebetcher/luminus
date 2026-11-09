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

use lus_kernel::eval::{self, eval, unfold_once, whnf};
use lus_term::check::CheckInfo;
use lus_term::components::components;
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{GlobalId, Lvl, Origin, TermId, TypeConId};
use lus_term::library::Known;
use lus_term::signature::{GlobalKind, Signature};
use lus_term::store::TermStore;
use lus_term::term::{PiClass, Term, Written};

use super::erase::{Scope, core_error, global_exists, internal, is_type_or_family, origin_of};
use super::judge::{Elim, Env, Judge, Judged, Value, ValueKind};
use super::names::rewrite;
use super::types::{TypeKeys, children};
use super::{Instance, InstanceArg, LowerError, TypeKey};

/// The value a key stands for in its instance: its argument, as it runs
/// (`lang.md` 2.15). A key given a constant is the constant as its name
/// unfolds, through any aliases: each array in it, at any depth, is the list
/// of its full cells (`lang.md` 2.10), which is how the kernel reads an
/// array, and the lowering writes it back as the literal it is. A function
/// names nothing, and stays as it is.
fn key_value(judge: &mut Judge<'_>, arg: &Value, origin: Origin) -> Result<Value, LowerError> {
    let mut at = arg.clone();
    for _ in 0..MAX_DEPTH {
        let ValueKind::Global(id, spine, ..) = at.kind() else {
            return Ok(at);
        };
        let Some(decl) = judge.signature.global(*id) else {
            return Ok(at);
        };
        let body = match decl.body() {
            Some(body) if spine.is_empty() && decl.kind == GlobalKind::Def => body,
            _ => return Ok(at),
        };
        if matches!(judge.store.term(body), Some(Term::Lam(..) | Term::Fix(_))) {
            return Ok(at);
        }
        match unfold_once(judge, &at).at(origin)? {
            Some(next) => at = next,
            None => return Ok(at),
        }
    }
    Err(LowerError::TooDeep { origin })
}

/// The table of instances, the worklist, and the table of keys their
/// arguments are made of.
pub struct Instances {
    table: BTreeMap<Instance, u32>,
    entries: Vec<Instance>,
    cursor: usize,
    keys: TypeKeys,
    groups: Vec<u32>,
}

impl Instances {
    /// An empty table for the globals of `signature`, with the cycles of
    /// forward declarations found from which body mentions which global.
    pub fn new(store: &TermStore, signature: &Signature) -> Result<Instances, LowerError> {
        let groups =
            groups(store, signature).map_err(|error| core_error(Origin::CHECKER, error))?;
        Ok(Instances {
            table: BTreeMap::new(),
            entries: Vec::new(),
            cursor: 0,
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
        judge: &mut Judge<'_>,
        scope: &Scope,
        global: GlobalId,
        args: &[Value],
    ) -> Result<Instance, LowerError> {
        let decl = *judge.signature.global(global).ok_or(internal(
            Origin::CHECKER,
            "a global the signature does not hold",
        ))?;
        let origin = origin_of(judge, decl.ty);
        let ty = eval::declared_type(judge, global, origin).at(origin)?;
        let ty = whnf(judge, &ty).at(origin)?;
        let ValueKind::Pi(telescope, ..) = ty.kind() else {
            if args.is_empty() {
                return Ok(Instance {
                    global,
                    args: Vec::new(),
                });
            }
            return Err(internal(origin, "a call of a global that takes nothing"));
        };
        let binders = eval::binders(judge, telescope, origin).at(origin)?;
        let depth = scope.depth();
        let mut out = Vec::with_capacity(binders.len());
        for (place, (binder, arg)) in binders.iter().zip(args.iter()).enumerate() {
            let earlier = args.get(..place).unwrap_or(&[]);
            let binder_ty = eval::binder_type(judge, telescope, binder, earlier).at(origin)?;
            let key = binder.key;
            let made = if key || is_type_or_family(judge, depth, &binder_ty)? {
                // A variable of the caller of class `ghost` keeps its class in
                // the key (`types.rs`). A key's value is closed, so it names
                // no runtime variable of the caller (`lang.md` 2.15).
                let arg = match key {
                    true => key_value(judge, arg, origin)?,
                    false => arg.clone(),
                };
                let arg = self.keys.close_erased(judge, scope.cx(), &arg)?;
                let made = self.type_key(judge, depth, &arg, origin)?;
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
    pub fn has_one_instance(
        &self,
        judge: &mut Judge<'_>,
        global: GlobalId,
    ) -> Result<bool, LowerError> {
        let decl = *judge.signature.global(global).ok_or(internal(
            Origin::CHECKER,
            "a global the signature does not hold",
        ))?;
        let origin = origin_of(judge, decl.ty);
        let ty = eval::declared_type(judge, global, origin).at(origin)?;
        let ty = whnf(judge, &ty).at(origin)?;
        let ValueKind::Pi(telescope, ..) = ty.kind() else {
            return Ok(true);
        };
        let binders = eval::binders(judge, telescope, origin).at(origin)?;
        let fresh = eval::fresh(Lvl(0), binders.len());
        let depth = Lvl(u32::try_from(binders.len()).unwrap_or(u32::MAX));
        for (place, binder) in binders.iter().enumerate() {
            let earlier = fresh.get(..place).unwrap_or(&[]);
            let binder_ty = eval::binder_type(judge, telescope, binder, earlier).at(origin)?;
            if binder.key || is_type_or_family(judge, depth, &binder_ty)? {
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
        judge: &mut Judge<'_>,
        depth: Lvl,
        ty: &Value,
        origin: Origin,
    ) -> Result<TypeKey, LowerError> {
        match self.keys.key(judge, depth, ty) {
            Ok(key) => Ok(key),
            Err(LowerError::Internal { what, .. }) => Err(internal(origin, what)),
            Err(error) => Err(error),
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
/// `Host` a program declares itself is another type. The types are read as
/// the kernel's values, so an alias of one is the same type. The error gives
/// the type `main` is declared with, and the type it should have.
pub fn main_of(judge: &mut Judge<'_>, _info: &CheckInfo, main: GlobalId) -> Result<(), LowerError> {
    let decl = *judge.signature.global(main).ok_or(internal(
        Origin::CHECKER,
        "a global the signature does not hold",
    ))?;
    let origin = origin_of(judge, decl.body().unwrap_or(decl.ty));
    let wrong = LowerError::WrongMain {
        origin,
        found: decl.ty,
        expected: MAIN_TYPE,
    };
    if decl.kind != GlobalKind::Def || !global_exists(judge, main)? {
        return Err(wrong);
    }
    let builtins = *judge.signature.builtins();
    let Some(host) = builtins.global(Known::EffectsHost) else {
        return Err(wrong);
    };
    let ends = (
        builtins.type_con(Known::EffectsExited),
        builtins.type_con(Known::PreludeResult),
    );
    if takes_and_gives_host(judge, decl.ty, host, ends).at(origin)? {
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
fn takes_and_gives_host(
    judge: &mut Judge<'_>,
    ty: TermId,
    host: GlobalId,
    (exited, result): (Option<TypeConId>, Option<TypeConId>),
) -> Result<bool, lus_kernel::Refusal> {
    let origin = Origin::CHECKER;
    let ty = eval(judge, &Env::new(), ty)?;
    let ty = whnf(judge, &ty)?;
    let ValueKind::Pi(telescope, closure, class) = ty.kind() else {
        return Ok(false);
    };
    if matches!(class, PiClass::Zero | PiClass::Tracked) {
        return Ok(false);
    }
    let binders = eval::binders(judge, telescope, origin)?;
    // Whether a call writes the token or leaves it to be found is the
    // checker's; the type says only what the function takes.
    let [binder] = binders.as_slice() else {
        return Ok(false);
    };
    if binder.written != Written::None || binder.key {
        return Ok(false);
    }
    let params = [Value::var(Lvl(0))];
    let taken = eval::binder_type(judge, telescope, binder, &[])?;
    let nil = judge.signature.builtins().ctor(Known::PreludeListNil);
    match host_at(judge, &taken, host)? {
        Some(done) => {
            let done = whnf(judge, &done)?;
            if !matches!(done.kind(), ValueKind::Ctor(id, ..) if Some(*id) == nil) {
                return Ok(false);
            }
        }
        None => return Ok(false),
    }
    let given = eval::open(judge, closure, &params, origin)?;
    let given = whnf(judge, &given)?;
    let is_exited = |ty: &Value| matches!(ty.kind(), ValueKind::TypeCon(id, args, ..) if Some(*id) == exited && args.is_empty());
    let given = match given.kind() {
        ValueKind::TypeCon(id, args, ..) if Some(*id) == result && args.len() == 2 => {
            let (ok, err) = (args[0].clone(), args[1].clone());
            if !is_exited(&whnf(judge, &err)?) {
                return Ok(false);
            }
            whnf(judge, &ok)?
        }
        _ if is_exited(&given) => return Ok(true),
        _ => given,
    };
    let ValueKind::TupleTy(fields, _) = given.kind() else {
        return Ok(false);
    };
    let binders = eval::binders(judge, fields, origin)?;
    // The trace is the field the `_` of `Host(_)` adds, in front of the
    // `Host` (`lang.md` 2.3).
    let [_, field] = binders.as_slice() else {
        return Ok(false);
    };
    if field.written != Written::None {
        return Ok(false);
    }
    let trace = Value::var(Lvl(1));
    let given = eval::binder_type(judge, fields, field, std::slice::from_ref(&trace))?;
    Ok(match host_at(judge, &given, host)? {
        Some(done) => {
            let done = whnf(judge, &done)?;
            matches!(done.kind(), ValueKind::Var(Lvl(1), spine) if spine.is_empty())
        }
        None => false,
    })
}

/// The trace a type of the `Host` is at, or `None` for any other type.
fn host_at(
    judge: &mut Judge<'_>,
    ty: &Value,
    host: GlobalId,
) -> Result<Option<Value>, lus_kernel::Refusal> {
    let ty = whnf(judge, ty)?;
    let ValueKind::Global(id, spine, ..) = ty.kind() else {
        return Ok(None);
    };
    Ok(match (*id == host, spine.as_ref()) {
        (true, [Elim::App(args)]) => match args.as_ref() {
            [done] => Some(done.clone()),
            _ => None,
        },
        _ => None,
    })
}

// ---- the cycles ------------------------------------------------------------------

/// The cycle of forward declarations of each global, by `GlobalId`: the
/// strongly connected components of "the body of `a` mentions `b`"
/// (`lang.md` 2.8), numbered callees first.
fn groups(store: &TermStore, signature: &Signature) -> Result<Vec<u32>, CoreError> {
    let count = signature.global_count() as usize;
    let mut edges = Vec::with_capacity(count);
    for index in 0..count {
        let id = GlobalId::new(u32::try_from(index).map_err(|_| CoreError::TooDeep)?);
        let body = signature.global(id).ok_or(CoreError::BadId)?.body();
        edges.push(match body {
            Some(body) => mentions(store, body)?,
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
