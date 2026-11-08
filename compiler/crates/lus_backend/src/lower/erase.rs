//! Erasure, asked as a judgment and never run as a pass: whether a binder, a
//! binding, a field, a loop state or a definition exists at runtime, and what
//! kind of `match` a `match` is. The answer rests on the class of the type at
//! the instance and the mark written on the binder (`lang.md` 1.1 and 1.2),
//! and on the size of the type (`lang.md` 3.3), and on nothing else
//! (`lang.md` 5).
//!
//! **The scope.** Every judgment reads a type under the binders it stands
//! in, so it takes a [`Scope`]: the typing context of the core with, for each
//! binder, what it is at runtime. The scope of an instance starts with the
//! placeholder its keys fold the caller's variables into (`types.rs`), then
//! holds the definition's binders. A `Type` or family binder of an instance
//! is defined in it as the argument the instance gives, so a type evaluated
//! in the scope is the type at that instance. Every other binder is a
//! variable.
//!
//! **Three answers, not two.** A binder written `ghost`, or whose type is of class
//! `ghost` at the instance, is nothing at runtime, and no runtime position may
//! name it; a type and a family of types are of class `ghost` (`lang.md` 1.3 rule
//! 3). A binder of class `linear` or `free` whose type has no size is named at runtime
//! (a value of `Unit`) but holds no leaf. Only the third kind
//! exists: a runtime class and a type with a size.
//!
//! **A token is erased, and still named.** A binder held `tracked` is not in
//! the program (`lang.md` 1.1), so it is erased exactly as one held at `ghost`
//! is. The checker counts it all the same, so the body names it where a
//! token goes: such a mention is nothing, and no error. The scope keeps
//! which erased binders are held `tracked` for that, and for a `match`: a
//! value held `tracked` has no tag, whatever its type (`lang.md` 2.4).
//!
//! **The size of a field is asked above every field.** The size judgment
//! opens fresh variables from the depth it is given. The fields of a branch
//! may be defined by what the branch teaches, so a fresh variable at the
//! level of a later field would read that field's value. Every field of a
//! branch, of a constructor and of a tuple type is therefore asked at the
//! depth above all of them, and so is every binder of a signature.

use lus_core::check::action::binds_a_new_value;
use lus_core::check::ends::runtime_may_not_end_at;
use lus_core::check::nosize::no_size;
use lus_core::check::typing::{
    Entered, Locals, class_above, class_at, enter_lowered_branch, field_type_at, held_at,
    leave_branch, type_of_at,
};
use lus_core::class::{self, Class4, class_of};
use lus_core::eval::{Cx, close_body, eval, force};
use lus_core::index_unify::{Equation, Indices, index_types, unify_indices_at};
use lus_core::level::LevelGraph;
use lus_core::value::{Closure, Elim, Env, Head, Value};
use lus_term::check::{CheckInfo, Kind};
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{Class, CtorId, GlobalId, LetId, Lvl, Mark, Origin};
use lus_term::ids::{TelescopeId, TermId};
use lus_term::signature::GlobalKind;
use lus_term::term::{Binder, BranchData, MatchData, PiClass, SortClass, Term, Written};

use super::types::{PLACEHOLDER, TypeKeys};
use super::{ErasedUse, Instance, InstanceArg, LowerError};

/// What a binder is at runtime.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Presence {
    /// Nothing: it is written `ghost` or `tracked`, or its type is of class `ghost`
    /// or `tracked` at the instance; a type and a family of types are of
    /// class `ghost` (`lang.md` 1.3 rule 3). No runtime position names one held
    /// at `ghost`, and a mention of one held `tracked` is nothing.
    Erased,
    /// Named at runtime, and nothing to hold: a runtime class on a type with
    /// no size (`lang.md` 3.3). It lowers to no leaf.
    Empty,
    /// It exists: a runtime class on a type with a size. It has the leaves of
    /// its type.
    Leaves,
}

impl Presence {
    /// True when the binder exists at runtime, which is `Leaves` only.
    pub fn exists(self) -> bool {
        self == Presence::Leaves
    }
}

/// How a `match` in a runtime position is lowered (`lang.md` 1.3 rule 5 and
/// section 5).
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum MatchKind {
    /// A jump on the tag: the scrutinee's type has two constructors or more,
    /// a size and a tag.
    Switch,
    /// No instruction: the type has one constructor, or is a tuple type, or
    /// the match has one branch on a value of no size. The branch is lowered
    /// with the fields that exist.
    OneBranch,
    /// No constructor fits: the block ends in `Unreachable`.
    Refuted,
    /// The type is laid out as this constructor alone, since no other is
    /// ever built: its branch, or the catch-all, is lowered with the fields
    /// that exist, as for a type of one constructor.
    Alone(CtorId),
    /// A value with no tag to read, of no size, held `tracked` or of a type
    /// that needs no tag, whose type has several constructors, of which
    /// exactly this one unifies with the scrutinee's type at this instance.
    /// Its branch, or the catch-all, is lowered and no tag is read: the
    /// fields of a value in the program are read from its block.
    OneOf(CtorId),
}

/// Where a value is held, as far as the lowering reads it: the three rows of
/// the table of `lang.md` 2.4.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Held {
    /// At `linear` or `free`: the value is in the program.
    Program,
    /// `tracked`: the value is a token, or a value whose tokens are counted
    /// and whose bytes are not there. It has no tag.
    Tracked,
    /// At `ghost`: the value exists only for the checker.
    Erased,
}

impl Held {
    /// The row of a class.
    pub fn of(class: Class) -> Held {
        match class {
            Class::One | Class::Many => Held::Program,
            Class::Tracked => Held::Tracked,
            Class::Zero => Held::Erased,
        }
    }

    /// A class of the row. `linear` and `free` hold a field of a class that is known
    /// alike, so `linear` stands for both.
    fn class(self) -> Class {
        match self {
            Held::Program => Class::One,
            Held::Tracked => Class::Tracked,
            Held::Erased => Class::Zero,
        }
    }
}

/// One binder of a [`Scope`], beside what the typing context holds of it.
#[derive(Clone, Debug)]
struct Slot {
    presence: Presence,
    /// How many times a variable may be used at runtime, the class of its
    /// type. A binding has none.
    mark: Option<Mark>,
    /// True when the binder is held `tracked` (`lang.md` 1.1).
    tracked: bool,
}

/// The binders a term of an instance stands under: their types and values as
/// the core's typing context holds them, and what each is at runtime.
///
/// A `Type` binder of the instance and every transparent binding are defined,
/// so evaluation sees through them; every other binder is a variable. The
/// binders of the definition come first, at levels `0..n`.
#[derive(Clone, Debug)]
pub struct Scope<'r> {
    locals: Locals<'r>,
    slots: Vec<Slot>,
}

impl<'r> Scope<'r> {
    /// A scope with no binder, which is where a closed term stands.
    pub fn new(region: &'r lus_core::region::Region) -> Scope<'r> {
        Scope {
            locals: Locals::new(region),
            slots: Vec::new(),
        }
    }

    /// The typing context of the core, for `type_of` and its kin.
    pub fn locals(&self) -> &Locals<'r> {
        &self.locals
    }

    /// What the binders stand for, which is what a term of this scope is
    /// evaluated in.
    pub fn env(&self) -> &Env<'r> {
        self.locals.env()
    }

    /// How many binders are in scope, as the level the next one takes.
    pub fn depth(&self) -> Lvl {
        self.locals.depth()
    }

    /// How many binders are in scope, which is what [`Scope::truncate`] takes
    /// back.
    pub fn len(&self) -> usize {
        self.slots.len()
    }

    /// True when no binder is in scope.
    pub fn is_empty(&self) -> bool {
        self.slots.is_empty()
    }

    /// What the binder at a level is at runtime, or `None` when no binder is
    /// there.
    pub fn presence(&self, level: Lvl) -> Option<Presence> {
        self.slots.get(level.0 as usize).map(|slot| slot.presence)
    }

    /// True when the binder at a level exists at runtime.
    pub fn exists(&self, level: Lvl) -> bool {
        self.presence(level).is_some_and(Presence::exists)
    }

    /// How many times the variable at a level may be used at runtime. A
    /// binding, and a level no binder holds, give `None`.
    pub fn mark(&self, level: Lvl) -> Option<Mark> {
        self.slots.get(level.0 as usize)?.mark
    }

    /// True when the binder at a level is held `tracked`: a mention of it
    /// where a token goes is nothing (`lang.md` 5).
    pub fn tracked(&self, level: Lvl) -> bool {
        self.slots
            .get(level.0 as usize)
            .is_some_and(|slot| slot.tracked)
    }

    /// Says that the binding at a level is held `tracked`. A variable says
    /// it by its mark.
    pub fn track(&mut self, level: Lvl) {
        if let Some(slot) = self.slots.get_mut(level.0 as usize) {
            slot.tracked = true;
        }
    }

    /// Where the binder at a level holds its value, or `None` when no binder
    /// is there.
    pub fn held(&self, level: Lvl) -> Option<Held> {
        let slot = self.slots.get(level.0 as usize)?;
        Some(match slot.presence {
            _ if slot.tracked => Held::Tracked,
            Presence::Erased => Held::Erased,
            Presence::Empty | Presence::Leaves => Held::Program,
        })
    }

    /// Brings a variable into scope and gives its level: a parameter, a
    /// state of a loop, the self name of a local function.
    pub fn bind(&mut self, ty: Value<'r>, mark: Mark, presence: Presence) -> Lvl {
        self.slots.push(Slot {
            presence,
            mark: Some(mark),
            tracked: mark == Mark::Tracked,
        });
        self.locals.push_bound(ty)
    }

    /// Brings a transparent binding into scope and gives its level: a `Let`,
    /// or a `Type` binder of an instance defined as its closed type.
    pub fn define(&mut self, ty: Value<'r>, value: Value<'r>, presence: Presence) -> Lvl {
        self.slots.push(Slot {
            presence,
            mark: None,
            tracked: false,
        });
        self.locals.push_defined(ty, value)
    }

    /// Leaves a scope: every binder past `len` goes away.
    pub fn truncate(&mut self, len: usize) {
        self.locals.truncate(len);
        self.slots.truncate(len);
    }

    /// Goes into one branch of a `match`: its fields come into scope, each
    /// with what it is at runtime, then its hypotheses, which are erased,
    /// and what the branch teaches about the indices is in force until
    /// [`Scope::leave_branch`] (`lang.md` 2.6). A field is held as the table
    /// of `lang.md` 2.4 says: at its own class when the scrutinee is in the
    /// program, and out of the program when the scrutinee is.
    ///
    /// `None` for a branch no value reaches here: the value of a key rules
    /// its constructor out, where the checker, which saw the key as a
    /// variable, could not (`lang.md` 2.15).
    pub fn enter_branch(
        &mut self,
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        data: &MatchData,
        branch: &BranchData,
    ) -> Result<Option<Entered>, LowerError> {
        let origin = origin_of(cx, branch.body);
        // The fields of a `match` on an address are those of the value in
        // the cell, held at `ghost`: each is reached by its path from the
        // address (`lang.md` 2.6).
        let holder = match data.place {
            Some(_) => Held::Erased,
            None => {
                held(cx, levels, self, data.scrutinee).map_err(|error| core_error(origin, error))?
            }
        };
        let entered = match enter_lowered_branch(cx, levels, &mut self.locals, *data, *branch, 0) {
            Ok(entered) => entered,
            Err(CoreError::Unreachable) => return Ok(None),
            Err(error) => return Err(core_error(origin, error)),
        };
        // Above every field of the branch, since a field's own level may be
        // defined by what the branch teaches (see the module's header).
        let above = self.locals.depth();
        for (&(level, class), &written) in entered.fields.iter().zip(entered.marks.iter()) {
            let ty = self.locals.ty(level).cloned();
            let found = match ty {
                Some(ty) => {
                    let class = match holder {
                        Held::Program => Ok(class),
                        _ => held_at(cx, &self.locals, holder.class(), written, &ty),
                    };
                    class.and_then(|class| {
                        let presence = presence_of_class(cx, levels, above, class, &ty)?;
                        Ok((class, presence))
                    })
                }
                None => Err(CoreError::BadId),
            };
            match found {
                Ok((class, presence)) => self.slots.push(Slot {
                    presence,
                    mark: Some(mark_of(class)),
                    tracked: class == Class::Tracked,
                }),
                Err(error) => {
                    self.leave_branch(cx, entered);
                    return Err(core_error(origin, error));
                }
            }
        }
        // The core brought the hypotheses into scope after the fields. Each
        // is an `Equal`, of class `ghost`: nothing at runtime, and no runtime
        // position names it (`lang.md` 2.6).
        for _ in &entered.hypotheses {
            self.slots.push(Slot {
                presence: Presence::Erased,
                mark: Some(Mark::Erased),
                tracked: false,
            });
        }
        Ok(Some(entered))
    }

    /// Leaves a branch: its fields and what it taught go away.
    pub fn leave_branch(&mut self, cx: &mut Cx<'r>, entered: Entered) {
        let len = entered.locals;
        leave_branch(cx, &mut self.locals, entered);
        self.slots.truncate(len);
    }

    /// The scope of the body of an instance: the placeholder at level
    /// [`PLACEHOLDER`], then each binder of the definition's signature in
    /// order, a `Type` or family binder defined as the argument the instance
    /// gives it, and the rest as variables, each present by the class of its
    /// type at the instance (`lang.md` 5). Gives the result type under those
    /// binders.
    ///
    /// The placeholder is an erased variable: it stands for every variable of
    /// a caller that a type argument named (`types.rs`). Nothing of the
    /// definition names it, since its body is closed.
    pub fn of_instance(
        cx: &mut Cx<'r>,
        levels: &mut LevelGraph,
        keys: &TypeKeys<'r>,
        instance: &Instance,
    ) -> Result<(Scope<'r>, Value<'r>), LowerError> {
        let decl = *cx.signature().global(instance.global).ok_or(internal(
            Origin::CHECKER,
            "a global the signature does not hold",
        ))?;
        let origin = origin_of(cx, decl.ty);
        let fail = |error| core_error(origin, error);
        let ty = force(cx, eval(cx, &Env::empty(), decl.ty).map_err(fail)?).map_err(fail)?;
        let mut scope = Scope::new(cx.region());
        // The placeholder stands for values of any type; `Type` is the one a
        // judgment reads as nothing at runtime.
        let placeholder = Value::Sort(levels.fresh(), SortClass::Any);
        let at = scope.bind(placeholder, Mark::Erased, Presence::Erased);
        if at != PLACEHOLDER {
            return Err(internal(origin, "the placeholder is not the first binder"));
        }
        let Value::Pi(closure, _) = ty else {
            if instance.args.is_empty() {
                return Ok((scope, ty));
            }
            return Err(internal(
                origin,
                "an instance with arguments of a global that takes none",
            ));
        };
        let binders = telescope(cx, closure.telescope, origin)?;
        if binders.len() != instance.args.len() {
            return Err(internal(
                origin,
                "an instance with the wrong number of arguments",
            ));
        }
        // The environment of the signature: its own, then one value for each
        // binder. The scope's holds the placeholder in front, which no term
        // of the signature names.
        let mut env = closure.env;
        let first = scope.len();
        for (binder, arg) in binders.iter().zip(instance.args.iter()) {
            let binder_ty = eval(cx, &env, binder.ty).map_err(fail)?;
            let value = match arg {
                InstanceArg::Type(key) | InstanceArg::Key(key) => {
                    // A type parameter stands for its type as it was
                    // written, so a type the body asks for at it is written
                    // with it too: `Pair(u8)`, not the integer type `u8`
                    // unfolds to (`lang.md` section 8, LUS6004).
                    let value = match arg {
                        InstanceArg::Type(_) => keys.written(*key),
                        _ => keys.value(*key),
                    };
                    let value = value
                        .cloned()
                        .ok_or(internal(origin, "a type key of another table"))?;
                    scope.define(binder_ty, value, Presence::Erased);
                    value
                }
                InstanceArg::Plain => {
                    Value::var(scope.bind(binder_ty, Mark::Erased, Presence::Erased))
                }
            };
            env = env.push(cx.region(), value);
        }
        // Each binder that is not defined is asked above every binder.
        let above = scope.depth();
        for (place, (binder, arg)) in binders.iter().zip(instance.args.iter()).enumerate() {
            if let InstanceArg::Type(_) | InstanceArg::Key(_) = arg {
                continue;
            }
            let at = first.saturating_add(place);
            let ty = scope
                .locals
                .ty(Lvl(count(at)))
                .cloned()
                .ok_or(internal(origin, "a binder past its scope"))?;
            let class = class_at(cx, &scope.locals, binder.written, &ty).map_err(fail)?;
            let presence = presence_of_class(cx, levels, above, class, &ty).map_err(fail)?;
            if let Some(slot) = scope.slots.get_mut(at) {
                slot.presence = presence;
                slot.mark = Some(mark_of(class));
                slot.tracked = class == Class::Tracked;
            }
        }
        let result = eval(cx, &env, closure.body).map_err(fail)?;
        Ok((scope, result))
    }

    /// What each binder of the definition's signature is at runtime, in
    /// order: the scope without its placeholder.
    pub fn binder_presences(&self) -> Vec<Presence> {
        self.slots
            .iter()
            .skip(1)
            .map(|slot| slot.presence)
            .collect()
    }
}

// ---- the judgments -----------------------------------------------------------

/// Whether a global exists at runtime: whether it produces code or data
/// (`lang.md` 2.2 and 5). A definition exists when the checker found that it
/// runs: one it found erased or tracked does not (`lang.md` 1.2). A
/// declaration exists when it is a symbol, a function type that is not of
/// class `ghost`, or a data symbol, a value of class `free` whose type has a size.
/// A `ghost function`, a `tracked function`, a family, a declared type and a
/// ghost constant do not, and neither does a global the signature does not
/// hold.
pub fn global_exists<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    info: &CheckInfo,
    id: GlobalId,
) -> Result<bool, LowerError> {
    let Some(decl) = cx.signature().global(id).copied() else {
        return Ok(false);
    };
    match decl.kind {
        GlobalKind::Def => definition_runs(info, id, origin_of(cx, decl.ty)),
        GlobalKind::Extern => {
            let origin = origin_of(cx, decl.ty);
            let fail = |error| core_error(origin, error);
            let ty = force(cx, eval(cx, &Env::empty(), decl.ty).map_err(fail)?).map_err(fail)?;
            let found = class_of(cx, class::Locals::closed(), &ty).map_err(fail)?;
            Ok(match (&ty, found) {
                (_, Class4::Zero) => false,
                (Value::Pi(..), _) => true,
                (_, Class4::Many) => !no_size(cx, levels, Lvl(0), &ty, &[], &[])
                    .map_err(fail)?
                    .is_yes(),
                _ => false,
            })
        }
    }
}

/// Whether a definition runs: the checker found it neither erased nor
/// tracked (`lang.md` 1.2). Only one that runs has a symbol and a body, and
/// a call of any other is nothing (`lang.md` 5). The checker gives the kind
/// of every definition it checked, so one it said nothing of was never
/// checked, and lowering it as code could run a ghost: that is a defect,
/// and `origin` is where it is told.
pub fn definition_runs(info: &CheckInfo, id: GlobalId, origin: Origin) -> Result<bool, LowerError> {
    match info.erased.get(id.index() as usize) {
        Some(Kind::Erased | Kind::Tracked) => Ok(false),
        Some(Kind::Runs) => Ok(true),
        None => Err(internal(origin, "a definition the checker gave no kind")),
    }
}

/// The class and the presence of a binder written `written` whose type `ty`
/// stands under the binders of `locals` and then under variables whose types
/// are `above`: the rule every other judgment of this file is read from. A
/// binder is erased when it is written `ghost` or `tracked`, or its type is of
/// class `ghost` or `tracked` at the instance; a type and a family of types are
/// of class `ghost`. Otherwise it is empty when its type has no size and has
/// leaves when it has one. The size
/// is asked of `lang.md` 3.3 with no hypothesis, since at an instance the
/// rules decide it.
pub fn presence<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &Locals<'r>,
    above: &[Value<'r>],
    written: Written,
    ty: &Value<'r>,
) -> Result<(Class, Presence), LowerError> {
    let fail = |error| core_error(Origin::CHECKER, error);
    let class = class_above(cx, locals, above, written, ty).map_err(fail)?;
    let depth = Lvl(locals.depth().0.saturating_add(count(above.len())));
    let presence = presence_of_class(cx, levels, depth, class, ty).map_err(fail)?;
    Ok((class, presence))
}

/// The mark a binder of this class counts at, which is how the scope keeps
/// how many times a variable may be used.
pub fn mark_of(class: Class) -> Mark {
    match class {
        Class::Tracked => Mark::Tracked,
        Class::Zero => Mark::Erased,
        Class::One => Mark::One,
        Class::Many => Mark::Many,
    }
}

/// What a binder of a telescope is at runtime, its type read in the scope.
pub fn binder_presence<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    scope: &Scope<'r>,
    binder: &Binder,
) -> Result<Presence, LowerError> {
    let origin = origin_of(cx, binder.ty);
    let fail = |error| core_error(origin, error);
    let ty = eval(cx, scope.env(), binder.ty).map_err(fail)?;
    let class = class_at(cx, scope.locals(), binder.written, &ty).map_err(fail)?;
    presence_of_class(cx, levels, scope.depth(), class, &ty).map_err(fail)
}

/// One field of a constructor or of a tuple type, opened over fresh
/// variables: what [`open_fields`] gives.
#[derive(Clone, Debug)]
pub struct Field<'r> {
    /// Its type, forced, with the parameters and the fields before it in
    /// force, the fields as variables.
    pub ty: Value<'r>,
    /// The mark its class at these parameters stands for.
    pub mark: Mark,
    /// The level of its variable: its type stands under this many.
    pub level: Lvl,
    /// What it is at runtime, asked above every field.
    pub presence: Presence,
    /// True when its type is `Type` or a family of types: a binder that the
    /// type of another field may mention (`lang.md` 5).
    pub binds_type: bool,
}

/// Every field of a telescope, its type evaluated in `env` extended by a
/// fresh variable for each field before it, with what it is at runtime.
///
/// The variables start at `depth` or at the length of `env`, whichever is
/// larger, so they are above every variable the caller's scope and the
/// environment may mention. Each field's presence is asked above every field
/// (see the module's header), from the class of its type there: a variable
/// below the fields, whose type is not known here, is of unknown class, which
/// counts as `linear`. [`open_fields_in`] knows the caller's variables. This is
/// the one rule both erasure and layout read a field by.
pub fn open_fields<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    telescope_id: TelescopeId,
    env: Env<'r>,
    depth: Lvl,
) -> Result<Vec<Field<'r>>, CoreError> {
    open_with(cx, levels, telescope_id, env, depth, &|_| None, None)
}

/// The fields of a constructor of a `type` whose parameters are `params`,
/// as [`open_fields`] opens them. A field whose class is not known at the
/// arguments in `env` takes the class it has under the parameters as the
/// type declares them, where that class is `tracked` or `ghost`: a type that
/// belongs to `tracked Type` or `ghost Type` does so by its class, at every
/// argument (`lang.md` 1.3, rule 2), and has no byte. So `alloc:
/// A.Owned(buf, 1)` has none where `A` is a variable no scope types, as an
/// erased parameter folded into a key is.
pub fn open_ctor_fields<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    params: TelescopeId,
    telescope_id: TelescopeId,
    env: Env<'r>,
    depth: Lvl,
) -> Result<Vec<Field<'r>>, CoreError> {
    open_with(
        cx,
        levels,
        telescope_id,
        env,
        depth,
        &|_| None,
        Some(params),
    )
}

/// The same, over the caller's scope: a field whose type is a variable of
/// the scope, or mentions one, is read by the type that variable has there.
/// A field of type `P`, with `P: ghost Type` of the scope, is then erased, as
/// the same type is for a binder (`lang.md` 1.3 rule 3).
pub fn open_fields_in<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &Locals<'r>,
    telescope_id: TelescopeId,
    env: Env<'r>,
) -> Result<Vec<Field<'r>>, CoreError> {
    let outer = |level: Lvl| locals.ty(level).cloned();
    open_with(cx, levels, telescope_id, env, locals.depth(), &outer, None)
}

/// The fields of a telescope, with `outer` giving the type of a variable
/// below them, and `declared` the parameters of the `type` whose
/// constructor they are, when they are.
fn open_with<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    telescope_id: TelescopeId,
    env: Env<'r>,
    depth: Lvl,
    outer: &dyn Fn(Lvl) -> Option<Value<'r>>,
    declared: Option<TelescopeId>,
) -> Result<Vec<Field<'r>>, CoreError> {
    let binders = cx
        .store()
        .telescope(telescope_id)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let declared = match declared {
        Some(params) => Some(declared_classes(cx, params, &binders)?),
        None => None,
    };
    let base = depth.0.max(env.len());
    let mut env = env;
    let mut opened = Vec::with_capacity(binders.len());
    // Each type is kept as it evaluates too: a call of a definition that does
    // not reduce has the class of the sort it declares, which forcing would
    // lose to the `match` it unfolds to (rule 2 of `lang.md` 1.3).
    let mut evaluated = Vec::with_capacity(binders.len());
    for (place, binder) in binders.iter().enumerate() {
        let level = Lvl(base.saturating_add(count(place)));
        let value = eval(cx, &env, binder.ty)?;
        let ty = force(cx, value)?;
        evaluated.push(value);
        opened.push((ty, binder.written, level));
        env = env.push(cx.region(), Value::var(level));
    }
    let above = Lvl(base.saturating_add(count(binders.len())));
    let types: Vec<Value> = opened.iter().map(|(ty, _, _)| *ty).collect();
    let lookup = |level: Lvl| match level.0.checked_sub(base) {
        Some(at) => types.get(at as usize).cloned(),
        None => outer(level),
    };
    let mut fields = Vec::with_capacity(opened.len());
    for (place, ((ty, written, level), value)) in opened.into_iter().zip(evaluated).enumerate() {
        let binds_type = is_type_or_family(cx, above, &ty)?;
        let class = match written {
            // `tracked T` owns the value out of the program, whatever the
            // class of `T` (`lang.md` 1.2).
            Written::Tracked => Class::Tracked,
            Written::Ghost => Class::Zero,
            Written::Once => Class::One,
            Written::None => {
                let here = class_of(cx, class::Locals::Lookup(above, &lookup), &value)?;
                let as_declared = declared.as_ref().and_then(|classes| classes.get(place));
                match (here, as_declared) {
                    (Class4::Unknown | Class4::One, Some(Class4::Tracked)) => Class::Tracked,
                    (Class4::Unknown | Class4::One, Some(Class4::Zero)) => Class::Zero,
                    _ => here.counts_as(),
                }
            }
        };
        let presence = presence_of_class(cx, levels, above, class, &ty)?;
        fields.push(Field {
            ty,
            mark: mark_of(class),
            level,
            presence,
            binds_type,
        });
    }
    Ok(fields)
}

/// The class of each field of a constructor under the parameters of its
/// `type` as it declares them: each parameter and each field a variable,
/// typed by its declaration.
///
/// # Cost
///
/// One `eval` and one `force` of each parameter's type and each field's
/// type, and one [`class_of`] of each field's type. A layout asks it once
/// per type key, and a constructor's fields once per instance.
///
/// # Invariants
///
/// The telescope of the parameters is closed, so its variables name nothing
/// of the scope. They are opened past every local a branch defined
/// ([`Cx::past_defs`]): a lowering inside a branch has those definitions in
/// force, and a variable opened at the level of one would be read as that
/// local (`lang.md` 2.6), as [`class::Locals::closed_in`] says of a closed
/// type.
///
/// # Called by
///
/// `open_with`, for [`open_ctor_fields`] and [`ctor_fields`].
fn declared_classes<'r>(
    cx: &mut Cx<'r>,
    params: TelescopeId,
    fields: &[Binder],
) -> Result<Vec<Class4>, CoreError> {
    let declared = cx
        .store()
        .telescope(params)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let base = cx.past_defs().0;
    let at = |place: usize| Lvl(base.saturating_add(count(place)));
    let mut env = Env::empty();
    let mut types = Vec::with_capacity(declared.len().saturating_add(fields.len()));
    for binder in &declared {
        let ty = eval(cx, &env, binder.ty)?;
        types.push(force(cx, ty)?);
        env = env.push(cx.region(), Value::var(at(types.len().saturating_sub(1))));
    }
    let mut classes = Vec::with_capacity(fields.len());
    for binder in fields {
        let ty = eval(cx, &env, binder.ty)?;
        let lookup = |level: Lvl| {
            level
                .0
                .checked_sub(base)
                .and_then(|place| types.get(place as usize).cloned())
        };
        let above = at(types.len());
        classes.push(class_of(cx, class::Locals::Lookup(above, &lookup), &ty)?);
        types.push(force(cx, ty)?);
        env = env.push(cx.region(), Value::var(at(types.len().saturating_sub(1))));
    }
    Ok(classes)
}

/// What each field of a constructor is at runtime when its type's parameters
/// are `params`, standing in the scope of `locals`. The fields are fresh
/// variables above the scope, so each one's type sees the fields before it,
/// and a field's class not known there is read as the type declares it, as
/// [`open_ctor_fields`] reads it.
pub fn ctor_fields<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &Locals<'r>,
    ctor: CtorId,
    params: &[Value<'r>],
) -> Result<Vec<Presence>, LowerError> {
    let decl = *cx.signature().ctor(ctor).ok_or(internal(
        Origin::CHECKER,
        "a constructor the signature does not hold",
    ))?;
    let declared = cx
        .signature()
        .type_con(decl.type_con)
        .ok_or(internal(
            Origin::CHECKER,
            "a type the signature does not hold",
        ))?
        .own_params;
    let env = Env::empty().extend(cx.region(), params.iter().cloned());
    let outer = |level: Lvl| locals.ty(level).cloned();
    let opened = open_with(
        cx,
        levels,
        decl.own_fields,
        env,
        locals.depth(),
        &outer,
        Some(declared),
    )
    .map_err(|error| core_error(Origin::CHECKER, error))?;
    Ok(opened.iter().map(|field| field.presence).collect())
}

/// What each field of a tuple type is at runtime, the type standing in the
/// scope of `locals`. The fields are fresh variables above both the scope
/// and the environment of the type.
pub fn tuple_fields<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    locals: &Locals<'r>,
    closure: &Closure<'r>,
) -> Result<Vec<Presence>, LowerError> {
    let opened = open_fields_in(cx, levels, locals, closure.telescope, closure.env)
        .map_err(|error| core_error(Origin::CHECKER, error))?;
    Ok(opened.iter().map(|field| field.presence).collect())
}

/// What is called at a call: an instance of a global, or a function value
/// of this function type, standing in the caller's scope.
pub enum Callee<'a, 'r> {
    /// An instance of a global, its keys read in `keys`.
    Instance {
        /// The table the instance's keys come from.
        keys: &'a TypeKeys<'r>,
        /// The instance.
        instance: &'a Instance,
    },
    /// A function value, by its type.
    Function {
        /// The function type, a `Pi`.
        pi: &'a Closure<'r>,
        /// The caller's scope, which the type's variables name.
        locals: &'a Locals<'r>,
    },
}

/// What each binder of a callee is at a call, in order: an `Erased`
/// argument is not lowered, an `Empty` one is lowered for its effects and
/// gives no leaf, and a `Leaves` one gives its leaves.
pub fn call_presences<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    callee: &Callee<'_, 'r>,
) -> Result<Vec<Presence>, LowerError> {
    match callee {
        Callee::Instance { keys, instance } => {
            let (scope, _) = Scope::of_instance(cx, levels, keys, instance)?;
            Ok(scope.binder_presences())
        }
        Callee::Function { pi, locals } => {
            let opened = open_fields_in(cx, levels, locals, pi.telescope, pi.env)
                .map_err(|error| core_error(Origin::CHECKER, error))?;
            Ok(opened.iter().map(|field| field.presence).collect())
        }
    }
}

/// The class of a `Let` and what it is at runtime, from the class of its
/// type in the scope and the mark written on it. A binding of class `ghost`
/// whose value may not end runs where it is written all the same (`lang.md`
/// 2.8): it counts as `linear`, and it is empty or has leaves by its size.
///
/// A binding out of the program whose value is a call that is no term is
/// empty: the call stands in code whatever the class of what it gives (rule
/// 6 of `lang.md` 1.3), so it is lowered once, where it stands, and nothing
/// of its result is kept. A call of a tracked function is nothing, and what
/// it binds is held as the fields of a value held `tracked` are, whatever
/// its type (`lang.md` 2.5): the binding is erased.
pub fn let_presence<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    info: &CheckInfo,
    scope: &Scope<'r>,
    id: LetId,
    ty: &Value<'r>,
) -> Result<(Class, Presence), LowerError> {
    let data = cx.store().let_data(id).ok_or(internal(
        Origin::CHECKER,
        "a binding the store does not hold",
    ))?;
    let origin = origin_of(cx, data.value);
    let fail = |error| core_error(origin, error);
    let class = class_at(cx, scope.locals(), data.written, ty).map_err(fail)?;
    if calls_tracked(cx, levels, scope, data.value).map_err(fail)? {
        let class = match class.used_once() {
            true => Class::Tracked,
            false => Class::Zero,
        };
        return Ok((class, Presence::Erased));
    }
    if !class.in_program() && stands_in_code(cx, scope, data.value).map_err(fail)? {
        return match class {
            Class::Tracked => Ok((class, Presence::Empty)),
            _ => {
                let presence =
                    presence_of_class(cx, levels, scope.depth(), Class::One, ty).map_err(fail)?;
                Ok((Class::One, presence))
            }
        };
    }
    let runs = class == Class::Zero
        && runtime_may_not_end_at(cx.store(), cx.signature(), info, data.value, 0)
            .map_err(fail)?
            .is_some();
    let class = if runs { Class::One } else { class };
    let presence = presence_of_class(cx, levels, scope.depth(), class, ty).map_err(fail)?;
    Ok((class, presence))
}

/// Whether a term is a call of a tracked function: of a global or of a
/// function value whose type is written `tracked function` (`lang.md` 2.5).
/// Such a call takes tokens and gives tokens, and is nothing at runtime.
fn calls_tracked<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    scope: &Scope<'r>,
    term: TermId,
) -> Result<bool, CoreError> {
    let Some(Term::App(fun, _)) = cx.store().term(term) else {
        return Ok(false);
    };
    let ty = match cx.store().term(fun) {
        Some(Term::Global(id, ..)) => {
            let decl = cx.signature().global(id).ok_or(CoreError::BadId)?;
            eval(cx, &Env::empty(), decl.ty)?
        }
        // A constructor builds a value, and a `loop` and a local function
        // run.
        Some(Term::Ctor(_, ..) | Term::Fix(_)) => return Ok(false),
        _ => {
            let mut locals = scope.locals().clone();
            type_of_at(cx, levels, &mut locals, fun, 0)?
        }
    };
    Ok(matches!(force(cx, ty)?, Value::Pi(_, PiClass::Tracked)))
}

/// Whether the value of a binding stands in code: it is a call that is no
/// term, by the core's own test, or a call through a function value that a
/// variable of the program holds, which is no term either (rule 6 of
/// `lang.md` 1.3). The scope knows which variables the program holds.
fn stands_in_code<'r>(cx: &Cx<'r>, scope: &Scope<'r>, value: TermId) -> Result<bool, CoreError> {
    if binds_a_new_value(cx, scope.locals(), value, 0)? {
        return Ok(true);
    }
    let Some(Term::App(fun, _)) = cx.store().term(value) else {
        return Ok(false);
    };
    if !matches!(cx.store().term(fun), Some(Term::Var(_) | Term::Proj(..))) {
        return Ok(false);
    }
    let callee = force(cx, eval(cx, scope.env(), fun)?)?;
    Ok(match callee {
        Value::Rigid(Head::Var(level), spine) => {
            scope.held(level) == Some(Held::Program)
                && spine.iter().all(|elim| matches!(elim, Elim::Proj(..)))
        }
        _ => false,
    })
}

/// Where the value of a path is held (`lang.md` 2.4): a variable where its
/// binder holds it, a field where the table says a value held as its record
/// is holds a field of that class, and anything else where the class of its
/// type says. A field through an address is an address, read by its type.
pub fn held<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    scope: &mut Scope<'r>,
    term: TermId,
) -> Result<Held, CoreError> {
    held_at_depth(cx, levels, scope, term, 0)
}

fn held_at_depth<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    scope: &mut Scope<'r>,
    term: TermId,
    rec: u32,
) -> Result<Held, CoreError> {
    if rec >= MAX_DEPTH {
        return Err(CoreError::TooDeep);
    }
    let next = rec.saturating_add(1);
    match cx.store().term(term).ok_or(CoreError::BadId)? {
        Term::Var(ix) => Lvl::of_index(scope.depth(), ix)
            .and_then(|level| scope.held(level))
            .ok_or(CoreError::BadId),
        Term::Proj(base, field, _) => {
            let holder = held_at_depth(cx, levels, scope, base, next)?;
            if holder == Held::Erased {
                return Ok(Held::Erased);
            }
            let base_ty = type_of_at(cx, levels, &mut scope.locals, base, next)?;
            let base_ty = force(cx, base_ty)?;
            if !matches!(base_ty, Value::TupleTy(..) | Value::TypeCon(..)) {
                return held_by_type(cx, levels, scope, term, next);
            }
            let value = eval(cx, scope.env(), base)?;
            let (written, ty) = field_type_at(cx, &value, &base_ty, field, next)?;
            let class = held_at(cx, &scope.locals, holder.class(), written, &ty)?;
            Ok(Held::of(class))
        }
        _ => held_by_type(cx, levels, scope, term, next),
    }
}

/// Where a value that is no path is held: where the class of its type says.
fn held_by_type<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    scope: &mut Scope<'r>,
    term: TermId,
    rec: u32,
) -> Result<Held, CoreError> {
    let ty = type_of_at(cx, levels, &mut scope.locals, term, rec)?;
    let class = class_at(cx, &scope.locals, Written::None, &ty)?;
    Ok(Held::of(class))
}

/// How a `match` in a runtime position is lowered, its scrutinee's type read
/// in the scope (`lang.md` 1.3 rule 5 and section 5).
///
/// A match with no branch is `Refuted`. A tuple, or a type of one
/// constructor, is `OneBranch`. A type of several constructors with a size
/// that needs a tag is `Switch`, when the scrutinee is in the program: a
/// value held `tracked` has no tag, whatever its type (`lang.md` 2.4). With
/// no size, or no tag, index unification says which constructor fits the
/// scrutinee's type: exactly one must, and that is `OneOf`. Any other answer
/// is an error of the compiler, since the checker let the match stand only on
/// that condition, except for a match of one arm on a value with nothing to
/// read, which is lowered as `OneBranch` whatever the answer. A `match` on an
/// address is judged as one on a value in the program: its cell holds the
/// tag (`lang.md` 2.6).
pub fn match_kind<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    scope: &mut Scope<'r>,
    data: &MatchData,
) -> Result<MatchKind, LowerError> {
    let origin = origin_of(cx, data.scrutinee);
    let fail = |error| core_error(origin, error);
    if data.branches.is_empty() && data.default.is_none() {
        return Ok(MatchKind::Refuted);
    }
    let ty = type_of_at(cx, levels, &mut scope.locals, data.scrutinee, 0).map_err(fail)?;
    let forced = force(cx, ty).map_err(fail)?;
    // A `match` on an address reads the tag in the cell, which holds the
    // value whatever class its scrutinee is held at: that value is erased,
    // and taken apart whatever its constructors (`lang.md` 1.3 rule 5 and
    // 2.6).
    let in_cell = data.place.is_some();
    // A value held `tracked` is taken apart with no tag to read: the checker
    // let the match stand only where at most one constructor fits (`lang.md`
    // 1.3 rule 5).
    let tracked =
        !in_cell && held(cx, levels, scope, data.scrutinee).map_err(fail)? == Held::Tracked;
    // A scrutinee in an erased binding holds nothing to read. The checker
    // let the match stand only where at most one constructor fits its type
    // (`lang.md` 1.3 rule 5), whether or not the type has a size: a tuple
    // and a type of one constructor are taken apart with no instruction. A
    // generic body is checked once for every instance, and a binder it
    // reads may be erased at one whose type argument is of class `ghost`: there
    // a type with a tag to read has several constructors that fit, and that
    // instance is refused (`lang.md` 5).
    let erased = !in_cell && !tracked && erased_scrutinee(cx, scope, data.scrutinee);
    let (id, args) = match &forced {
        Value::TupleTy(..) => return Ok(MatchKind::OneBranch),
        Value::TypeCon(id, args, ..) => (*id, *args),
        _ => return Err(internal(origin, "a match on a value that is not a type")),
    };
    let decl = cx
        .signature()
        .type_con(id)
        .ok_or(internal(origin, "a type the signature does not hold"))?;
    let (params_id, ctors) = (decl.own_params, decl.ctors.clone());
    match ctors.len() {
        0 => return Ok(MatchKind::Refuted),
        1 => return Ok(MatchKind::OneBranch),
        _ => {}
    }
    let depth = scope.depth();
    if let Some(alone) = lus_core::layout::built_alone(cx, id, &args, depth.0).map_err(fail)? {
        return Ok(MatchKind::Alone(alone));
    }
    let sized = !no_size(cx, levels, depth, &forced, &[], &[])
        .map_err(fail)?
        .is_yes();
    // A value in the program of a type that needs no tag has bytes that
    // tell no constructor, so it is taken apart where its indices leave one
    // (`lang.md` 1.3 rule 5): its fields are read from its block. The tag is
    // judged as the layout judges it (`leaves.rs`).
    let in_program = !tracked && !erased && sized;
    if in_program {
        let lookup = |_: Lvl| None;
        let seen = class::Locals::Lookup(depth, &lookup);
        if class::needs_tag(cx, seen, id, &args).map_err(fail)? {
            return Ok(MatchKind::Switch);
        }
    }
    let arity = cx.store().telescope_len(params_id) as usize;
    let params = args
        .get(..arity)
        .ok_or(internal(origin, "a type short of its parameters"))?;
    let indices = args.get(arity..).unwrap_or(&[]);
    let mut fitting = Vec::new();
    for ctor in ctors {
        if fits(cx, levels, depth, ctor, params, indices).map_err(fail)? {
            fitting.push(ctor);
        }
    }
    let arms = u32::from(data.default.is_some()).saturating_add(data.branches.len());
    let ctor = match fitting.as_slice() {
        [ctor] => *ctor,
        // One arm is lowered as it stands whatever unification says: it is
        // the branch of rule 5 and binds nothing that exists. A value in the
        // program binds fields read from its block, which only the one
        // constructor that fits says where they lie.
        _ if arms == 1 && !in_program => return Ok(MatchKind::OneBranch),
        [] => {
            return Err(internal(
                origin,
                "no constructor fits a match that has branches",
            ));
        }
        _ if erased && sized => {
            return Err(LowerError::ErasedBinder {
                origin,
                used: ErasedUse::Match,
            });
        }
        _ => {
            return Err(internal(
                origin,
                "two constructors fit a match on a value with no tag",
            ));
        }
    };
    let branches = cx.store().branches(data.branches);
    let has_arm = branches.iter().any(|branch| branch.ctor == Some(ctor)) || data.default.is_some();
    if !has_arm {
        return Err(internal(origin, "the constructor that fits has no branch"));
    }
    Ok(MatchKind::OneOf(ctor))
}

/// Checks the two promises the elaborator makes about a term the lowering
/// lowers (`lang.md` 5): it is no unknown, and a variable names a binder that
/// runtime code may name. A binder held `tracked` is one: the body names it
/// where a token goes, and the mention is nothing. It looks at the one node;
/// the lowering calls it on each node it lowers.
pub fn runtime_position_check<'r>(
    cx: &Cx<'r>,
    scope: &Scope<'r>,
    term: TermId,
) -> Result<(), LowerError> {
    let origin = origin_of(cx, term);
    let node = cx
        .store()
        .term(term)
        .ok_or(internal(origin, "a term the store does not hold"))?;
    match node {
        Term::Meta(_) => Err(internal(origin, "an unknown in a runtime position")),
        Term::Var(ix) => {
            let level = Lvl::of_index(scope.depth(), ix)
                .ok_or(internal(origin, "a variable past its scope"))?;
            match scope.presence(level) {
                Some(Presence::Leaves | Presence::Empty) => Ok(()),
                Some(Presence::Erased) if scope.tracked(level) => Ok(()),
                // The checker refuses an erased variable in a runtime
                // position, so this is a binder a generic body reads that its
                // instance erases (`lang.md` 5).
                Some(Presence::Erased) => Err(LowerError::ErasedBinder {
                    origin,
                    used: ErasedUse::Read,
                }),
                None => Err(internal(origin, "a variable past its scope")),
            }
        }
        Term::Nat(_)
        | Term::Sort(..)
        | Term::Pi(..)
        | Term::TypeCon(_, ..)
        | Term::TupleTy(..)
        | Term::Decided(_) => Err(internal(
            origin,
            "a term with no runtime form in a runtime position",
        )),
        _ => Ok(()),
    }
}

// ---- helpers -----------------------------------------------------------------

/// The rule itself, from the class the binder counts at, with the core's
/// own error: what is held at `ghost` or `tracked` is not in the program
/// (`lang.md` 1.1 and 5). A type or a family is of class `ghost` already; it is
/// asked again so that no type ever reaches the table of leaves.
fn presence_of_class<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    depth: Lvl,
    class: Class,
    ty: &Value<'r>,
) -> Result<Presence, CoreError> {
    if !class.in_program() {
        return Ok(Presence::Erased);
    }
    let forced = force(cx, *ty)?;
    if is_type_or_family(cx, depth, &forced)? {
        return Ok(Presence::Erased);
    }
    if no_size(cx, levels, depth, &forced, &[], &[])?.is_yes() {
        return Ok(Presence::Empty);
    }
    Ok(Presence::Leaves)
}

/// Whether a constructor fits a type of these parameters and indices, asked
/// as a branch asks it (`lang.md` 2.6): its result indices against the
/// type's, with its fields as fresh variables. An equation left open is an
/// error of the compiler, since the checker settled every such question.
fn fits<'r>(
    cx: &mut Cx<'r>,
    levels: &mut LevelGraph,
    depth: Lvl,
    ctor: CtorId,
    params: &[Value<'r>],
    indices: &[Value<'r>],
) -> Result<bool, CoreError> {
    let decl = *cx.signature().ctor(ctor).ok_or(CoreError::BadId)?;
    let binders = cx
        .store()
        .telescope(decl.own_fields)
        .ok_or(CoreError::BadId)?
        .to_vec();
    let mut env = Env::empty().extend(cx.region(), params.iter().cloned());
    for place in 0..binders.len() {
        env = env.push(
            cx.region(),
            Value::var(Lvl(depth.0.saturating_add(count(place)))),
        );
    }
    let written = cx.store().terms(decl.own_result_indices).to_vec();
    if written.len() != indices.len() {
        return Err(CoreError::Malformed);
    }
    // Each equation carries the type of the scrutinee's side, so that two
    // values of a type that has one value are not read as a clash (`lang.md`
    // 2.6).
    let types = index_types(
        cx,
        (decl.type_con, lus_core::value::Levels::empty()),
        params,
        indices,
        0,
    )?;
    let mut types = types.into_iter();
    let mut equations = Vec::with_capacity(written.len());
    for (term, index) in written.iter().zip(indices.iter()) {
        equations.push(Equation {
            left: eval(cx, &env, *term)?,
            right: *index,
            ty: types.next(),
        });
    }
    let above = Lvl(depth.0.saturating_add(count(binders.len())));
    let before = cx.def_count();
    let answer = unify_indices_at(cx, levels, above, Origin::CHECKER, &equations, 0);
    // A fit leaves its definitions in force, and nothing is read under them.
    cx.truncate_defs(before);
    match answer? {
        Indices::Yes(_) => Ok(true),
        Indices::No { .. } => Ok(false),
        Indices::Open { .. } => Err(CoreError::Malformed),
    }
}

/// The binders of a telescope, or an error of the compiler.
fn telescope<'r>(cx: &Cx<'r>, id: TelescopeId, origin: Origin) -> Result<Vec<Binder>, LowerError> {
    cx.store()
        .telescope(id)
        .map(<[Binder]>::to_vec)
        .ok_or(internal(origin, "a telescope the store does not hold"))
}

/// Whether a type is `Type`, or a family of types: a function type whose
/// result, under fresh variables from `depth`, is again one of the two.
pub fn is_type_or_family<'r>(cx: &Cx<'r>, depth: Lvl, ty: &Value<'r>) -> Result<bool, CoreError> {
    let mut current = force(cx, *ty)?;
    let mut depth = depth;
    loop {
        match current {
            Value::Sort(..) => return Ok(true),
            Value::Pi(closure, _) => {
                let arity = cx.store().telescope_len(closure.telescope);
                let fresh: Vec<Value> = (0..arity)
                    .map(|place| Value::var(Lvl(depth.0.saturating_add(place))))
                    .collect();
                depth = Lvl(depth.0.saturating_add(arity));
                current = force(cx, close_body(cx, &closure, &fresh, 0)?)?;
            }
            _ => return Ok(false),
        }
    }
}

/// True when a scrutinee holds nothing to read: a variable whose binder is
/// erased, a field of one at any depth (`pr.same`), or a call of one
/// (`below(less)`). Such a value is erased, and a runtime `match` takes it
/// apart without reading it (`lang.md` 1.3 rule 5). Only the head of the
/// path is followed: an erased variable among the arguments of a call says
/// nothing, since an argument at an erased binder is never lowered.
pub fn erased_scrutinee<'r>(cx: &Cx<'r>, scope: &Scope<'r>, term: TermId) -> bool {
    let mut at = term;
    // A path is no deeper than the term that holds it, and the store refuses
    // a term deeper than the checker walks, so the bound is never reached.
    for _ in 0..MAX_DEPTH {
        match cx.store().term(at) {
            Some(Term::Var(ix)) => {
                return Lvl::of_index(scope.depth(), ix)
                    .and_then(|level| scope.presence(level))
                    .is_some_and(|presence| presence == Presence::Erased);
            }
            Some(Term::Proj(base, _, _) | Term::App(base, _)) => at = base,
            _ => return false,
        }
    }
    false
}

/// Where a term stands, or the checker's place when the store has no record.
pub(crate) fn origin_of<'r>(cx: &Cx<'r>, term: TermId) -> Origin {
    cx.store().origin(term).unwrap_or(Origin::CHECKER)
}

/// An error of the compiler at `origin`.
pub(crate) fn internal(origin: Origin, what: &'static str) -> LowerError {
    LowerError::Internal { origin, what }
}

/// An error the core gave, as an error of the compiler at `origin`: a checked
/// program never makes the core fail.
pub fn core_error(origin: Origin, error: CoreError) -> LowerError {
    let what = match error {
        // A limit of the compiler, not a defect (LUS9002).
        CoreError::TooDeep => return LowerError::TooDeep { origin },
        CoreError::Arity => "a function got the wrong number of arguments",
        CoreError::BadId => "an id that this store does not hold",
        CoreError::BodyAlreadySet => "the body of this global was already set",
        CoreError::AlreadySolved => "this metavariable was solved already",
        CoreError::Malformed => "a core term that cannot be",
        CoreError::Unreachable => "a branch that the indices rule out",
        CoreError::NoInstance => "a mention of another statement that writes no instance",
    };
    internal(origin, what)
}

/// A length as a `u32`. A run never makes more of anything than that.
fn count(length: usize) -> u32 {
    u32::try_from(length).unwrap_or(u32::MAX)
}
