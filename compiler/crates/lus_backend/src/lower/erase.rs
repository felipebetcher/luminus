//! Erasure, asked as a judgment and never run as a pass: whether a binder, a
//! binding, a field, a loop state or a definition exists at runtime, and what
//! kind of `match` a `match` is. The answer rests on the class of the type at
//! the instance and the mark written on the binder (`lang.md` 1.1 and 1.2),
//! and on the size of the type (`lang.md` 3.3), and on nothing else
//! (`lang.md` 5).
//!
//! **The scope.** Every judgment reads a type under the binders it stands
//! in, so it takes a [`Scope`]: the kernel's typing context with, for each
//! binder, what it is at runtime. Every judgment is the kernel's own
//! (`judge.rs`). The scope of an instance starts with the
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
//! opens fresh variables from the depth of the context it is given. The
//! fields of a branch may be defined by what the branch teaches, so a fresh
//! variable at the level of a later field would read that field's value.
//! Every field of a branch, of a constructor and of a tuple type is
//! therefore asked in a context that holds all of them, and so is every
//! binder of a signature.

use lus_kernel::class::{self, Class4};
use lus_kernel::eval::{self, eval, whnf};
use lus_kernel::level::Level;
use lus_kernel::matching::{self, Fit};
use lus_kernel::{action, size, typing};
use lus_term::check::{CheckInfo, Kind};
use lus_term::error::{CoreError, MAX_DEPTH};
use lus_term::ids::{Class, CtorId, GlobalId, LetId, Lvl, Mark, Origin};
use lus_term::ids::{TelescopeId, TermId};
use lus_term::signature::GlobalKind;
use lus_term::term::{Binder, BranchData, MatchData, SortClass, Term, Written};

use super::judge::{Context, Elim, Env, Judge, Judged, Local, Telescope, Value, ValueKind};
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
/// the kernel's typing context holds them, and what each is at runtime.
///
/// A `Type` binder of the instance and every transparent binding are defined,
/// so evaluation sees through them; every other binder is a variable. The
/// placeholder comes first, at level 0, then the binders of the definition.
/// The context is read in an erased position: the lowering asks what a term
/// is, never whether it may stand where it does, which the kernel judged.
#[derive(Clone, Debug)]
pub struct Scope {
    cx: Context,
    slots: Vec<Slot>,
}

impl Default for Scope {
    fn default() -> Self {
        Scope::new()
    }
}

impl Scope {
    /// A scope with no binder, which is where a closed term stands.
    pub fn new() -> Scope {
        Scope {
            cx: Context::new().erased(),
            slots: Vec::new(),
        }
    }

    /// The kernel's typing context, for `checked_type` and its kin.
    pub fn cx(&self) -> &Context {
        &self.cx
    }

    /// What the binders stand for, which is what a term of this scope is
    /// evaluated in.
    pub fn env(&self) -> &Env {
        self.cx.env()
    }

    /// How many binders are in scope, as the level the next one takes.
    pub fn depth(&self) -> Lvl {
        self.cx.depth()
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

    /// The type of the binder at a level, as the context holds it.
    pub fn ty(&self, level: Lvl) -> Option<&Value> {
        self.cx.at_level(level).map(|local| &local.ty)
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
    pub fn bind(&mut self, ty: Value, mark: Mark, presence: Presence) -> Lvl {
        self.push(ty, None, presence, Some(mark))
    }

    /// Brings a transparent binding into scope and gives its level: a `Let`,
    /// or a `Type` binder of an instance defined as its closed type.
    pub fn define(&mut self, ty: Value, value: Value, presence: Presence) -> Lvl {
        self.push(ty, Some(value), presence, None)
    }

    /// One binder more, with what it is at runtime.
    fn push(
        &mut self,
        ty: Value,
        definition: Option<Value>,
        presence: Presence,
        mark: Option<Mark>,
    ) -> Lvl {
        let level = self.cx.depth();
        self.cx = self.cx.push(Local { ty, definition });
        self.slots.push(Slot {
            presence,
            mark,
            tracked: mark == Some(Mark::Tracked),
        });
        level
    }

    /// Leaves a scope: every binder past `len` goes away.
    pub fn truncate(&mut self, len: usize) {
        if len < self.slots.len() {
            self.cx = self.cx.first_locals(Lvl(count(len)));
            self.slots.truncate(len);
        }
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
        judge: &mut Judge<'_>,
        data: &MatchData,
        branch: &BranchData,
    ) -> Result<Option<Entered>, LowerError> {
        let origin = origin_of(judge, branch.body);
        // The fields of a `match` on an address are those of the value in
        // the cell, held at `ghost`: each is reached by its path from the
        // address (`lang.md` 2.6).
        let holder = match data.place {
            Some(_) => Held::Erased,
            None => held(judge, self, data.scrutinee)?,
        };
        let ty = typing::checked_type(judge, &self.cx, data.scrutinee).at(origin)?;
        let ty = whnf(judge, &ty).at(origin)?;
        let params: Vec<Value>;
        let taking = match (branch.ctor, ty.kind()) {
            (Some(ctor), ValueKind::TypeCon(id, args, ..)) => {
                let decl = judge
                    .signature
                    .type_con(*id)
                    .ok_or(internal(origin, "a type the signature does not hold"))?;
                let arity = judge.store.telescope_len(decl.own_params) as usize;
                params = args.iter().take(arity).cloned().collect();
                Some((ctor, params.as_slice()))
            }
            (None, ValueKind::TupleTy(..)) => None,
            _ => return Err(internal(origin, "a branch of no constructor of its type")),
        };
        // The trace is written at the instance, where the checker's may no
        // longer hold (`trace.rs`).
        let trace = match taking {
            Some((ctor, _)) => super::trace::written(judge, &self.cx, &ty, ctor).at(origin)?,
            None => Vec::new(),
        };
        let Some(entered) =
            matching::enter_branch(judge, &self.cx, data, &ty, (taking, &trace), origin)
                .at(origin)?
        else {
            return Ok(None);
        };
        let left = Entered {
            cx: self.cx.clone(),
            len: self.slots.len(),
            fields: entered.fields.len(),
        };
        // The context around the `match`, as the branch reads it, keeps the
        // binders it had: what the branch taught refines them in place.
        self.cx = entered.outer;
        // What each field is at runtime is asked above every field (see the
        // module's header): the fields are pushed first, then judged.
        let first = self.slots.len();
        let mut written = Vec::with_capacity(entered.fields.len());
        for field in entered.fields {
            written.push(field.written);
            self.cx = self.cx.push(Local {
                ty: field.ty,
                definition: field.definition,
            });
            self.slots.push(Slot {
                presence: Presence::Erased,
                mark: Some(Mark::Erased),
                tracked: false,
            });
        }
        for (place, written) in written.into_iter().enumerate() {
            let level = Lvl(count(first.saturating_add(place)));
            let ty = self
                .ty(level)
                .cloned()
                .ok_or(internal(origin, "a field past its scope"))?;
            let class =
                class::field_held(judge, &self.cx, holder.class(), written, &ty).at(origin)?;
            let presence = presence_of_class(judge, &self.cx, class, &ty)?;
            if let Some(slot) = self.slots.get_mut(first.saturating_add(place)) {
                *slot = Slot {
                    presence,
                    mark: Some(mark_of(class)),
                    tracked: class == Class::Tracked,
                };
            }
        }
        // The hypotheses come after the fields. Each is an `Equal`, of class
        // `ghost`: nothing at runtime, and no runtime position names it
        // (`lang.md` 2.6).
        let hypotheses = Telescope::of_term(self.cx.env().clone(), branch.hypotheses);
        let binders = eval::binders(judge, &hypotheses, origin).at(origin)?;
        let mut earlier = Vec::with_capacity(binders.len());
        for binder in &binders {
            let ty = eval::binder_type(judge, &hypotheses, binder, &earlier).at(origin)?;
            let level = self.bind(ty, Mark::Erased, Presence::Erased);
            earlier.push(Value::var(level));
        }
        Ok(Some(left))
    }

    /// Leaves a branch: its fields and what it taught go away.
    pub fn leave_branch(&mut self, entered: Entered) {
        self.cx = entered.cx;
        self.slots.truncate(entered.len);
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
        judge: &mut Judge<'_>,
        keys: &TypeKeys,
        instance: &Instance,
    ) -> Result<(Scope, Value), LowerError> {
        let decl = *judge.signature.global(instance.global).ok_or(internal(
            Origin::CHECKER,
            "a global the signature does not hold",
        ))?;
        let origin = origin_of(judge, decl.ty);
        let ty = eval(judge, &Env::new(), decl.ty).at(origin)?;
        let ty = whnf(judge, &ty).at(origin)?;
        let mut scope = Scope::new();
        // The placeholder stands for values of any type; `Type` is the one a
        // judgment reads as nothing at runtime.
        let placeholder = Value::new(ValueKind::Sort(Level(0), SortClass::Any));
        let at = scope.bind(placeholder, Mark::Erased, Presence::Erased);
        if at != PLACEHOLDER {
            return Err(internal(origin, "the placeholder is not the first binder"));
        }
        let ValueKind::Pi(telescope, closure, _) = ty.kind() else {
            if instance.args.is_empty() {
                return Ok((scope, ty));
            }
            return Err(internal(
                origin,
                "an instance with arguments of a global that takes none",
            ));
        };
        let binders = eval::binders(judge, telescope, origin).at(origin)?;
        if binders.len() != instance.args.len() {
            return Err(internal(
                origin,
                "an instance with the wrong number of arguments",
            ));
        }
        let first = scope.len();
        let mut values = Vec::with_capacity(binders.len());
        for (binder, arg) in binders.iter().zip(instance.args.iter()) {
            let binder_ty = eval::binder_type(judge, telescope, binder, &values).at(origin)?;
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
                    scope.define(binder_ty, value.clone(), Presence::Erased);
                    value
                }
                InstanceArg::Plain => {
                    Value::var(scope.bind(binder_ty, Mark::Erased, Presence::Erased))
                }
            };
            values.push(value);
        }
        // Each binder that is not defined is asked above every binder.
        for (place, (binder, arg)) in binders.iter().zip(instance.args.iter()).enumerate() {
            if let InstanceArg::Type(_) | InstanceArg::Key(_) = arg {
                continue;
            }
            let at = first.saturating_add(place);
            let ty = scope
                .ty(Lvl(count(at)))
                .cloned()
                .ok_or(internal(origin, "a binder past its scope"))?;
            let class = class::counting(judge, &scope.cx, binder.written, &ty).at(origin)?;
            let presence = presence_of_class(judge, &scope.cx, class, &ty)?;
            if let Some(slot) = scope.slots.get_mut(at) {
                slot.presence = presence;
                slot.mark = Some(mark_of(class));
                slot.tracked = class == Class::Tracked;
            }
        }
        let result = eval::open(judge, closure, &values, origin).at(origin)?;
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

/// What [`Scope::enter_branch`] hands back, for [`Scope::leave_branch`]: the
/// scope as it stood around the `match`.
#[derive(Clone, Debug)]
pub struct Entered {
    cx: Context,
    len: usize,
    fields: usize,
}

impl Entered {
    /// The level of each field of the branch, in order: they follow the
    /// scope around the `match`.
    pub fn fields(&self) -> impl Iterator<Item = Lvl> + use<> {
        let first = self.len;
        (first..first.saturating_add(self.fields)).map(|at| Lvl(count(at)))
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
pub fn global_exists(judge: &mut Judge<'_>, id: GlobalId) -> Result<bool, LowerError> {
    let Some(decl) = judge.signature.global(id).copied() else {
        return Ok(false);
    };
    match decl.kind {
        GlobalKind::Def => definition_runs(judge.info, id, origin_of(judge, decl.ty)),
        GlobalKind::Extern => {
            let origin = origin_of(judge, decl.ty);
            let cx = Context::new().erased();
            let ty = eval(judge, &Env::new(), decl.ty).at(origin)?;
            let ty = whnf(judge, &ty).at(origin)?;
            let found = class::class_of(judge, &cx, &ty).at(origin)?;
            Ok(match (ty.kind(), found) {
                (_, Class4::Zero) => false,
                (ValueKind::Pi(..), _) => true,
                (_, Class4::Many) => !size::no_byte(judge, &cx, &ty).at(origin)?,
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
/// stands in `cx`: the rule every other judgment of this file is read from.
/// A binder is erased when it is written `ghost` or `tracked`, or its type is
/// of class `ghost` or `tracked` at the instance; a type and a family of types
/// are of class `ghost`. Otherwise it is empty when its type has no size and
/// has leaves when it has one. The size is asked of `lang.md` 3.3 with no
/// hypothesis, since at an instance the rules decide it. `cx` holds every
/// binder the type may name, the fields after it too (see the module's
/// header).
pub fn presence(
    judge: &mut Judge<'_>,
    cx: &Context,
    written: Written,
    ty: &Value,
) -> Result<(Class, Presence), LowerError> {
    let class = class::counting(judge, cx, written, ty).at(Origin::CHECKER)?;
    let presence = presence_of_class(judge, cx, class, ty)?;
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
pub fn binder_presence(
    judge: &mut Judge<'_>,
    scope: &Scope,
    binder: &Binder,
) -> Result<Presence, LowerError> {
    let origin = origin_of(judge, binder.ty);
    let ty = eval(judge, scope.env(), binder.ty).at(origin)?;
    let class = class::counting(judge, scope.cx(), binder.written, &ty).at(origin)?;
    presence_of_class(judge, scope.cx(), class, &ty)
}

/// One field of a constructor or of a tuple type, opened over fresh
/// variables: what [`open_fields`] gives.
#[derive(Clone, Debug)]
pub struct Field {
    /// Its type, in weak head normal form, with the parameters and the
    /// fields before it in force, the fields as variables.
    pub ty: Value,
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

/// Every field of a telescope, opened in `cx`: each a variable after the
/// locals of `cx`, typed as the telescope says with the fields before it,
/// with what it is at runtime asked above every field (see the module's
/// header). A variable of `cx` is read by the type `cx` gives it, so a field
/// of type `P`, with `P: ghost Type` of the scope, is erased as the same type
/// is for a binder (`lang.md` 1.3 rule 3). A local `cx` holds with no known
/// type, as a fresh context gives none, is of unknown class, which counts as
/// `linear`. This is the one rule both erasure and layout read a field by.
pub fn open_fields(
    judge: &mut Judge<'_>,
    cx: &Context,
    telescope: &Telescope,
) -> Result<Vec<Field>, LowerError> {
    Ok(open_with(judge, cx, telescope, None)?.0)
}

/// The same, with `cx` and every field after its locals: the context the
/// type of each field is asked in.
pub fn opened_fields(
    judge: &mut Judge<'_>,
    cx: &Context,
    telescope: &Telescope,
) -> Result<(Vec<Field>, Context), LowerError> {
    open_with(judge, cx, telescope, None)
}

/// The fields of a constructor of a `type` whose parameters are `params`,
/// as [`open_fields`] opens them. A field whose class is not known at the
/// arguments takes the class it has under the parameters as the type
/// declares them, where that class is `tracked` or `ghost`: a type that
/// belongs to `tracked Type` or `ghost Type` does so by its class, at every
/// argument (`lang.md` 1.3, rule 2), and has no byte. So `alloc:
/// A.Owned(buf, 1)` has none where `A` is a variable no scope types, as an
/// erased parameter folded into a key is.
pub fn open_ctor_fields(
    judge: &mut Judge<'_>,
    cx: &Context,
    ctor: CtorId,
    params: &[Value],
) -> Result<Vec<Field>, LowerError> {
    Ok(opened_ctor_fields(judge, cx, ctor, params)?.0)
}

/// The same, with `cx` and every field after its locals, as
/// [`opened_fields`] gives them.
pub fn opened_ctor_fields(
    judge: &mut Judge<'_>,
    cx: &Context,
    ctor: CtorId,
    params: &[Value],
) -> Result<(Vec<Field>, Context), LowerError> {
    let decl = *judge.signature.ctor(ctor).ok_or(internal(
        Origin::CHECKER,
        "a constructor the signature does not hold",
    ))?;
    let declared = judge
        .signature
        .type_con(decl.type_con)
        .ok_or(internal(
            Origin::CHECKER,
            "a type the signature does not hold",
        ))?
        .own_params;
    let telescope = Telescope::of_term(Env::new().extend(params), decl.own_fields);
    open_with(judge, cx, &telescope, Some((declared, decl.own_fields)))
}

/// The fields of a telescope in `cx`, with `declared` the parameters and the
/// fields of the `type` whose constructor they are, when they are.
fn open_with(
    judge: &mut Judge<'_>,
    cx: &Context,
    telescope: &Telescope,
    declared: Option<(TelescopeId, TelescopeId)>,
) -> Result<(Vec<Field>, Context), LowerError> {
    let origin = Origin::CHECKER;
    let binders = eval::binders(judge, telescope, origin).at(origin)?;
    let declared = match declared {
        Some((params, fields)) => Some(declared_classes(judge, params, fields)?),
        None => None,
    };
    let mut inner = cx.clone();
    let mut earlier = Vec::with_capacity(binders.len());
    // Each type is kept as it evaluates too: a call of a definition that does
    // not reduce has the class of the sort it declares, which the weak head
    // normal form would lose to the `match` it unfolds to (rule 2 of
    // `lang.md` 1.3).
    let mut types = Vec::with_capacity(binders.len());
    for binder in &binders {
        let ty = eval::binder_type(judge, telescope, binder, &earlier).at(origin)?;
        let level = inner.depth();
        inner = inner.push(Local {
            ty: ty.clone(),
            definition: None,
        });
        types.push((ty, binder.written, level));
        earlier.push(Value::var(level));
    }
    let mut fields = Vec::with_capacity(types.len());
    for (place, (ty, written, level)) in types.into_iter().enumerate() {
        let forced = whnf(judge, &ty).at(origin)?;
        let binds_type = is_type_or_family(judge, inner.depth(), &forced)?;
        let class = match written {
            // `tracked T` owns the value out of the program, whatever the
            // class of `T` (`lang.md` 1.2).
            Written::Tracked => Class::Tracked,
            Written::Ghost => Class::Zero,
            Written::Once => Class::One,
            Written::None => {
                let here = class::class_of(judge, &inner, &ty).at(origin)?;
                let as_declared = declared.as_ref().and_then(|classes| classes.get(place));
                match (here, as_declared) {
                    (Class4::Unknown | Class4::One, Some(Class4::Tracked)) => Class::Tracked,
                    (Class4::Unknown | Class4::One, Some(Class4::Zero)) => Class::Zero,
                    _ => here.counted(),
                }
            }
        };
        let presence = presence_of_class(judge, &inner, class, &forced)?;
        fields.push(Field {
            ty: forced,
            mark: mark_of(class),
            level,
            presence,
            binds_type,
        });
    }
    Ok((fields, inner))
}

/// The class of each field of a constructor under the parameters of its
/// `type` as it declares them: each parameter and each field a variable,
/// typed by its declaration, in a context of their own.
///
/// # Cost
///
/// One `eval` of each parameter's type and each field's type, and one
/// [`class::class_of`] of each field's type. A layout asks it once per type
/// key, and a constructor's fields once per instance.
///
/// # Called by
///
/// `open_with`, for [`open_ctor_fields`].
fn declared_classes(
    judge: &mut Judge<'_>,
    params: TelescopeId,
    fields: TelescopeId,
) -> Result<Vec<Class4>, LowerError> {
    let origin = Origin::CHECKER;
    let mut cx = Context::new().erased();
    let params = Telescope::of_term(Env::new(), params);
    let mut values = Vec::new();
    for binder in eval::binders(judge, &params, origin).at(origin)? {
        let ty = eval::binder_type(judge, &params, &binder, &values).at(origin)?;
        values.push(Value::var(cx.depth()));
        cx = cx.push(Local {
            ty,
            definition: None,
        });
    }
    let fields = Telescope::of_term(Env::new().extend(&values), fields);
    let mut earlier = Vec::new();
    let mut classes = Vec::new();
    for binder in eval::binders(judge, &fields, origin).at(origin)? {
        let ty = eval::binder_type(judge, &fields, &binder, &earlier).at(origin)?;
        classes.push(class::class_of(judge, &cx, &ty).at(origin)?);
        earlier.push(Value::var(cx.depth()));
        cx = cx.push(Local {
            ty,
            definition: None,
        });
    }
    Ok(classes)
}

/// What each field of a constructor is at runtime when its type's parameters
/// are `params`, standing in the scope of `cx`. The fields are fresh
/// variables above the scope, so each one's type sees the fields before it,
/// and a field's class not known there is read as the type declares it, as
/// [`open_ctor_fields`] reads it.
pub fn ctor_fields(
    judge: &mut Judge<'_>,
    cx: &Context,
    ctor: CtorId,
    params: &[Value],
) -> Result<Vec<Presence>, LowerError> {
    let opened = open_ctor_fields(judge, cx, ctor, params)?;
    Ok(opened.iter().map(|field| field.presence).collect())
}

/// What each field of a tuple type is at runtime, the type standing in the
/// scope of `cx`.
pub fn tuple_fields(
    judge: &mut Judge<'_>,
    cx: &Context,
    telescope: &Telescope,
) -> Result<Vec<Presence>, LowerError> {
    let opened = open_fields(judge, cx, telescope)?;
    Ok(opened.iter().map(|field| field.presence).collect())
}

/// What is called at a call: an instance of a global, or a function value
/// of this function type, standing in the caller's scope.
pub enum Callee<'a> {
    /// An instance of a global, its keys read in `keys`.
    Instance {
        /// The table the instance's keys come from.
        keys: &'a TypeKeys,
        /// The instance.
        instance: &'a Instance,
    },
    /// A function value, by the binders of its type.
    Function {
        /// The binders of the function type.
        telescope: &'a Telescope,
        /// The caller's context, which the type's variables name.
        cx: &'a Context,
    },
}

/// What each binder of a callee is at a call, in order: an `Erased`
/// argument is not lowered, an `Empty` one is lowered for its effects and
/// gives no leaf, and a `Leaves` one gives its leaves.
pub fn call_presences(
    judge: &mut Judge<'_>,
    callee: &Callee<'_>,
) -> Result<Vec<Presence>, LowerError> {
    match callee {
        Callee::Instance { keys, instance } => {
            let (scope, _) = Scope::of_instance(judge, keys, instance)?;
            Ok(scope.binder_presences())
        }
        Callee::Function { telescope, cx } => {
            let opened = open_fields(judge, cx, telescope)?;
            Ok(opened.iter().map(|field| field.presence).collect())
        }
    }
}

/// The class of a `Let` and what it is at runtime, from the class of its
/// type in the scope and the mark written on it. A binding of class `ghost`
/// whose value may not end runs where it is written all the same (`lang.md`
/// 2.8): it counts as `linear`, and it is empty or has leaves by its size.
///
/// A binding out of the program whose value stands in code is empty, or has
/// the leaves of its type: the call stands in code whatever the class of what
/// it gives (rule 6 of `lang.md` 1.3), so it is lowered once, where it
/// stands. A call of a tracked function is nothing, and what it binds is held
/// as the fields of a value held `tracked` are, whatever its type (`lang.md`
/// 2.5): the binding is erased. Each test is the kernel's own, as it counted
/// the binding.
pub fn let_presence(
    judge: &mut Judge<'_>,
    scope: &Scope,
    id: LetId,
    ty: &Value,
) -> Result<(Class, Presence), LowerError> {
    let data = judge.store.let_data(id).ok_or(internal(
        Origin::CHECKER,
        "a binding the store does not hold",
    ))?;
    let origin = origin_of(judge, data.value);
    let class = class::counting(judge, scope.cx(), data.written, ty).at(origin)?;
    if action::calls_tracked(judge, scope.cx(), data.value).at(origin)? {
        let class = match class.used_once() {
            true => Class::Tracked,
            false => Class::Zero,
        };
        return Ok((class, Presence::Erased));
    }
    if !class.in_program() && stands_in_code(judge, scope, data.value)? {
        return match class {
            Class::Tracked => Ok((class, Presence::Empty)),
            _ => {
                let presence = presence_of_class(judge, scope.cx(), Class::One, ty)?;
                Ok((Class::One, presence))
            }
        };
    }
    let runs = class == Class::Zero && typing::may_not_end(judge, data.value);
    let class = if runs { Class::One } else { class };
    let presence = presence_of_class(judge, scope.cx(), class, ty)?;
    Ok((class, presence))
}

/// Whether the value of a binding stands in code: a call that is no term,
/// or a value that runs one where it runs, by the kernel's own tests, or a
/// call through a function value that a variable of the program holds, which
/// is no term either (rule 6 of `lang.md` 1.3). The scope knows which
/// variables the program holds.
fn stands_in_code(judge: &mut Judge<'_>, scope: &Scope, value: TermId) -> Result<bool, LowerError> {
    let origin = origin_of(judge, value);
    if action::runs_code(judge, value).at(origin)?
        || runs_below(judge, &mut scope.clone(), value, 0)?
    {
        return Ok(true);
    }
    let Some(Term::App(fun, _)) = judge.store.term(value) else {
        return Ok(false);
    };
    if !matches!(judge.store.term(fun), Some(Term::Var(_) | Term::Proj(..))) {
        return Ok(false);
    }
    let callee = eval(judge, scope.env(), fun).at(origin)?;
    let callee = whnf(judge, &callee).at(origin)?;
    Ok(match callee.kind() {
        ValueKind::Var(level, spine) => {
            scope.held(*level) == Some(Held::Program)
                && spine.iter().all(|elim| matches!(elim, Elim::Proj(..)))
        }
        _ => false,
    })
}

/// Whether `term` runs a call that is no term where it stands: itself, or a
/// part of it that runs, the value or the rest of a binding, a branch of a
/// `match`, a field of a tuple or of a constructor. A block that binds such a
/// call gives a new value, as the call does (`lang.md` 2.7): a `loop` whose
/// first state is bound before it is one. A lambda is not entered: its body
/// runs where it is called. `scope` takes the binders the walk passes under,
/// so the kernel reads each part where it stands.
fn runs_below(
    judge: &mut Judge<'_>,
    scope: &mut Scope,
    term: TermId,
    rec: u32,
) -> Result<bool, LowerError> {
    let origin = origin_of(judge, term);
    if rec >= MAX_DEPTH {
        return Err(LowerError::TooDeep { origin });
    }
    if action::is_action_call(judge, scope.cx(), term).at(origin)? {
        return Ok(true);
    }
    let next = rec.saturating_add(1);
    match judge.store.term(term) {
        Some(Term::Let(id)) => {
            let data = judge
                .store
                .let_data(id)
                .ok_or(internal(origin, "a binding the store does not hold"))?;
            if runs_below(judge, scope, data.value, next)? {
                return Ok(true);
            }
            let ty = eval(judge, scope.env(), data.ty).at(origin)?;
            let value = typing::bound_value(judge, scope.cx(), data.value, &ty).at(origin)?;
            let len = scope.len();
            scope.define(ty, value, Presence::Erased);
            let runs = runs_below(judge, scope, data.body, next);
            scope.truncate(len);
            runs
        }
        Some(Term::Match(id)) => {
            let data = judge
                .store
                .match_data(id)
                .ok_or(internal(origin, "a match the store does not hold"))?;
            if runs_below(judge, scope, data.scrutinee, next)? {
                return Ok(true);
            }
            let branches = judge.store.branches(data.branches).to_vec();
            for branch in &branches {
                let Some(entered) = scope.enter_branch(judge, &data, branch)? else {
                    continue;
                };
                let runs = runs_below(judge, scope, branch.body, next);
                scope.leave_branch(entered);
                if runs? {
                    return Ok(true);
                }
            }
            match data.default {
                Some(default) => runs_below(judge, scope, default, next),
                None => Ok(false),
            }
        }
        Some(Term::Tuple(_, fields)) => {
            let fields = judge.store.terms(fields).to_vec();
            any_runs_below(judge, scope, &fields, next)
        }
        Some(Term::App(fun, args)) if matches!(judge.store.term(fun), Some(Term::Ctor(..))) => {
            let args = judge.store.terms(args).to_vec();
            any_runs_below(judge, scope, &args, next)
        }
        _ => Ok(false),
    }
}

/// Whether any of `parts`, each standing in `scope`, runs a call that is no
/// term, as [`runs_below`] reads it.
fn any_runs_below(
    judge: &mut Judge<'_>,
    scope: &mut Scope,
    parts: &[TermId],
    rec: u32,
) -> Result<bool, LowerError> {
    for &part in parts {
        if runs_below(judge, scope, part, rec)? {
            return Ok(true);
        }
    }
    Ok(false)
}

/// Where the value of a path is held (`lang.md` 2.4): a variable where its
/// binder holds it, a field where the table says a value held as its record
/// is holds a field of that class, and anything else where the class of its
/// type says. A field through an address is an address, read by its type.
pub fn held(judge: &mut Judge<'_>, scope: &Scope, term: TermId) -> Result<Held, LowerError> {
    held_at_depth(judge, scope, term, 0)
}

fn held_at_depth(
    judge: &mut Judge<'_>,
    scope: &Scope,
    term: TermId,
    rec: u32,
) -> Result<Held, LowerError> {
    let origin = origin_of(judge, term);
    if rec >= MAX_DEPTH {
        return Err(LowerError::TooDeep { origin });
    }
    let next = rec.saturating_add(1);
    match judge
        .store
        .term(term)
        .ok_or(internal(origin, "a term the store does not hold"))?
    {
        Term::Var(ix) => Lvl::of_index(scope.depth(), ix)
            .and_then(|level| scope.held(level))
            .ok_or(internal(origin, "a variable past its scope")),
        Term::Proj(base, field, _) => {
            let holder = held_at_depth(judge, scope, base, next)?;
            if holder == Held::Erased {
                return Ok(Held::Erased);
            }
            let base_ty = typing::checked_type(judge, scope.cx(), base).at(origin)?;
            let base_ty = whnf(judge, &base_ty).at(origin)?;
            if !matches!(
                base_ty.kind(),
                ValueKind::TupleTy(..) | ValueKind::TypeCon(..)
            ) {
                return held_by_type(judge, scope, term);
            }
            let value = eval(judge, scope.env(), base).at(origin)?;
            let (written, ty) = field_type(judge, &value, &base_ty, field, origin)?;
            let class =
                class::field_held(judge, scope.cx(), holder.class(), written, &ty).at(origin)?;
            Ok(Held::of(class))
        }
        _ => held_by_type(judge, scope, term),
    }
}

/// Where a value that is no path is held: where the class of its type says.
fn held_by_type(judge: &mut Judge<'_>, scope: &Scope, term: TermId) -> Result<Held, LowerError> {
    let origin = origin_of(judge, term);
    let ty = typing::checked_type(judge, scope.cx(), term).at(origin)?;
    let class = class::counting(judge, scope.cx(), Written::None, &ty).at(origin)?;
    Ok(Held::of(class))
}

/// The mark written on field `field` of a record of type `ty`, in weak head
/// normal form, and its type there, with the fields before it read off
/// `value`.
pub fn field_type(
    judge: &mut Judge<'_>,
    value: &Value,
    ty: &Value,
    field: u32,
    origin: Origin,
) -> Result<(Written, Value), LowerError> {
    let telescope = match ty.kind() {
        ValueKind::TupleTy(telescope, _) => telescope.clone(),
        ValueKind::TypeCon(id, args, ..) => {
            let decl = judge
                .signature
                .type_con(*id)
                .ok_or(internal(origin, "a type the signature does not hold"))?;
            let [only] = decl.ctors.as_slice() else {
                return Err(internal(
                    origin,
                    "a field of a type of several constructors",
                ));
            };
            let arity = judge.store.telescope_len(decl.own_params) as usize;
            let ctor = judge.signature.ctor(*only).ok_or(internal(
                origin,
                "a constructor the signature does not hold",
            ))?;
            let params: Vec<Value> = args.iter().take(arity).cloned().collect();
            Telescope::of_term(Env::new().extend(&params), ctor.own_fields)
        }
        _ => return Err(internal(origin, "a field of what is no record")),
    };
    let binders = eval::binders(judge, &telescope, origin).at(origin)?;
    let binder = *binders
        .get(field as usize)
        .ok_or(internal(origin, "a field past the end of its record"))?;
    let mut earlier = Vec::with_capacity(field as usize);
    for number in 0..field {
        earlier.push(eval::project(judge, value, number, origin).at(origin)?);
    }
    let ty = eval::binder_type(judge, &telescope, &binder, &earlier).at(origin)?;
    Ok((binder.written, ty))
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
pub fn match_kind(
    judge: &mut Judge<'_>,
    scope: &Scope,
    data: &MatchData,
) -> Result<MatchKind, LowerError> {
    let origin = origin_of(judge, data.scrutinee);
    if data.branches.is_empty() && data.default.is_none() {
        return Ok(MatchKind::Refuted);
    }
    let ty = typing::checked_type(judge, scope.cx(), data.scrutinee).at(origin)?;
    let forced = whnf(judge, &ty).at(origin)?;
    // A `match` on an address reads the tag in the cell, which holds the
    // value whatever class its scrutinee is held at: that value is erased,
    // and taken apart whatever its constructors (`lang.md` 1.3 rule 5 and
    // 2.6).
    let in_cell = data.place.is_some();
    // A value held `tracked` is taken apart with no tag to read: the checker
    // let the match stand only where at most one constructor fits (`lang.md`
    // 1.3 rule 5).
    let tracked = !in_cell && held(judge, scope, data.scrutinee)? == Held::Tracked;
    // A scrutinee in an erased binding holds nothing to read. The checker
    // let the match stand only where at most one constructor fits its type
    // (`lang.md` 1.3 rule 5), whether or not the type has a size: a tuple
    // and a type of one constructor are taken apart with no instruction. A
    // generic body is checked once for every instance, and a binder it
    // reads may be erased at one whose type argument is of class `ghost`: there
    // a type with a tag to read has several constructors that fit, and that
    // instance is refused (`lang.md` 5).
    let erased = !in_cell && !tracked && erased_scrutinee(judge, scope, data.scrutinee);
    let id = match forced.kind() {
        ValueKind::TupleTy(..) => return Ok(MatchKind::OneBranch),
        ValueKind::TypeCon(id, ..) => *id,
        _ => return Err(internal(origin, "a match on a value that is not a type")),
    };
    let ctors = judge
        .signature
        .type_con(id)
        .ok_or(internal(origin, "a type the signature does not hold"))?
        .ctors
        .clone();
    match ctors.len() {
        0 => return Ok(MatchKind::Refuted),
        1 => return Ok(MatchKind::OneBranch),
        _ => {}
    }
    if let Some(alone) = size::built_alone(judge, scope.cx(), &forced).at(origin)? {
        return Ok(MatchKind::Alone(alone));
    }
    let sized = !size::no_byte(judge, scope.cx(), &forced).at(origin)?;
    // A value in the program of a type that needs no tag has bytes that
    // tell no constructor, so it is taken apart where its indices leave one
    // (`lang.md` 1.3 rule 5): its fields are read from its block. The tag is
    // judged as the layout judges it (`leaves.rs`).
    let in_program = !tracked && !erased && sized;
    if in_program && !size::untagged(judge, &forced).at(origin)? {
        return Ok(MatchKind::Switch);
    }
    let mut fitting = Vec::new();
    for ctor in ctors {
        let trace = super::trace::written(judge, scope.cx(), &forced, ctor).at(origin)?;
        if let Fit::Fits(_) = matching::fits(judge, scope.cx(), &forced, ctor, &trace).at(origin)? {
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
        // An erased scrutinee with several constructors that fit is a binder
        // the instance erases, whether its type has a tag or, of class
        // `ghost` there, no byte at all (`lang.md` 3.3 and 5).
        _ if erased => {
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
    let branches = judge.store.branches(data.branches);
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
pub fn runtime_position_check(
    judge: &Judge<'_>,
    scope: &Scope,
    term: TermId,
) -> Result<(), LowerError> {
    let origin = origin_of(judge, term);
    let node = judge
        .store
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
        | Term::TypeCon(..)
        | Term::TupleTy(..)
        | Term::Decided(_) => Err(internal(
            origin,
            "a term with no runtime form in a runtime position",
        )),
        _ => Ok(()),
    }
}

// ---- helpers -----------------------------------------------------------------

/// The rule itself, from the class the binder counts at: what is held at
/// `ghost` or `tracked` is not in the program (`lang.md` 1.1 and 5). A type or
/// a family is of class `ghost` already; it is asked again so that no type
/// ever reaches the table of leaves. `cx` holds every local `ty` names.
pub fn presence_of_class(
    judge: &mut Judge<'_>,
    cx: &Context,
    class: Class,
    ty: &Value,
) -> Result<Presence, LowerError> {
    if !class.in_program() {
        return Ok(Presence::Erased);
    }
    let forced = whnf(judge, ty).at(Origin::CHECKER)?;
    if is_type_or_family(judge, cx.depth(), &forced)? {
        return Ok(Presence::Erased);
    }
    if size::no_byte(judge, cx, &forced).at(Origin::CHECKER)? {
        return Ok(Presence::Empty);
    }
    Ok(Presence::Leaves)
}

/// Whether a type is `Type`, or a family of types: a function type whose
/// result, under fresh variables from `depth`, is again one of the two.
pub fn is_type_or_family(
    judge: &mut Judge<'_>,
    depth: Lvl,
    ty: &Value,
) -> Result<bool, LowerError> {
    let mut current = whnf(judge, ty).at(Origin::CHECKER)?;
    let mut depth = depth;
    for _ in 0..MAX_DEPTH {
        match current.kind() {
            ValueKind::Sort(..) => return Ok(true),
            ValueKind::Pi(telescope, closure, _) => {
                let arity = eval::binders(judge, telescope, Origin::CHECKER)
                    .at(Origin::CHECKER)?
                    .len();
                let fresh = eval::fresh(depth, arity);
                depth = Lvl(depth.0.saturating_add(count(arity)));
                let body =
                    eval::open(judge, closure, &fresh, Origin::CHECKER).at(Origin::CHECKER)?;
                current = whnf(judge, &body).at(Origin::CHECKER)?;
            }
            _ => return Ok(false),
        }
    }
    Err(LowerError::TooDeep {
        origin: Origin::CHECKER,
    })
}

/// True when a scrutinee holds nothing to read: a variable whose binder is
/// erased, a field of one at any depth (`pr.same`), or a call of one
/// (`below(less)`). Such a value is erased, and a runtime `match` takes it
/// apart without reading it (`lang.md` 1.3 rule 5). Only the head of the
/// path is followed: an erased variable among the arguments of a call says
/// nothing, since an argument at an erased binder is never lowered.
pub fn erased_scrutinee(judge: &Judge<'_>, scope: &Scope, term: TermId) -> bool {
    let mut at = term;
    // A path is no deeper than the term that holds it, and the store refuses
    // a term deeper than the checker walks, so the bound is never reached.
    for _ in 0..MAX_DEPTH {
        match judge.store.term(at) {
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
pub(crate) fn origin_of(judge: &Judge<'_>, term: TermId) -> Origin {
    judge.store.origin(term).unwrap_or(Origin::CHECKER)
}

/// An error of the compiler at `origin`.
pub(crate) fn internal(origin: Origin, what: &'static str) -> LowerError {
    LowerError::Internal { origin, what }
}

/// An error the core's data gave, as an error of the compiler at `origin`: a
/// checked program never makes a walk of it fail.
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
