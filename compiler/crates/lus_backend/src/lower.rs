//! The lowering: what the checker accepted, turned into a `Program` of the
//! runtime IR.
//!
//! It is one walk from `main` outwards and no IR in between. Erasure,
//! monomorphization and layout are not passes that rewrite the core; they are
//! judgments the walk asks on the way (`lang.md` 5). It reads the core through
//! `Cx` and evaluation, and a type through its value under the instance.

use lus_core::check::CheckInfo;
use lus_core::eval::Cx;
use lus_core::ids::{GlobalId, Origin, TermId, TypeConId};

use crate::layout::Target;
use crate::rir::Program;

pub mod body;
pub mod erase;
pub mod externs;
pub mod instance;
pub mod leaves;
pub mod types;

/// Lowers the program that `main` stands at the root of, for `target`.
///
/// It will check that `main` is `function (1 world: World) -> World`, lower
/// every closed instance that a runtime position reaches from it once, and
/// give every error it finds rather than stop at the first. Today it lowers
/// nothing and says so.
pub fn lower(
    cx: &mut Cx,
    info: &CheckInfo,
    main: GlobalId,
    target: Target,
) -> Result<Program, Vec<LowerError>> {
    // Nothing is read yet; the parameters are the ones the finished walk
    // needs, so that its callers are written against them now.
    let _ = (cx, info, main, target);
    Err(vec![LowerError::Internal {
        origin: Origin::CHECKER,
        what: "the lowering is not built yet",
    }])
}

/// Why the lowering refused a program the checker accepted. Each variant is
/// one code of `lang.md` section 8 and carries what that row says to show.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum LowerError {
    /// LUS6002: a runtime binder whose type has no layout at this instance.
    NoLayout {
        /// The binder.
        origin: Origin,
        /// Its type, as it stands in the core.
        ty: TermId,
        /// Which of the shapes of `lang.md` 5 with no layout it is.
        why: NoLayout,
    },
    /// LUS6004: a definition that calls itself at a larger type.
    PolymorphicRecursion {
        /// The call.
        call: Origin,
        /// The instance being built.
        building: Instance,
        /// The larger instance the call asks for.
        asked: Instance,
    },
    /// LUS6005: `main` is not `function (1 world: World) -> World`.
    WrongMain {
        /// Where `main` is defined.
        origin: Origin,
        /// The type it has.
        found: TermId,
    },
    /// LUS9003: the lowering found the checked core in a shape a checked
    /// program cannot have. It is a defect of the compiler.
    Internal {
        /// The term or definition where it was found.
        origin: Origin,
        /// What was wrong.
        what: &'static str,
    },
}

impl LowerError {
    /// The number of the error's row in `lang.md` section 8.
    pub fn code(&self) -> u16 {
        match self {
            LowerError::NoLayout { .. } => 6002,
            LowerError::PolymorphicRecursion { .. } => 6004,
            LowerError::WrongMain { .. } => 6005,
            LowerError::Internal { .. } => 9003,
        }
    }
}

/// Which of the three shapes with no layout of `lang.md` 5 a type is.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum NoLayout {
    /// The type is stuck on an erased value, the term given here.
    StuckOnErased(TermId),
    /// A constructor or tuple field binds a `Type`.
    TypeInAField,
    /// The type holds a value of this type by value, in a runtime field not
    /// behind a `Ptr`: a value of it would hold itself.
    HoldsItself(TypeConId),
    /// The type has no size (`lang.md` 3.3), so a value of it occupies no
    /// place in memory and there is nothing to lay out.
    NoSize,
}

/// One closed instance of a definition: the global and a closed argument for
/// each binder of its signature that a type or a closure decides.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Instance {
    /// The definition.
    pub global: GlobalId,
    /// One entry for each binder of its signature, in order.
    pub args: Vec<InstanceArg>,
}

/// What an instance fixes for one binder of the signature.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum InstanceArg {
    /// A binder of type `Type`, bound to a closed type.
    Type(TypeKey),
    /// A parameter of function type, bound to the closure passed for it
    /// (`lang.md` 5: the receiving function is generic in its captures).
    Closure(ClosureKey),
    /// Any other binder: the instance does not depend on it.
    Plain,
}

/// A closed type in normal form, interned to a number. Two keys are equal
/// only when the types are convertible, which [`types::TypeKeys`] decides by
/// conversion and never by the printed text.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct TypeKey(u32);

impl TypeKey {
    /// The key's number: the order in which its type was first seen.
    pub fn index(self) -> u32 {
        self.0
    }
}

/// The closure passed for a parameter of function type: what the function
/// value is made of at runtime.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum ClosureKey {
    /// A named function, or a lambda with no runtime capture: one code
    /// address and nothing else.
    Named,
    /// A lambda with runtime captures: the function its `Origin` names, then
    /// the type of each capture in order.
    Lambda {
        /// Where the lambda is written.
        origin: Origin,
        /// The closed type of each runtime capture.
        captures: Vec<TypeKey>,
    },
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lowering_says_it_is_not_built() {
        let mut cx = Cx::default();
        let info = CheckInfo::default();
        let result = lower(&mut cx, &info, GlobalId::new(0), Target::Arm64Apple);
        let Err(errors) = result else {
            panic!("the lowering gave a program");
        };
        assert_eq!(errors.len(), 1);
        assert!(matches!(errors.first(), Some(LowerError::Internal { .. })));
        assert_eq!(errors.first().map(LowerError::code), Some(9003));
    }

    #[test]
    fn each_error_has_its_code() {
        let term = TermId::new(0);
        let instance = Instance {
            global: GlobalId::new(0),
            args: vec![InstanceArg::Plain],
        };
        let no_layout = LowerError::NoLayout {
            origin: Origin(1),
            ty: term,
            why: NoLayout::TypeInAField,
        };
        let recursion = LowerError::PolymorphicRecursion {
            call: Origin(1),
            building: instance.clone(),
            asked: instance,
        };
        let main = LowerError::WrongMain {
            origin: Origin(1),
            found: term,
        };
        let internal = LowerError::Internal {
            origin: Origin::CHECKER,
            what: "test",
        };
        assert_eq!(no_layout.code(), 6002);
        assert_eq!(recursion.code(), 6004);
        assert_eq!(main.code(), 6005);
        assert_eq!(internal.code(), 9003);
    }

    #[test]
    fn instances_order_as_keys_of_a_map() {
        let named = Instance {
            global: GlobalId::new(1),
            args: vec![InstanceArg::Closure(ClosureKey::Named)],
        };
        let lambda = Instance {
            global: GlobalId::new(1),
            args: vec![InstanceArg::Closure(ClosureKey::Lambda {
                origin: Origin(3),
                captures: vec![TypeKey(0)],
            })],
        };
        let mut table = std::collections::BTreeMap::new();
        table.insert(lambda.clone(), 1);
        table.insert(named.clone(), 0);
        table.insert(lambda.clone(), 2);
        assert_eq!(table.len(), 2);
        assert_eq!(table.keys().next(), Some(&named));
        assert_eq!(TypeKey(4).index(), 4);
    }
}
