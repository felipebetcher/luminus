//! The lowering: what the checker accepted, turned into a `Program` of the
//! runtime IR.
//!
//! It is one walk from `main` outwards and no IR in between. Erasure,
//! monomorphization and layout are not passes that rewrite the core; they are
//! judgments the walk asks on the way (`lang.md` 5). It reads the core through
//! `Cx` and evaluation, and a type through its value under the instance.

use lus_core::check::CheckInfo;
use lus_core::eval::Cx;
use lus_core::ids::{GlobalId, Name, Origin, TermId, TypeConId};
use lus_core::level::LevelGraph;

use crate::layout::{Layouts, Target};
use crate::rir::verify::verify;
use crate::rir::{CType, Program};

pub mod body;
pub mod erase;
pub mod externs;
pub mod facts;
pub mod instance;
pub mod leaves;
pub mod names;
pub mod types;

/// Lowers the program that `main` stands at the root of, for `target`.
///
/// It checks that `main` is `function (1 world: World) -> World`, lowers
/// every closed instance that a runtime position reaches from it once, and
/// gives every error it finds rather than stop at the first: one for each
/// instance that cannot be lowered. `names` gives the text of a name and
/// `global_name` the qualified name of a global, `module.name`; conversion
/// writes level equalities into `levels`. The program it gives passes the
/// verifier and has a layout on `target`.
pub fn lower(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    info: &CheckInfo,
    names: &dyn Fn(Name) -> String,
    global_name: &dyn Fn(GlobalId) -> String,
    main: GlobalId,
    target: Target,
) -> Result<Program, Vec<LowerError>> {
    let mut program = body::lower_program(cx, levels, info, names, global_name, main)?;
    // Whether a function returns, and whether it may free, depend on every
    // function it calls, so they are read once the program is whole.
    facts::settle(&mut program);
    // A checked program always lowers to a program the verifier accepts, so
    // one it refuses is a defect of the lowering.
    if verify(&program).is_err() {
        return Err(vec![LowerError::Internal {
            origin: Origin::CHECKER,
            what: "the lowered program does not verify",
        }]);
    }
    if Layouts::new(&program, target).is_err() {
        return Err(vec![LowerError::Internal {
            origin: Origin::CHECKER,
            what: "the lowered program has no layout on the target",
        }]);
    }
    Ok(program)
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
    /// LUS6003: a recursive call passes a lambda that captures a function
    /// value, so each turn would need a new struct type (`lang.md` 5).
    LambdaOverAFunctionValue {
        /// The call.
        call: Origin,
        /// Where the lambda is written.
        lambda: Origin,
        /// Where the function value it captures is bound.
        captured: Origin,
    },
    /// LUS6004: a definition that calls itself at a larger type: larger at
    /// every position and strictly larger at one.
    PolymorphicRecursion {
        /// The call.
        call: Origin,
        /// The instance being built.
        building: Instance,
        /// The larger instance the call asks for.
        asked: Instance,
        /// The instance being built, written `name(type, ..)`.
        building_text: String,
        /// The larger instance, written the same way.
        asked_text: String,
    },
    /// LUS6004 too: a chain of instances of one cycle grew past the depth
    /// `lang.md` 5 fixes, so monomorphization would not end.
    GrowingChain {
        /// The call that would make the chain longer.
        call: Origin,
        /// The instance the chain started at.
        first: Instance,
        /// The instance the call asks for.
        asked: Instance,
        /// The instance the chain started at, written `name(type, ..)`.
        first_text: String,
        /// The instance the call asks for, written the same way.
        asked_text: String,
    },
    /// LUS6006: one C symbol declared with two C types, by two externs of
    /// one name or by one generic extern at two layouts (`lang.md` 5).
    SymbolHasTwoTypes {
        /// The call that gave the symbol its second C type.
        origin: Origin,
        /// The extern of that call.
        declared: GlobalId,
        /// The name of the symbol.
        symbol: String,
        /// The C types of the parameters and of the result it had first.
        first: (Vec<CType>, Option<CType>),
        /// The C types the call gives it.
        second: (Vec<CType>, Option<CType>),
    },
    /// LUS6005: `main` is not `function (1 world: World) -> World`.
    WrongMain {
        /// Where `main` is defined.
        origin: Origin,
        /// The type it has.
        found: TermId,
        /// The type it has, in the surface syntax.
        found_text: String,
    },
    /// LUS6007: a function value with runtime captures put where a function
    /// is a code address: a field of a constructor or a tuple, the result of
    /// a function, the value of a `match` or a state of a `loop` (`lang.md`
    /// 5). Its captures would shift every leaf after it.
    CapturesStored {
        /// Where the lambda is written.
        origin: Origin,
        /// Where each of its runtime captures is bound, in order.
        captures: Vec<Origin>,
        /// The name of each capture, in the same order.
        names: Vec<String>,
        /// The field, the result, the `match` or the `loop` it was put in.
        place: Origin,
    },
    /// LUS9002: a term or a type is nested deeper than the lowering walks.
    /// It is a limit of the compiler, not a fault of the program.
    TooDeep {
        /// The term or definition where the limit was reached.
        origin: Origin,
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
            LowerError::LambdaOverAFunctionValue { .. } => 6003,
            LowerError::PolymorphicRecursion { .. } | LowerError::GrowingChain { .. } => 6004,
            LowerError::WrongMain { .. } => 6005,
            LowerError::SymbolHasTwoTypes { .. } => 6006,
            LowerError::CapturesStored { .. } => 6007,
            LowerError::TooDeep { .. } => 9002,
            LowerError::Internal { .. } => 9003,
        }
    }
}

/// Which of the shapes with no layout of `lang.md` 5 a type is.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum NoLayout {
    /// The type is stuck on an erased value, the term given here.
    StuckOnErased(TermId),
    /// A runtime field's type mentions a `Type` or a family that the same
    /// constructor or tuple binds.
    TypeInAField,
    /// The type holds a value of this type by value, in a runtime field not
    /// behind a `Ptr`, or holds this former again at a larger type: a value
    /// of it would hold itself, or its layout would never end.
    HoldsItself(TypeConId),
    /// An `extern` type the backend has no layout for: it knows `u64`, `Ptr`
    /// and `Str`.
    UnknownExtern(GlobalId),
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
    /// A binder of type `Type`, or of a family type such as the `Family` of
    /// `cast`, bound to its argument with the variables of the caller folded
    /// (`lang.md` 5).
    Type(TypeKey),
    /// A parameter of function type, bound to the closure passed for it
    /// (`lang.md` 5: the receiving function is generic in its captures).
    Closure(ClosureKey),
    /// Any other binder: the instance does not depend on it.
    Plain,
}

/// A type, or a family of types, with every variable of the scope it was
/// written in folded into one placeholder, interned to a number. Two keys are
/// equal only when those are convertible, which [`types::TypeKeys`] decides
/// by conversion and never by the printed text.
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
    /// A lambda with runtime captures: its body, then what each capture is
    /// in order.
    Lambda {
        /// The body of the lambda: the function it becomes.
        term: TermId,
        /// Where the lambda is written, which names the function.
        origin: Origin,
        /// Each runtime capture, in order.
        captures: Vec<CaptureKey>,
    },
}

/// One runtime capture of a lambda, as the key of the closure holds it.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum CaptureKey {
    /// A value that is not a function: the key of its type.
    Type(TypeKey),
    /// A function value: its own closure, since its leaves are the closure's.
    Closure {
        /// The closure the captured value is.
        key: ClosureKey,
        /// Where the captured value is bound.
        origin: Origin,
    },
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_main_the_signature_does_not_hold_is_a_defect() {
        let mut cx = Cx::default();
        let mut levels = LevelGraph::new();
        let info = CheckInfo::default();
        let result = lower(
            &mut cx,
            &mut levels,
            &info,
            &|_| String::new(),
            &|_| String::new(),
            GlobalId::new(0),
            Target::Arm64Apple,
        );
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
        let lambda = LowerError::LambdaOverAFunctionValue {
            call: Origin(1),
            lambda: Origin(2),
            captured: Origin(3),
        };
        let recursion = LowerError::PolymorphicRecursion {
            call: Origin(1),
            building: instance.clone(),
            asked: instance.clone(),
            building_text: String::new(),
            asked_text: String::new(),
        };
        let chain = LowerError::GrowingChain {
            call: Origin(1),
            first: instance.clone(),
            asked: instance,
            first_text: String::new(),
            asked_text: String::new(),
        };
        let stored = LowerError::CapturesStored {
            origin: Origin(1),
            captures: vec![Origin(2)],
            names: vec!["offset".to_string()],
            place: Origin(3),
        };
        let deep = LowerError::TooDeep { origin: Origin(1) };
        let main = LowerError::WrongMain {
            origin: Origin(1),
            found: term,
            found_text: String::new(),
        };
        let internal = LowerError::Internal {
            origin: Origin::CHECKER,
            what: "test",
        };
        let symbol = LowerError::SymbolHasTwoTypes {
            origin: Origin(1),
            declared: GlobalId::new(0),
            symbol: "puts".to_string(),
            first: (vec![CType::Leaf(crate::rir::Ty::Ptr)], Some(CType::Int)),
            second: (vec![CType::Leaf(crate::rir::Ty::Ptr)], None),
        };
        assert_eq!(no_layout.code(), 6002);
        assert_eq!(lambda.code(), 6003);
        assert_eq!(recursion.code(), 6004);
        assert_eq!(chain.code(), 6004);
        assert_eq!(deep.code(), 9002);
        assert_eq!(main.code(), 6005);
        assert_eq!(symbol.code(), 6006);
        assert_eq!(stored.code(), 6007);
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
                term: TermId::new(5),
                origin: Origin(3),
                captures: vec![
                    CaptureKey::Type(TypeKey(0)),
                    CaptureKey::Closure {
                        key: ClosureKey::Named,
                        origin: Origin(4),
                    },
                ],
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
