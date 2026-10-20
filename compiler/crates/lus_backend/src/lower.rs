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
use crate::rir::{CType, DataId, Lay, Program};

pub mod body;
pub mod elide;
pub mod erase;
pub mod externs;
pub mod facts;
pub mod instance;
pub mod leaves;
pub mod names;
pub mod types;

/// What a program is lowered from: where it starts, what else its caller
/// names, the constants whose address is taken, and what C may call.
#[derive(Clone, Copy, Default, Debug)]
pub struct Entries<'a> {
    /// `main`, checked for its type (`lang.md` 4.2) and made the entry of
    /// the program, when there is one.
    pub main: Option<GlobalId>,
    /// Definitions lowered with no `main`, as functions of the program its
    /// caller names. Nothing is checked of their types. A root is lowered
    /// at the one instance that fixes nothing, so it has no `Type` binder
    /// and no key; it is named as an instance is, and called as one is: a
    /// binder it gives back in place is the address of its cell (`lang.md`
    /// 5).
    pub roots: &'a [GlobalId],
    /// Top-level definitions that are values in the program, each put in
    /// read-only static data, where `.ref` of it points (`lang.md` 2.15).
    pub constants: &'a [GlobalId],
    /// The `pub` definitions of the root module, each with the name the
    /// linker sees it under: the ones that are C symbols are exported
    /// (`lang.md` 5).
    pub exports: &'a [Exported<'a>],
}

/// A `pub` definition of the root module, and its name there.
///
/// It is a C symbol when it is a function that runs, has no `Type` binder
/// and no key, and has a C prototype, which is read as an extern's is
/// (`lang.md` 5). `main` is the C `main` already. Any other is not a symbol,
/// and is not lowered for being named here. A definition whose value is
/// another global is an alias of the symbol of that global: the two names
/// are one function.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Exported<'a> {
    /// The definition.
    pub global: GlobalId,
    /// Its name in the root module.
    pub name: &'a str,
}

/// Lowers what `entries` names, for `target`, and puts the value of each
/// constant it names in read-only static data: every value form is emitted
/// there, once (`lang.md` 2.15 and 5). Beside the program comes the
/// constant of each definition, in the order of `entries.constants`.
///
/// Every closed instance that a runtime position reaches from an entry is
/// lowered once, and every error found is given rather than the first: one
/// for each instance that cannot be lowered. `names` gives the text of a
/// name and `global_name` the qualified name of a global, `module.name`;
/// conversion writes level equalities into `levels`. The program passes the
/// verifier and has a layout on `target`.
///
/// `cx` holds no variable of the program ([`Cx::hold_in_program`]). Only
/// the judgments of the checker read that set: whether a call is a term,
/// and what code a value holds (`lang.md` 2.15 and rule 6 of 1.3). The
/// lowering asks neither, and evaluation unfolds a definition by whether
/// it is an action alone, not by that set.
pub fn lower_entries(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    info: &CheckInfo,
    names: &dyn Fn(Name) -> String,
    global_name: &dyn Fn(GlobalId) -> String,
    entries: Entries<'_>,
    target: Target,
) -> Result<(Program, Vec<DataId>), Vec<LowerError>> {
    lower_entries_laid(cx, levels, info, names, global_name, entries, target)
        .map(|(program, data, _)| (program, data))
}

/// Every type the lowering laid out: its term under the one binder of the
/// placeholder of the keys, and what a place of it holds.
pub type Laid = Vec<(TermId, Lay)>;

/// The same, with every type the lowering laid out. The layout the checker
/// computes is compared with these (`lang.md` section 5).
pub fn lower_entries_laid(
    cx: &mut Cx,
    levels: &mut LevelGraph,
    info: &CheckInfo,
    names: &dyn Fn(Name) -> String,
    global_name: &dyn Fn(GlobalId) -> String,
    entries: Entries<'_>,
    target: Target,
) -> Result<(Program, Vec<DataId>, Laid), Vec<LowerError>> {
    let lowered = body::lower_program(cx, levels, info, names, global_name, entries, target)?;
    let mut program = lowered.program;
    elide::elide(&mut program, &lowered.roles);
    let program = settled(program, &lowered.sized, target)?;
    Ok((program, lowered.data, lowered.laid))
}

/// The facts of a whole program settled, then the program held against the
/// verifier and the layouts of `target`.
fn settled(
    mut program: Program,
    sized: &[facts::Sized],
    target: Target,
) -> Result<Program, Vec<LowerError>> {
    // Whether a function returns, and whether it may free, depend on every
    // function it calls, so they are read once the program is whole; the
    // size of a cell depends on the target.
    facts::settle(&mut program, sized, target);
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
    /// LUS6010: an argument or the result of an `extern` symbol is an array
    /// by value. C has no array by value: a parameter written `T a[n]` is a
    /// `T *` (`lang.md` 5).
    ArrayToC {
        /// The call.
        origin: Origin,
        /// The extern.
        declared: GlobalId,
    },
    /// LUS6005: `main` has another type than its own (`lang.md` 4.2).
    WrongMain {
        /// Where `main` is defined.
        origin: Origin,
        /// The type it has.
        found: TermId,
        /// The type it has, in the surface syntax.
        found_text: String,
        /// The type it should have, in the surface syntax.
        expected: &'static str,
    },
    /// LUS6008: an instance erases a binder that the generic body reads or
    /// matches on, since the type argument it depends on is of class `0`
    /// there (`lang.md` 5).
    ErasedAtInstance {
        /// The read or the `match`.
        origin: Origin,
        /// The generic definition.
        definition: GlobalId,
        /// The argument of the instance that is of class `0`, in the surface
        /// syntax.
        argument: String,
        /// The type parameter that argument is given to.
        binder: String,
    },
    /// A generic body reads or matches on a binder that its instance erases
    /// (`lang.md` 5). Where an argument of the instance is of class `0`, the
    /// lowering tells it as `ErasedAtInstance`; where none is, the checker
    /// let through what it should not have, and it is a defect (LUS9003).
    ErasedBinder {
        /// The read or the `match`.
        origin: Origin,
        /// Which of the two it is.
        used: ErasedUse,
    },
    /// LUS9001: the program needs something this compiler does not build
    /// yet.
    NotBuilt {
        /// Where it is needed.
        origin: Origin,
        /// What is not built.
        what: &'static str,
    },
    /// LUS9002: a term or a type is nested deeper than the lowering walks.
    /// It is a limit of the compiler, not a fault of the program.
    TooDeep {
        /// The term or definition where the limit was reached.
        origin: Origin,
    },
    /// LUS9002: a value holds more leaves than the runtime IR lists, outside
    /// a cell: a record, a tuple or an array passed or kept by value, or an
    /// array value `[e; n]` that no cell holds. It is a limit of the
    /// compiler, not a fault of the program.
    TooLarge {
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
            LowerError::PolymorphicRecursion { .. } | LowerError::GrowingChain { .. } => 6004,
            LowerError::WrongMain { .. } => 6005,
            LowerError::SymbolHasTwoTypes { .. } => 6006,
            LowerError::ErasedAtInstance { .. } => 6008,
            LowerError::ArrayToC { .. } => 6010,
            LowerError::NotBuilt { .. } => 9001,
            LowerError::TooDeep { .. } | LowerError::TooLarge { .. } => 9002,
            LowerError::ErasedBinder { .. } | LowerError::Internal { .. } => 9003,
        }
    }
}

/// How a generic body uses a binder its instance erases.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ErasedUse {
    /// It reads or stores the binder.
    Read,
    /// It matches on the binder, whose type has no tag at the instance.
    Match,
}

impl ErasedUse {
    /// What the body is told.
    pub fn what(self) -> &'static str {
        match self {
            ErasedUse::Read => {
                "a generic body reads a binder that this instance erases, since its type \
                 argument is of class `0`: give the type parameter the class `*` or `1`"
            }
            ErasedUse::Match => {
                "a generic body matches on a binder that this instance erases, since its type \
                 argument is of class `0`: give the type parameter the class `*` or `1`, or \
                 match on a type with a tag"
            }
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
    /// behind a `Ref`, or holds this former again at a larger type: a value
    /// of it would hold itself, or its layout would never end.
    HoldsItself(TypeConId),
    /// An `extern` type the backend has no layout for: one that its table
    /// does not have.
    UnknownExtern(GlobalId),
    /// The type has no size (`lang.md` 3.3), so a value of it occupies no
    /// place in memory and there is nothing to lay out.
    NoSize,
    /// An array whose length is not closed where it stands, the length given
    /// here: at a local, a field or a tuple entry its bytes would be known
    /// only at runtime (`lang.md` 2.10).
    LengthRuns(TermId),
    /// `Str` bare: it has no size of its own and is held behind a `Ref`
    /// (`lang.md` 5).
    BareStr,
    /// The type takes `2^64` bytes or more, so no cell of it ends below
    /// `2^64` (`lang.md` 2.10 and 5).
    TooLarge,
}

/// One closed instance of a definition: the global and a closed argument for
/// each binder of its signature that a type decides.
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
    /// A key, a binder written `const T`: its closed value, interned like a
    /// type. The instance is compiled for that value, and the key is
    /// nothing at the call (`lang.md` 2.15).
    Key(TypeKey),
    /// Any other binder: the instance does not depend on it. A parameter of
    /// function type is one: a function value is a code address whatever
    /// function it is (`lang.md` 5).
    Plain,
}

/// A type, a family of types, or the value of a key, with every variable of
/// the scope it was written in folded into one placeholder, interned to a number. Two keys are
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_main_the_signature_does_not_hold_is_a_defect() {
        let mut cx = Cx::default();
        let mut levels = LevelGraph::new();
        let info = CheckInfo::default();
        let entries = Entries {
            main: Some(GlobalId::new(0)),
            ..Entries::default()
        };
        let result = lower_entries(
            &mut cx,
            &mut levels,
            &info,
            &|_| String::new(),
            &|_| String::new(),
            entries,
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
        let deep = LowerError::TooDeep { origin: Origin(1) };
        assert_eq!(LowerError::TooLarge { origin: Origin(1) }.code(), 9002);
        let main = LowerError::WrongMain {
            origin: Origin(1),
            found: term,
            found_text: String::new(),
            expected: instance::MAIN_TYPE,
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
        assert_eq!(recursion.code(), 6004);
        assert_eq!(chain.code(), 6004);
        assert_eq!(deep.code(), 9002);
        assert_eq!(main.code(), 6005);
        assert_eq!(symbol.code(), 6006);
        let erased = LowerError::ErasedAtInstance {
            origin: Origin(1),
            definition: GlobalId::new(0),
            argument: "Lt(0, 1)".to_string(),
            binder: "T".to_string(),
        };
        assert_eq!(erased.code(), 6008);
        let not_built = LowerError::NotBuilt {
            origin: Origin(1),
            what: "test",
        };
        assert_eq!(not_built.code(), 9001);
        assert_eq!(internal.code(), 9003);
        let read = LowerError::ErasedBinder {
            origin: Origin(1),
            used: ErasedUse::Read,
        };
        assert_eq!(read.code(), 9003);
    }

    #[test]
    fn instances_order_as_keys_of_a_map() {
        let plain = Instance {
            global: GlobalId::new(1),
            args: vec![InstanceArg::Plain],
        };
        let typed = Instance {
            global: GlobalId::new(1),
            args: vec![InstanceArg::Type(TypeKey(0))],
        };
        let mut table = std::collections::BTreeMap::new();
        table.insert(plain.clone(), 1);
        table.insert(typed.clone(), 0);
        table.insert(plain.clone(), 2);
        assert_eq!(table.len(), 2);
        assert_eq!(table.get(&plain), Some(&2));
        assert_eq!(TypeKey(4).index(), 4);
    }
}
