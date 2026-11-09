//! The lowering: what the checker accepted, turned into a `Program` of the
//! runtime IR.
//!
//! It is one walk from `main` outwards and no IR in between. Erasure,
//! monomorphization and layout are not passes that rewrite the core; they are
//! judgments the walk asks on the way (`lang.md` 5). Every one of them is the
//! kernel's ([`judge`]): a type is read as the kernel's value of it at the
//! instance.

use lus_kernel::Checked;
use lus_term::check::CheckInfo;
use lus_term::ids::{GlobalId, Name, Origin, TermId, TypeConId};
use lus_term::library::Known;
use lus_term::signature::{GlobalKind, Signature};
use lus_term::store::TermStore;

use judge::{Elim, Judge, Value, ValueKind};

use crate::layout::{Layouts, Target};
use crate::rir::verify::verify;
use crate::rir::{CType, DataId, Lay, Program};

// The body and the externs are read on the kernel by #811's port; until it
// lands they are left out of the build.
#[cfg(any())]
pub mod body;
pub mod elide;
pub mod erase;
#[cfg(any())]
pub mod externs;
pub mod facts;
pub mod forward;
pub mod inline;
pub mod instance;
pub mod judge;
pub mod leaves;
pub mod names;
pub mod shown;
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
    /// read-only static data, where `.pointer` of it points (`lang.md` 2.15).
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
/// The program passes the verifier and has a layout on `target`.
///
/// `store` and `signature` are the program the kernel checked, and the
/// lowering reads them through one kernel and adds nothing to them
/// (`docs/compiler.md` 3.6).
///
/// `checked` is the kernel's yes: the lowering takes no step until it
/// vouches for every definition of the signature (`docs/compiler.md` 3.5).
#[allow(clippy::too_many_arguments)]
pub fn lower_entries(
    store: &TermStore,
    signature: &Signature,
    checked: &Checked,
    info: &CheckInfo,
    names: &dyn Fn(Name) -> String,
    global_name: &dyn Fn(GlobalId) -> String,
    entries: Entries<'_>,
    target: Target,
) -> Result<(Program, Vec<DataId>), Vec<LowerError>> {
    lower_entries_laid(
        store,
        signature,
        checked,
        info,
        names,
        global_name,
        entries,
        target,
    )
    .map(|(program, data, _)| (program, data))
}

/// Every type the lowering laid out: the kernel's value of it, the variables
/// of its scope folded into the one placeholder of the keys
/// ([`types::PLACEHOLDER`]), and what a place of it holds.
pub type Laid = Vec<(Value, Lay)>;

/// The same, with every type the lowering laid out. The layout the checker
/// computes is compared with these (`lang.md` section 5).
#[allow(clippy::too_many_arguments)]
pub fn lower_entries_laid(
    store: &TermStore,
    signature: &Signature,
    checked: &Checked,
    info: &CheckInfo,
    names: &dyn Fn(Name) -> String,
    global_name: &dyn Fn(GlobalId) -> String,
    entries: Entries<'_>,
    target: Target,
) -> Result<(Program, Vec<DataId>, Laid), Vec<LowerError>> {
    let mut judge = Judge::new(store, signature, info);
    unchecked(&judge, checked)?;
    unkinded(&judge, info)?;
    let lowered = lower_program(&mut judge, info, names, global_name, entries, target)?;
    let mut program = lowered.program;
    let mut sized = lowered.sized;
    elide::elide(&mut program, &lowered.roles);
    forward::drop_forwards(&mut program, &lowered.lambdas, &mut sized);
    inline::inline_matched_calls(&mut program);
    let program = settled(program, &sized, target)?;
    Ok((program, lowered.data, lowered.laid))
}

/// Refuses a signature with a definition the kernel did not accept. What
/// the lowering compiles is what the kernel checked, and nothing else: the
/// checker's passes infer, and only the kernel's yes says that what they
/// wrote holds (`docs/compiler.md` 3.5). A caller that lowers a definition
/// the kernel refused or never saw is a defect.
fn unchecked(judge: &Judge<'_>, checked: &Checked) -> Result<(), Vec<LowerError>> {
    let signature = judge.signature;
    let missing: Vec<LowerError> = (0..signature.global_count())
        .map(GlobalId::new)
        .filter(|id| {
            signature
                .global(*id)
                .is_some_and(|decl| decl.kind == GlobalKind::Def)
                && !checked.vouches_for(*id)
        })
        .map(|id| LowerError::Internal {
            origin: signature
                .global(id)
                .map_or(Origin::CHECKER, |decl| erase::origin_of(judge, decl.ty)),
            what: "a definition the kernel did not accept",
        })
        .collect();
    if missing.is_empty() {
        Ok(())
    } else {
        Err(missing)
    }
}

/// Refuses a `CheckInfo` that leaves the kind of a definition out. Whether a
/// definition runs, or is erased or tracked, is the checker's answer
/// (`lang.md` 1.2), and the lowering has no other: lowering one it was not
/// given as code could run a ghost. So the lowering takes no step until every
/// definition has its kind, whoever calls it.
fn unkinded(judge: &Judge<'_>, info: &CheckInfo) -> Result<(), Vec<LowerError>> {
    let signature = judge.signature;
    let missing: Vec<LowerError> = (0..signature.global_count())
        .map(GlobalId::new)
        .filter(|id| {
            signature
                .global(*id)
                .is_some_and(|decl| decl.kind == GlobalKind::Def)
                && info.erased.get(id.index() as usize).is_none()
        })
        .map(|id| LowerError::Internal {
            origin: signature
                .global(id)
                .map_or(Origin::CHECKER, |decl| erase::origin_of(judge, decl.ty)),
            what: "a definition the checker gave no kind",
        })
        .collect();
    if missing.is_empty() {
        Ok(())
    } else {
        Err(missing)
    }
}

/// The body of the lowering, until the port of `body.rs` lands.
#[cfg(not(any()))]
fn lower_program(
    _judge: &mut Judge<'_>,
    _info: &CheckInfo,
    _names: &dyn Fn(Name) -> String,
    _global_name: &dyn Fn(GlobalId) -> String,
    _entries: Entries<'_>,
    _target: Target,
) -> Result<Lowered, Vec<LowerError>> {
    Err(vec![LowerError::Internal {
        origin: Origin::CHECKER,
        what: "the body of the lowering is not ported to the kernel yet",
    }])
}

/// What the body of the lowering gives, until the port of `body.rs` lands.
#[cfg(not(any()))]
struct Lowered {
    program: Program,
    sized: Vec<facts::Sized>,
    roles: elide::Roles,
    lambdas: std::collections::BTreeSet<crate::rir::FuncId>,
    data: Vec<DataId>,
    laid: Laid,
}

#[cfg(any())]
use body::lower_program;

/// The facts of a whole program settled, then the program held against the
/// verifier and the layouts of `target`.
fn settled(
    mut program: Program,
    sized: &[facts::Sized],
    target: Target,
) -> Result<Program, Vec<LowerError>> {
    // Whether a function returns depends on every function it calls, so it
    // is read once the program is whole; the size of a cell depends on the
    // target.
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

/// What a declared C function written with `...` takes that C does not
/// pass there (`lang.md` 5). A binder is named by its position among the
/// binders of the extern.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum VariadicWrong {
    /// No binder before `...` crosses to C, and C reads the arguments of
    /// `...` from one that does.
    NoFixed,
    /// A binder after `...` crosses as nothing: a token, an erased binder,
    /// or a value of no size.
    Nothing(usize),
    /// A binder after `...` is an integer narrower than 32 bits, a byte, or
    /// a variant, which C promotes to `int` before such a call.
    Promoted(usize),
    /// A binder after `...` is a struct, which each target passes there in
    /// a way of its own.
    Struct(usize),
    /// A binder after `...` is an `f32`, which C promotes to `double`
    /// before such a call.
    Single(usize),
    /// A binder before `...`, or the result, is a struct.
    FixedStruct,
}

/// Why the lowering refused a program the checker accepted. Each variant is
/// one code of `lang.md` section 8 and carries what that row says to show.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum LowerError {
    /// LUS6002: a runtime binder whose type has no layout at this instance.
    NoLayout {
        /// The binder, or the term whose type has no layout.
        origin: Origin,
        /// Its type, written as it stands at the instance ([`shown`]).
        ty: String,
        /// Which of the shapes of `lang.md` 5 with no layout it is. The
        /// value a shape names is the one to show, written the same way:
        /// the erased value the type is stuck on, or what runs in the length
        /// of the array, `count` of `natural(count)`.
        why: NoLayout,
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
        /// Whether `...` follows the parameters, first and second.
        variadic: [bool; 2],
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
    /// LUS6011: an argument or the result of an `extern` symbol holds a code
    /// address, on its own or in a field. The function it names has the
    /// convention of the program, which C does not call (`lang.md` 5).
    CodeToC {
        /// The call.
        origin: Origin,
        /// The extern.
        declared: GlobalId,
    },
    /// LUS6013: a declared C function written with `...` takes something C
    /// does not pass where it stands (`lang.md` 5).
    Variadic {
        /// The call.
        origin: Origin,
        /// The extern.
        declared: GlobalId,
        /// What is wrong.
        wrong: VariadicWrong,
    },
    /// LUS6015: an argument or the result of an `extern` symbol holds a
    /// vector. C has no vector type of its own, and the C ABI of each target
    /// passes those of its compilers its own way (`lang.md` 5).
    VectorToC {
        /// The call.
        origin: Origin,
        /// The extern.
        declared: GlobalId,
    },
    /// LUS6014: a declared C function named where a function value is
    /// asked: its address has C's convention, and a function value has the
    /// program's (`lang.md` 5).
    DeclaredAsValue {
        /// The mention.
        origin: Origin,
        /// The extern.
        declared: GlobalId,
    },
    /// LUS6005: `main` has another type than its own (`lang.md` 4.2).
    WrongMain {
        /// Where `main` is defined.
        origin: Origin,
        /// The type it is declared with.
        found: TermId,
        /// The type it should have, in the surface syntax.
        expected: &'static str,
    },
    /// A generic body reads or matches on a binder that its instance erases
    /// (`lang.md` 5). The checker refuses the call that makes such an
    /// instance (LUS6008), so the lowering meets one only where the checker
    /// let through what it should not have: a defect (LUS9003).
    ErasedBinder {
        /// The read or the `match`.
        origin: Origin,
        /// Which of the two it is.
        used: ErasedUse,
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
                "a generic body reads a binder that this instance erases, and the checker let \
                 the call that makes the instance through (LUS6008)"
            }
            ErasedUse::Match => {
                "a generic body matches on a binder that this instance erases, and the checker \
                 let the call that makes the instance through (LUS6008)"
            }
        }
    }
}

/// LUS6002 for `ty`, a type standing under the locals named `scope`,
/// outermost first, that has no layout for the reason `why`. The type is
/// written as it stands, not unfolded, so the message shows `Slot(n)` where
/// the source writes it and not the `match` it unfolds to.
pub(crate) fn no_layout(
    judge: &mut Judge<'_>,
    names: &dyn Fn(Name) -> String,
    scope: &[Name],
    origin: Origin,
    ty: &Value,
    why: NoLayout<Value>,
) -> LowerError {
    let why = match why {
        NoLayout::LengthRuns(length) => NoLayout::LengthRuns(what_runs(judge, length)),
        NoLayout::SizeRuns(length) => NoLayout::SizeRuns(what_runs(judge, length)),
        why => why,
    };
    let why = why.map(|value| shown::shown(judge, names, scope, &value));
    LowerError::NoLayout {
        origin,
        ty: shown::shown(judge, names, scope, ty),
        why,
    }
}

/// What runs in the length of an array: the integer inside `natural(count)`, or
/// the length itself when it is written another way (`lang.md` 2.10).
fn what_runs(judge: &Judge<'_>, length: Value) -> Value {
    let nat = judge
        .signature
        .builtins()
        .global(Known::FixedIntegersNatural);
    if let ValueKind::Global(id, spine, ..) = length.kind()
        && Some(*id) == nat
        && let [Elim::App(args)] = spine.as_ref()
        && let [_, count] = args.as_ref()
    {
        return count.clone();
    }
    length
}

/// Which of the shapes with no layout of `lang.md` 5 a type is. `T` is how
/// a value the shape names is held: the kernel's value while the lowering
/// walks, and its text in an error.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum NoLayout<T = String> {
    /// The type is stuck on an erased value, the one given here.
    StuckOnErased(T),
    /// A runtime field's type mentions a `Type` or a family that the same
    /// constructor or tuple binds.
    TypeInAField,
    /// The type holds a value of this type by value, in a runtime field not
    /// behind a `Pointer`, or holds this former again at a larger type: a value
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
    LengthRuns(T),
    /// The same array where `size_word` or `align_word` asks its number:
    /// that number is known only at runtime, the length times the size of
    /// an element (`lang.md` 4.2 and 5).
    SizeRuns(T),
    /// `Text` bare: it has no size of its own and is held behind a `Pointer`
    /// (`lang.md` 5).
    BareStr,
    /// The type takes `2^64` bytes or more, so no cell of it ends below
    /// `2^64` (`lang.md` 2.10 and 5).
    TooLarge,
}

impl<T> NoLayout<T> {
    /// The same shape, with the value it names made by `f`.
    pub fn map<U>(self, mut f: impl FnMut(T) -> U) -> NoLayout<U> {
        match self {
            NoLayout::StuckOnErased(on) => NoLayout::StuckOnErased(f(on)),
            NoLayout::LengthRuns(on) => NoLayout::LengthRuns(f(on)),
            NoLayout::SizeRuns(on) => NoLayout::SizeRuns(f(on)),
            NoLayout::TypeInAField => NoLayout::TypeInAField,
            NoLayout::HoldsItself(id) => NoLayout::HoldsItself(id),
            NoLayout::UnknownExtern(id) => NoLayout::UnknownExtern(id),
            NoLayout::NoSize => NoLayout::NoSize,
            NoLayout::BareStr => NoLayout::BareStr,
            NoLayout::TooLarge => NoLayout::TooLarge,
        }
    }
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
        let store = TermStore::new();
        let signature = Signature::new();
        let info = CheckInfo::default();
        let entries = Entries {
            main: Some(GlobalId::new(0)),
            ..Entries::default()
        };
        let checked = Checked::assumed(&signature);
        let result = lower_entries(
            &store,
            &signature,
            &checked,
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
