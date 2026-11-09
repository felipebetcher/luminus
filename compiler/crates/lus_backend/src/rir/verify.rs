//! The verifier of the runtime IR. It runs on every program before it is
//! emitted, and it reports every error it finds, never the first one only.
//!
//! The order is fixed: the variants, the layouts, the symbols, the constants,
//! `main` and the exports first, then the functions in order, each by its blocks in order, each block
//! by its parameters, its instructions in order, and how it ends.
//!
//! What each instruction wants of its operands. The type of the values an
//! instruction defines is `Program::op_result_types`, which this file only
//! reads:
//!
//! | op | its operands |
//! |---|---|
//! | `const`, `null`, `string`, `data`, `sizeof` | nothing; the id it names exists |
//! | `code` | a function the program has, and one with no `cycle`: a code address is always called with the plain convention |
//! | `const` of an integer type | an integer type, and no bit set above its width |
//! | `int` | an integer type, and two values of it |
//! | `checked` | an integer type, and two values of it; a variant of exactly two constructors, the first with one field of that type and the second with none |
//! | `compare` | an integer type, and two values of it; a variant with exactly two constructors, neither with fields |
//! | `convert` | two integer types, and a value of the first |
//! | `convert checked` | two integer types, and a value of the first; a variant of exactly two constructors, the first with one field of the second type and the second with none |
//! | `bitcast` | a float type and the integer type of its width, either way, and a value of the first |
//! | `sign` | a float type, and one value of it, or two for `copy_sign` |
//! | `ftest` | a float type, and a value of it; the same variant as `compare` |
//! | `fcompare` | a float type, and two values of it; the same variant as `compare` |
//! | `fptoint` | a float type and an integer type, and a value of the first |
//! | `inttofp` | an integer type and a float type, and a value of the first |
//! | `fpconvert` | two float types that differ, and a value of the first |
//! | `int` of a vector type | an op that is no division, no remainder and no `add`, `truncated_difference` or `mul` marked not to wrap, and two values of the type |
//! | `unary` of a vector type | a value of the type |
//! | `compare` of a vector type | two values of the type; the mask it gives is of the type too |
//! | `splat` | a value of the lane type |
//! | `extract` | a value of the vector type, and an `i64` lane |
//! | `insert` | a value of the vector type, an `i64` lane, and a value of the lane type |
//! | `select` | three values of the vector type: the mask, then what each lane picks |
//! | `reduce` | a value of the vector type |
//! | `equal` | two `ptr`; the same variant as `compare` |
//! | `make` | one value for each field of the constructor, of its type; the constructor of a niche that holds the address is not made from `null`, which reads back as the other one |
//! | `fieldaddr` | a `ptr` base, a `Struct` layout, a field it has |
//! | `elemaddr` | a `ptr` base, any layout, an `i64` index |
//! | `load` | a `ptr` |
//! | `store` | a `ptr`, and any value |
//! | `atomicload` | a `ptr`; an order of a read: `relaxed`, `acquire`, `seqcst` or `seqcell` |
//! | `atomicstore` | a `ptr` and an `i64`; an order of a write: `relaxed`, `release`, `seqcst` or `seqcell` |
//! | `atomicexchange` | a `ptr` and two `i64`; any order when the value is the one expected, an order of a read when it is not; the same variant as `compare` |
//! | `atomicadd`, `atomicsub`, `atomicor`, `atomicand` | a `ptr` and an `i64`; any order |
//! | `fence` | any order of C11 but `relaxed`: not `relaxed` or `seqcell` |
//! | `byteof` | an `i8` |
//! | `numberof`, `freeze` | a `byte` |
//! | `address`, `expose` | a `ptr` |
//! | `offset` | a `ptr` base, an `i64` |
//! | `fromexposed` | an `i64` |
//! | `threadcreate` | two `ptr`; a function the program has, with no `cycle`, that takes one `ptr` and gives nothing back |
//! | `threadjoin` | an `i64` |
//! | `slot` | a layout the program has |
//! | `alloca` | a layout the program has, an `i64` count |
//! | `call` | one argument for each parameter of the callee, of its type |
//! | `callcode` | a `code` callee, one argument for each of its `params`, of its type |
//! | `callsymbol` | one argument for each parameter of the symbol, of the kind its `CType` says, and of a symbol with `...` any number after them, each an `i32`, an `i64` or a `ptr`; a struct it gives back has no more leaves than a struct lists |
//! | `callsymbol` `into` | the same arguments; a symbol that gives back a struct or a variant with fields, and a `ptr` to write it at |
//!
//! Every `CArg` against every `CType`: a `Leaf` against a `Leaf` or a
//! `Signed` is a value of that type, against a `ConstPtr` a value of `ptr`,
//! against an `Integer` a value of `i64`, which the emitter truncates,
//! and against a `Struct` it is wrong; a `Struct` against a `Struct` names the
//! very layout of the parameter and holds exactly the leaves of that layout, in
//! order, and against a `Leaf` or an `Integer` it is wrong; a `Block` is a `ptr`,
//! against a `Struct` or a variant with fields that is no niche, and against
//! anything else it is wrong.
//!
//! And of how a block ends: a `jump` gives the block it goes to one argument
//! for each of its parameters; a `switch` is on a variant, names each
//! constructor at most once and only constructors that exist, and the block of
//! an arm takes the fields of that constructor; a `return` gives the results of
//! the function; a `tailcall` goes to a function with the same parameters and
//! results, in the same cycle, which is not `None`. Neither a `jump` nor an arm
//! of a `switch` goes to `b0`: the entry block of LLVM may have no predecessor.
//!
//! Of the declarations of a program: a variant has two constructors or more,
//! whether or not anything uses it, because one constructor is a record, which
//! is flattened before the RIR, and none has no value; a variant nests at most
//! `VARIANT_DEPTH_LIMIT` levels deep and, when a value of the program holds
//! it in registers, at most `VARIANT_SCALAR_LIMIT` scalars, the limits the
//! emitter enforces where it makes the slots of one, each reported at the
//! outermost variant, the depth before the count. A variant no value holds
//! is a layout of memory alone, as the one of a type held whole in memory
//! is (`lang.md` 5), and one with no tag is never held by a value; what a
//! constructor holds in memory, when it names it, holds its fields in order;
//! and no C
//! type of a
//! symbol holds a code address or a vector, straight, in the struct it names, or in a
//! field of a constructor of a variant it holds, however deep. A variant
//! crosses as its tag and the leaves of its largest constructor, so a `Code` in
//! any constructor reaches C just as a field of a struct does. A signed
//! integer of C is of an integer type. A symbol written with `...` has at
//! least one parameter before it, and its parameters and its result are
//! scalars (`lang.md` 5).
//! A function of the program is called with the plain convention
//! of the emitter, C calls what it is given with its own, and LLVM makes a call
//! under the wrong convention undefined, silently.
//!
//! An export names a function the program has, with no `cycle`, since C
//! reaches it through an entry that calls it with the plain convention. Its
//! C types are checked as a symbol's are, and their leaves, in order, are
//! the parameters and the results of the function. Its name is a name of C,
//! no other export has it, it is not `main` when the program has one, and
//! a symbol of that name has the very C types of the export: the export is
//! then the definition of what the program declares (`lang.md` 5).
//!
//! A constant in static data holds one value for each leaf of its layout, of
//! the type of that leaf: a word for an `i64`; a number that fits its width
//! for another integer; `null`, the address of a
//! string or of a constant for a `ptr`; the address of a function with no
//! cycle for a `code`; and for a variant one of its constructors with a value
//! for each of its fields, the address of a niche never `null`.
//!
//! An address of the stack is a word like any other, the address of a
//! `slot` and the address an `alloca` gives alike: it is returned, stored and
//! handed to a `tailcall`, and goes to any block. It outlives what it points
//! at, since an address may outlive its cell, and nothing loads or stores
//! through it then: the access to the cell died with its block, which is the
//! checker's to enforce and not this file's (`lang.md` 2.10, 4.2 and 5).
//!
//! A value is visible in the block that defines it, after its definition, and
//! in every block that block dominates. The dominators come from the iterative
//! algorithm of Cooper, Harvey and Kennedy over a reverse postorder; nothing
//! here recurses on the Rust stack. A block the entry does not reach is an
//! error of its own, and nothing inside it is checked further.

use std::collections::BTreeMap;
use std::fmt;

use super::{
    BlockId, CArg, CType, DataId, Datum, DeclaredId, End, FloatArith, FuncId, Function, IntOp, Lay,
    LayoutId, LeavesError, Op, Order, Program, SignOp, StringId, SymbolId, Ty, ValueId, VariantDef,
    VariantId, VectorTy,
};

/// How deep one variant may nest inside another: the one limit of nesting
/// ([`super::MOST_NESTING`]). The variant itself is level one, and the
/// emitter enforces the same limit.
pub const VARIANT_DEPTH_LIMIT: u32 = super::MOST_NESTING as u32;

/// How many scalars a variant may hold: its tag, every scalar field of every
/// constructor, and the scalars of every field that is a variant. It is an
/// upper bound of the slots the emitter makes, which enforces the same limit.
pub const VARIANT_SCALAR_LIMIT: u64 = 4096;

/// One error of a program in the runtime IR, and where it is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct RirError {
    /// The function it is in, when it is in one.
    pub function: Option<FuncId>,
    /// The block it is in, when it is in one.
    pub block: Option<BlockId>,
    /// The instruction of that block, counted from zero. `None` says the error
    /// is on the parameters of the block or on how it ends.
    pub inst: Option<u32>,
    /// What is wrong.
    pub kind: RirErrorKind,
}

/// What is wrong with a program in the runtime IR.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RirErrorKind {
    /// No function of the program has this id.
    UnknownFunction(FuncId),
    /// The function has no such block.
    UnknownBlock(BlockId),
    /// The function defines no such value.
    UnknownValue(ValueId),
    /// No variant of the program has this id.
    UnknownVariant(VariantId),
    /// The variant has no constructor of this number.
    UnknownCtor {
        /// The variant.
        variant: VariantId,
        /// The number that names no constructor of it.
        ctor: u32,
    },
    /// No layout of the program has this id.
    UnknownLayout(LayoutId),
    /// No symbol of the program has this id.
    UnknownSymbol(SymbolId),
    /// No string of the program has this id.
    UnknownString(StringId),
    /// No constant of the program has this id.
    UnknownData(DataId),
    /// No declared value of the program has this id.
    UnknownDeclared(DeclaredId),
    /// A constant does not hold one value for each leaf of its layout.
    DataLeaves {
        /// The constant.
        data: DataId,
        /// How many leaves its layout has.
        want: u64,
        /// How many values it holds.
        got: u64,
    },
    /// A value of a constant is not one of the type of its leaf.
    DataLeaf {
        /// The constant.
        data: DataId,
        /// Which of its values, counted from zero.
        leaf: u64,
        /// The type of the leaf it stands at, or of the field of the
        /// constructor it stands in.
        want: Ty,
    },
    /// The struct layout has no field of this number.
    UnknownField {
        /// The struct layout.
        layout: LayoutId,
        /// The number that names no field of it.
        field: u32,
    },
    /// A `jump` or an arm of a `switch` goes to the entry block.
    JumpToTheEntry,
    /// `code` names a function that has a cycle.
    CodeInACycle(FuncId),
    /// A C type of a symbol holds a code address, straight or inside a struct.
    CodeCrossesToC {
        /// The symbol that takes it or gives it back.
        symbol: SymbolId,
        /// Which of its C types holds it.
        place: CPlace,
    },
    /// A C type of a symbol holds a vector, straight or inside a struct.
    VectorCrossesToC {
        /// The symbol that takes it or gives it back.
        symbol: SymbolId,
        /// Which of its C types holds it.
        place: CPlace,
    },
    /// A symbol written with `...` with nothing before it, or a C type it
    /// may not take.
    VariadicShape {
        /// The symbol.
        symbol: SymbolId,
        /// Its C type that is wrong, or `None` when nothing stands before
        /// `...`.
        place: Option<CPlace>,
    },
    /// A C type of an export holds a code address, straight or inside a
    /// struct.
    CodeCrossesFromC {
        /// The export, counted from zero.
        export: u32,
        /// Which of its C types holds it.
        place: CPlace,
    },
    /// A C type of an export holds a vector, straight or inside a struct.
    VectorCrossesFromC {
        /// The export, counted from zero.
        export: u32,
        /// Which of its C types holds it.
        place: CPlace,
    },
    /// An export names a function that has a cycle.
    ExportInACycle {
        /// The export, counted from zero.
        export: u32,
    },
    /// The leaves of the C types of an export are not the parameters and the
    /// results of its function.
    ExportTypes {
        /// The export, counted from zero.
        export: u32,
    },
    /// The name of an export is no name of C, or is another export's, or is
    /// `main` in a program that has one, or is that of a symbol with other
    /// C types.
    ExportName {
        /// The export, counted from zero.
        export: u32,
    },
    /// The variant has fewer than two constructors.
    TooFewCtors(VariantId),
    /// The variant holds itself by value, straight or through another.
    VariantHoldsItself(VariantId),
    /// The variant nests deeper than `VARIANT_DEPTH_LIMIT`.
    VariantTooDeep(VariantId),
    /// The variant holds more scalars than `VARIANT_SCALAR_LIMIT`.
    VariantTooBig(VariantId),
    /// The variant has no tag, and a value of a function holds it in
    /// registers, where nothing tells its constructor.
    UntaggedInRegisters(VariantId),
    /// What a constructor holds in memory does not hold its fields, in
    /// order.
    CtorMemory {
        /// The variant.
        variant: VariantId,
        /// The constructor, by its number.
        ctor: u32,
    },
    /// A bounded integer whose bound is no range of its values: it is no
    /// integer, `lo` is past `hi`, or `hi` is past what its width holds.
    BadBound {
        /// What is bounded.
        ty: Ty,
        /// The lowest value of the bound.
        lo: u128,
        /// The highest value of the bound.
        hi: u128,
    },
    /// The struct layout holds itself, straight or through another.
    LayoutHoldsItself(LayoutId),
    /// The function has no block, so it has no entry.
    NoEntryBlock,
    /// A fact sits on a parameter that is no address.
    FactOnALeaf {
        /// Which parameter, counted from zero.
        param: u32,
        /// The type it has.
        ty: Ty,
    },
    /// A parameter that is no unsigned integer is said to be a power of two.
    PowerOfTwoOnANonInteger {
        /// Which parameter, counted from zero.
        param: u32,
        /// The type it has.
        ty: Ty,
    },
    /// `nonnull` sits on what a function gives back, and that is not one
    /// address.
    FactOnAResult,
    /// An `assume` states a fact its value cannot have: `noalias` or
    /// `readonly`, which only a parameter has, a fact of an address on a
    /// value that is none, or a power of two on one that is no integer.
    WrongAssume {
        /// The type of the value.
        ty: Ty,
    },
    /// The value is defined more than once in its function.
    ValueDefinedTwice(ValueId),
    /// The value is defined where this use does not see it.
    ValueOutOfScope {
        /// The value that is used.
        value: ValueId,
        /// The block that defines it.
        defined: BlockId,
    },
    /// The entry block does not reach this block.
    BlockNotReachable,
    /// The value does not have the type this place wants.
    WrongType {
        /// The value that is used.
        value: ValueId,
        /// What the place wants.
        want: Want,
        /// What the value is.
        got: Ty,
    },
    /// There are not as many values as there have to be.
    WrongCount {
        /// What is being counted.
        of: Count,
        /// How many there have to be.
        want: usize,
        /// How many there are.
        got: usize,
    },
    /// The argument does not have the C type the symbol takes.
    WrongCArg {
        /// Which parameter of the symbol, counted from zero.
        param: u32,
    },
    /// A comparison names a variant that is no decision.
    NotADecision(VariantId),
    /// An instruction on integers names a type that is no integer.
    NotAnInteger(Ty),
    /// An instruction on floats names a type that is no float.
    NotAFloat(Ty),
    /// An `fpconvert` from a float type to itself, which LLVM has no
    /// instruction for.
    ConvertToItself(Ty),
    /// An `int` of vectors names an op that does not act on lanes.
    NotOnVectors(IntOp),
    /// A `shuffle` whose mask does not fit its types: not one index for
    /// each lane of the result, an index past the lanes of both operands,
    /// or a result of another lane.
    ShuffleMask {
        /// The vector type of the operands.
        ty: VectorTy,
        /// The vector type of the result.
        out: VectorTy,
    },
    /// A change of the sign does not take its count of floats: one, and two
    /// for `copy_sign`.
    SignOperands(SignOp),
    /// An operation of arithmetic on floats does not take its count of
    /// floats: one for `sqrt`, three for `fma`, two for the others.
    ArithOperands(FloatArith),
    /// A `bitcast` is not between a float and the integer of its width.
    BitcastWidth {
        /// The type of the operand.
        from: Ty,
        /// The type of the result.
        to: Ty,
    },
    /// A constant of an integer type has a bit set above the width of the
    /// type.
    ConstTooWide {
        /// The integer type.
        ty: Ty,
        /// The bits written.
        bits: u64,
    },
    /// A vector constant does not have one value for each lane of its type.
    VectorLanes {
        /// The vector type.
        ty: VectorTy,
        /// How many values it has.
        got: u64,
    },
    /// A checked operation at an integer type names a variant that is no
    /// option of that type.
    NotAnOptionOf {
        /// The variant.
        variant: VariantId,
        /// The integer type its first constructor has to hold.
        ty: Ty,
    },
    /// An atomic instruction at an order it does not admit (`lang.md` 4.10).
    OrderNotAdmitted(Order),
    /// A thread is made to run a function that does not take one address and
    /// give nothing back.
    NotAThreadEntry(FuncId),
    /// A `switch` names one constructor twice.
    CtorTwice {
        /// The variant being taken apart.
        variant: VariantId,
        /// The constructor named twice.
        ctor: u32,
    },
    /// A `tailcall` goes to a function that gives back something else.
    TailCallResults,
    /// A `tailcall` and the function it is in are not in one cycle.
    TailCallCycle {
        /// The cycle of the function the `tailcall` is in.
        here: Option<u32>,
        /// The cycle of the function it goes to.
        there: Option<u32>,
    },
    /// The constructor of a niche variant that holds the address is made from
    /// `null`, which is the other constructor.
    NullInNiche(VariantId),
    /// A struct that crosses to C as its leaves holds more leaves than
    /// [`crate::rir::MOST_LEAVES`].
    TooManyLeaves(LayoutId),
    /// A call writes the result of the symbol at an address, and the symbol
    /// gives back nothing that crosses through memory.
    WrongCResult(SymbolId),
    /// `main` takes something or gives something back.
    MainIsNotEmpty {
        /// How many leaves it takes.
        params: usize,
        /// How many it gives back.
        results: usize,
    },
}

/// What a place wants of the value that is used there.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Want {
    /// This very type.
    Is(Ty),
    /// Any variant.
    SomeVariant,
}

/// Which C type of a symbol an error is about.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CPlace {
    /// One parameter, counted from zero.
    Param(u32),
    /// What the symbol gives back.
    Result,
}

/// What a count is a count of.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Count {
    /// The values an instruction defines.
    Results,
    /// The arguments of a call.
    Arguments,
    /// The arguments a jump or a switch arm gives a block.
    BlockArguments,
    /// The values a `return` gives back.
    ReturnValues,
    /// The fields of a constructor.
    CtorFields,
    /// The leaves of a struct that crosses to C.
    StructLeaves,
    /// The facts on the parameters of a function.
    ParamFacts,
}

/// Checks a whole program. Every error comes back, in the order of the
/// functions, their blocks and their instructions.
pub fn verify(program: &Program) -> Result<(), Vec<RirError>> {
    let mut errors = Vec::new();
    check_variants(program, &mut errors);
    check_layouts(program, &mut errors);
    check_symbols(program, &mut errors);
    check_data(program, &mut errors);
    check_main(program, &mut errors);
    check_exports(program, &mut errors);
    for (index, function) in program.functions.iter().enumerate() {
        let id = FuncId::new(as_index(index));
        check_function(program, id, function, &mut errors);
    }
    match errors.is_empty() {
        true => Ok(()),
        false => Err(errors),
    }
}

// ---- where an error is ----------------------------------------------------

/// Where an error is, before it becomes one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Place {
    function: Option<FuncId>,
    block: Option<BlockId>,
    inst: Option<u32>,
}

impl Place {
    /// A place that is the program itself.
    fn program() -> Self {
        Place {
            function: None,
            block: None,
            inst: None,
        }
    }

    /// A place that is one function, outside any block.
    fn function(id: FuncId) -> Self {
        Place {
            function: Some(id),
            block: None,
            inst: None,
        }
    }
}

/// Keeps one error at a place.
fn report(errors: &mut Vec<RirError>, at: Place, kind: RirErrorKind) {
    errors.push(RirError {
        function: at.function,
        block: at.block,
        inst: at.inst,
        kind,
    });
}

/// Reports a type that names a variant the program does not have.
fn check_ty(program: &Program, ty: Ty, at: Place, errors: &mut Vec<RirError>) {
    if let Ty::Variant(id) = ty
        && program.variant(id).is_none()
    {
        report(errors, at, RirErrorKind::UnknownVariant(id));
    }
}

/// Says that what a place in memory holds is a type or a struct the program
/// has.
fn check_lay(program: &Program, lay: &Lay, at: Place, errors: &mut Vec<RirError>) {
    match lay.innermost().0 {
        Lay::Leaf(ty) => check_ty(program, *ty, at, errors),
        Lay::Bounded { of, lo, hi } => {
            let top = of.bits().map(|bits| u128::MAX >> (128 - bits));
            if top.is_none_or(|top| lo > hi || *hi > top) {
                let (ty, lo, hi) = (*of, *lo, *hi);
                report(errors, at, RirErrorKind::BadBound { ty, lo, hi });
            }
        }
        Lay::Struct(id) => {
            if program.layout(*id).is_none() {
                report(errors, at, RirErrorKind::UnknownLayout(*id));
            }
        }
        Lay::Array { .. } | Lay::Unaligned(_) => {}
    }
}

// ---- the declarations of a program ----------------------------------------

/// The variants: two constructors or more, known field types, and none that
/// holds itself.
fn check_variants(program: &Program, errors: &mut Vec<RirError>) {
    let edges = variant_edges(program);
    let cycles = on_a_cycle(&edges);
    let sizes = variant_sizes(program, &edges);
    let held = in_registers(program, &edges);
    let counts = program.leaf_counts();
    let at = Place::program();
    for (index, def) in program.variants.iter().enumerate() {
        let id = VariantId::new(as_index(index));
        if def.ctors.len() < 2 {
            report(errors, at, RirErrorKind::TooFewCtors(id));
        }
        for (number, ctor) in def.ctors.iter().enumerate() {
            for &field in &ctor.fields {
                check_ty(program, field, at, errors);
            }
            for lay in ctor.memory.iter().flatten() {
                check_lay(program, lay, at, errors);
            }
            if ctor.memory.is_some() && !program.ctor_memory_fits(&counts, ctor) {
                let ctor = as_index(number);
                report(errors, at, RirErrorKind::CtorMemory { variant: id, ctor });
            }
        }
        if cycles.get(index).copied().unwrap_or(false) {
            report(errors, at, RirErrorKind::VariantHoldsItself(id));
        }
        // A variant that holds itself, or holds one that does, has no depth and
        // no count. It is reported above, or the one it holds is.
        let Some(size) = sizes.get(index).copied().flatten() else {
            continue;
        };
        if size.depth > VARIANT_DEPTH_LIMIT {
            report(errors, at, RirErrorKind::VariantTooDeep(id));
        }
        if size.scalars > VARIANT_SCALAR_LIMIT && held.get(index).copied().unwrap_or(true) {
            report(errors, at, RirErrorKind::VariantTooBig(id));
        }
    }
    // Apart from the sizes, so that one that holds itself is told too.
    for (index, def) in program.variants.iter().enumerate() {
        if def.untagged && held.get(index).copied().unwrap_or(false) {
            let id = VariantId::new(as_index(index));
            report(errors, at, RirErrorKind::UntaggedInRegisters(id));
        }
    }
}

/// How deep one variant nests inside another, and how many scalars it holds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Size {
    /// The variant itself is level one.
    depth: u32,
    /// Its tag, every scalar field of every constructor, and the scalars of
    /// every field that is a variant. It saturates.
    scalars: u64,
}

/// The depth and the scalars of each variant, or `None` for one that holds
/// itself or holds one that does. The walk keeps its own stack and reads each
/// variant once, so it is linear in the fields of the program.
/// Which variants a value of the program holds in registers: the type of a
/// value of a function, or a variant such a one holds by value.
fn in_registers(program: &Program, edges: &[Vec<usize>]) -> Vec<bool> {
    let mut held = vec![false; program.variants.len()];
    let mut todo: Vec<usize> = Vec::new();
    for function in &program.functions {
        for ty in program.value_types(function).values() {
            if let Ty::Variant(id) = ty {
                todo.push(id.index() as usize);
            }
        }
    }
    while let Some(index) = todo.pop() {
        match held.get_mut(index) {
            Some(slot) if !*slot => *slot = true,
            _ => continue,
        }
        if let Some(inner) = edges.get(index) {
            todo.extend(inner.iter().copied());
        }
    }
    held
}

fn variant_sizes(program: &Program, edges: &[Vec<usize>]) -> Vec<Option<Size>> {
    let count = edges.len();
    let own = own_scalars(program);
    let mut sizes: Vec<Option<Size>> = vec![None; count];
    let mut done = vec![false; count];
    let mut waiting = vec![false; count];
    for start in 0..count {
        if done.get(start).copied().unwrap_or(true) {
            continue;
        }
        let mut stack: Vec<(usize, usize)> = vec![(start, 0)];
        if let Some(mark) = waiting.get_mut(start) {
            *mark = true;
        }
        while let Some(&(node, index)) = stack.last() {
            match edges.get(node).and_then(|held| held.get(index)) {
                Some(&next) => {
                    if let Some(top) = stack.last_mut() {
                        top.1 = index + 1;
                    }
                    // A variant already on the walk holds itself through this
                    // one. It stays without a size, and so does this one.
                    if !done.get(next).copied().unwrap_or(true)
                        && !waiting.get(next).copied().unwrap_or(true)
                    {
                        if let Some(mark) = waiting.get_mut(next) {
                            *mark = true;
                        }
                        stack.push((next, 0));
                    }
                }
                None => {
                    let size = fold_size(node, edges, &own, &done, &sizes);
                    if let Some(slot) = sizes.get_mut(node) {
                        *slot = size;
                    }
                    if let Some(mark) = done.get_mut(node) {
                        *mark = true;
                    }
                    if let Some(mark) = waiting.get_mut(node) {
                        *mark = false;
                    }
                    stack.pop();
                }
            }
        }
    }
    sizes
}

/// The size of one variant from the sizes of the variants it holds. A variant
/// that has none, or one without a size of its own, gives `None`.
fn fold_size(
    node: usize,
    edges: &[Vec<usize>],
    own: &[u64],
    done: &[bool],
    sizes: &[Option<Size>],
) -> Option<Size> {
    let mut size = Size {
        depth: 1,
        // The tag, plus the scalar fields of every constructor.
        scalars: 1u64.saturating_add(own.get(node).copied().unwrap_or(0)),
    };
    for &held in edges.get(node).map(Vec::as_slice).unwrap_or(&[]) {
        if !done.get(held).copied().unwrap_or(false) {
            return None;
        }
        let below = sizes.get(held).copied().flatten()?;
        size.depth = size.depth.max(below.depth.saturating_add(1));
        size.scalars = size.scalars.saturating_add(below.scalars);
    }
    Some(size)
}

/// How many scalar fields each variant holds over all its constructors. A
/// field that is a variant is not one: its own scalars are counted instead.
fn own_scalars(program: &Program) -> Vec<u64> {
    program
        .variants
        .iter()
        .map(|def| {
            let mut scalars = 0u64;
            for ctor in &def.ctors {
                for field in &ctor.fields {
                    if !matches!(field, Ty::Variant(_)) {
                        scalars = scalars.saturating_add(1);
                    }
                }
            }
            scalars
        })
        .collect()
}

/// The layouts: known fields, and none that holds itself.
fn check_layouts(program: &Program, errors: &mut Vec<RirError>) {
    let cycles = on_a_cycle(&layout_edges(program));
    let at = Place::program();
    for (index, layout) in program.layouts.iter().enumerate() {
        let id = LayoutId::new(as_index(index));
        for field in &layout.fields {
            check_lay(program, field, at, errors);
        }
        if cycles.get(index).copied().unwrap_or(false) {
            report(errors, at, RirErrorKind::LayoutHoldsItself(id));
        }
    }
}

/// The symbols: every C type they name is there.
fn check_symbols(program: &Program, errors: &mut Vec<RirError>) {
    for (index, symbol) in program.symbols.iter().enumerate() {
        let id = SymbolId::new(as_index(index));
        for (number, ctype) in symbol.params.iter().enumerate() {
            let place = CPlace::Param(as_index(number));
            check_ctype(program, id, *ctype, place, errors);
        }
        if let Some(result) = symbol.result {
            check_ctype(program, id, result, CPlace::Result, errors);
        }
        if symbol.variadic {
            check_variadic(program, id, symbol, errors);
        }
    }
}

/// A symbol written with `...`: at least one parameter before it, and its
/// parameters and its result scalars.
fn check_variadic(
    program: &Program,
    id: SymbolId,
    symbol: &crate::rir::Symbol,
    errors: &mut Vec<RirError>,
) {
    let wrong = |place| RirErrorKind::VariadicShape { symbol: id, place };
    if symbol.params.is_empty() {
        report(errors, Place::program(), wrong(None));
    }
    for (number, ctype) in symbol.params.iter().enumerate() {
        if !crate::rir::is_c_scalar(program, *ctype) {
            let place = Some(CPlace::Param(as_index(number)));
            report(errors, Place::program(), wrong(place));
        }
    }
    if let Some(result) = symbol.result
        && !crate::rir::is_c_scalar(program, result)
    {
        report(errors, Place::program(), wrong(Some(CPlace::Result)));
    }
}

/// The constants: a layout the program has, and one value for each of its
/// leaves, of the type of the leaf.
fn check_data(program: &Program, errors: &mut Vec<RirError>) {
    let at = Place::program();
    let counts = program.leaf_counts();
    for (index, def) in program.data.iter().enumerate() {
        let data = DataId::new(as_index(index));
        check_lay(program, &def.lay, at, errors);
        // A layout with no count holds itself or names a struct the program
        // does not have, and is reported where it is declared or above.
        let Some(want) = program.leaf_count(&counts, &def.lay) else {
            continue;
        };
        let got = def.leaves.len() as u64;
        if want != got {
            report(errors, at, RirErrorKind::DataLeaves { data, want, got });
            continue;
        }
        let Some(types) = program.first_leaves(&counts, &def.lay, def.leaves.len()) else {
            continue;
        };
        for (leaf, (datum, ty)) in def.leaves.iter().zip(types).enumerate() {
            check_datum(program, data, leaf as u64, datum, ty, errors);
        }
    }
}

/// One value of a constant against the type of its leaf. A variant holds
/// values in turn; the walk keeps its own stack.
fn check_datum(
    program: &Program,
    data: DataId,
    leaf: u64,
    datum: &Datum,
    ty: Ty,
    errors: &mut Vec<RirError>,
) {
    let at = Place::program();
    let mut todo = vec![(datum, ty)];
    while let Some((datum, want)) = todo.pop() {
        let wrong = RirErrorKind::DataLeaf { data, leaf, want };
        match datum {
            Datum::I64(_) => {
                if want != Ty::I64 {
                    report(errors, at, wrong);
                }
            }
            Datum::Int { ty, bits } => {
                if !ty.is_integer() {
                    report(errors, at, RirErrorKind::NotAnInteger(*ty));
                } else if want != *ty {
                    report(errors, at, wrong);
                } else if !fits_width(*ty, *bits) {
                    let (ty, bits) = (*ty, *bits);
                    report(errors, at, RirErrorKind::ConstTooWide { ty, bits });
                }
            }
            Datum::Vector { ty, lanes } => {
                if want != Ty::Vector(*ty) {
                    report(errors, at, wrong);
                } else {
                    check_lanes(*ty, lanes, at, errors);
                }
            }
            Datum::Null => {
                if want != Ty::Ptr {
                    report(errors, at, wrong);
                }
            }
            Datum::String(id) => {
                if program.string(*id).is_none() {
                    report(errors, at, RirErrorKind::UnknownString(*id));
                } else if want != Ty::Ptr {
                    report(errors, at, wrong);
                }
            }
            Datum::Data(id) => {
                if program.data(*id).is_none() {
                    report(errors, at, RirErrorKind::UnknownData(*id));
                } else if want != Ty::Ptr {
                    report(errors, at, wrong);
                }
            }
            Datum::Code(id) => match program.function(*id) {
                None => report(errors, at, RirErrorKind::UnknownFunction(*id)),
                Some(func) => {
                    // As for `code`: the address is called with the plain
                    // convention.
                    if func.cycle.is_some() {
                        report(errors, at, RirErrorKind::CodeInACycle(*id));
                    }
                    if want != Ty::Code {
                        report(errors, at, wrong);
                    }
                }
            },
            Datum::Declared(id) => {
                if program.declared(*id).is_none() {
                    report(errors, at, RirErrorKind::UnknownDeclared(*id));
                } else if want != Ty::Ptr {
                    report(errors, at, wrong);
                }
            }
            Datum::Field { .. } | Datum::Elem { .. } => {
                if want != Ty::Ptr {
                    report(errors, at, wrong);
                }
                // Each step inwards names a struct and a field it has, or
                // what an element holds, and the walk ends at a symbol.
                let mut inner = datum;
                loop {
                    inner = match inner {
                        Datum::Field { base, of, field } => {
                            match program.layout(*of) {
                                None => report(errors, at, RirErrorKind::UnknownLayout(*of)),
                                Some(def) if *field as usize >= def.fields.len() => {
                                    let (layout, field) = (*of, *field);
                                    report(
                                        errors,
                                        at,
                                        RirErrorKind::UnknownField { layout, field },
                                    );
                                }
                                Some(_) => {}
                            }
                            base
                        }
                        Datum::Elem { base, of, .. } => {
                            check_lay(program, of, at, errors);
                            base
                        }
                        Datum::Data(id) => {
                            if program.data(*id).is_none() {
                                report(errors, at, RirErrorKind::UnknownData(*id));
                            }
                            break;
                        }
                        Datum::Declared(id) => {
                            if program.declared(*id).is_none() {
                                report(errors, at, RirErrorKind::UnknownDeclared(*id));
                            }
                            break;
                        }
                        _ => {
                            report(errors, at, wrong);
                            break;
                        }
                    };
                }
            }
            Datum::Make {
                variant,
                ctor,
                fields,
            } => {
                let Some(def) = program.variant(*variant) else {
                    report(errors, at, RirErrorKind::UnknownVariant(*variant));
                    continue;
                };
                let Some(ctor_def) = def.ctor(*ctor) else {
                    report(
                        errors,
                        at,
                        RirErrorKind::UnknownCtor {
                            variant: *variant,
                            ctor: *ctor,
                        },
                    );
                    continue;
                };
                if want != Ty::Variant(*variant) {
                    report(errors, at, wrong);
                }
                if fields.len() != ctor_def.fields.len() {
                    report(
                        errors,
                        at,
                        RirErrorKind::WrongCount {
                            of: Count::CtorFields,
                            want: ctor_def.fields.len(),
                            got: fields.len(),
                        },
                    );
                    continue;
                }
                if def.niche() == Some(*ctor) && matches!(fields.first(), Some(Datum::Null)) {
                    report(errors, at, RirErrorKind::NullInNiche(*variant));
                }
                todo.extend(fields.iter().zip(ctor_def.fields.iter().copied()));
            }
        }
    }
}

/// One C type of a symbol: what it names is there, and no code address crosses
/// to C.
fn check_ctype(
    program: &Program,
    symbol: SymbolId,
    ctype: CType,
    place: CPlace,
    errors: &mut Vec<RirError>,
) {
    check_ctype_names(program, ctype, errors);
    if holds(program, ctype, |ty| ty == Ty::Code) {
        let at = Place::program();
        report(errors, at, RirErrorKind::CodeCrossesToC { symbol, place });
    }
    if holds_vector(program, ctype) {
        let at = Place::program();
        report(errors, at, RirErrorKind::VectorCrossesToC { symbol, place });
    }
}

/// What a C type names is there. A struct of a symbol may hold any number
/// of leaves: past what a struct lists, it crosses from a block and comes
/// back into one.
fn check_ctype_names(program: &Program, ctype: CType, errors: &mut Vec<RirError>) {
    let at = Place::program();
    match ctype {
        CType::Int | CType::ConstPtr => {}
        CType::Signed(ty) => {
            check_integer(ty, at, errors);
        }
        CType::Leaf(ty) => check_ty(program, ty, at, errors),
        CType::Struct(id) => {
            if program.layout(id).is_none() {
                report(errors, at, RirErrorKind::UnknownLayout(id));
            }
        }
    }
}

/// A C type of an export: what it names is there, and a struct it names is
/// not past what crosses, unless it crosses through a block: C hands an
/// export the leaves of any other.
fn check_export_ctype(program: &Program, ctype: CType, block: bool, errors: &mut Vec<RirError>) {
    check_ctype_names(program, ctype, errors);
    if let CType::Struct(id) = ctype
        && !block
        && let Err(LeavesError::TooMany(_)) = program.layout_leaves(id)
    {
        report(errors, Place::program(), RirErrorKind::TooManyLeaves(id));
    }
}

/// The exports: a function with no cycle, C types whose leaves are what the
/// function takes and gives back, and a name C has for it alone. A C type
/// that crosses through a block is one `ptr` the function takes, and only
/// one that crosses through memory does.
fn check_exports(program: &Program, errors: &mut Vec<RirError>) {
    let at = Place::program();
    for (index, export) in program.exports.iter().enumerate() {
        let number = as_index(index);
        let block = |param: usize| export.at.get(param).copied().unwrap_or(false);
        for (param, ctype) in export.params.iter().enumerate() {
            check_export_ctype(program, *ctype, block(param), errors);
            if holds(program, *ctype, |ty| ty == Ty::Code) {
                let place = CPlace::Param(as_index(param));
                let kind = RirErrorKind::CodeCrossesFromC {
                    export: number,
                    place,
                };
                report(errors, at, kind);
            }
            if holds_vector(program, *ctype) {
                let place = CPlace::Param(as_index(param));
                let kind = RirErrorKind::VectorCrossesFromC {
                    export: number,
                    place,
                };
                report(errors, at, kind);
            }
        }
        if let Some(result) = export.result {
            check_export_ctype(program, result, export.into, errors);
            if holds(program, result, |ty| ty == Ty::Code) {
                let kind = RirErrorKind::CodeCrossesFromC {
                    export: number,
                    place: CPlace::Result,
                };
                report(errors, at, kind);
            }
            if holds_vector(program, result) {
                let kind = RirErrorKind::VectorCrossesFromC {
                    export: number,
                    place: CPlace::Result,
                };
                report(errors, at, kind);
            }
        }
        let earlier = program.exports.get(..index).unwrap_or(&[]);
        let taken = earlier.iter().any(|other| other.name == export.name)
            || (program.main.is_some() && export.name == "main")
            || program.symbols.iter().any(|symbol| {
                symbol.name == export.name
                    && (symbol.params != export.params || symbol.result != export.result)
            });
        if taken || !super::build::is_name(&export.name) {
            report(errors, at, RirErrorKind::ExportName { export: number });
        }
        let Some(function) = program.function(export.func) else {
            report(errors, at, RirErrorKind::UnknownFunction(export.func));
            continue;
        };
        if function.cycle.is_some() {
            report(errors, at, RirErrorKind::ExportInACycle { export: number });
        }
        // What the function takes and gives back, read off the C types:
        // `None` where a block is marked on what crosses through no memory.
        let crossing = |ctype: CType, block: bool| -> Option<Vec<Ty>> {
            match block {
                true => in_memory(program, ctype).then(|| vec![Ty::Ptr]),
                false => program.ctype_leaves(ctype),
            }
        };
        let mut takes: Vec<Option<Vec<Ty>>> = export
            .params
            .iter()
            .enumerate()
            .map(|(param, ctype)| crossing(*ctype, block(param)))
            .collect();
        let gives = match (export.result, export.into) {
            (Some(result), true) => {
                takes.push(crossing(result, true));
                Some(Vec::new())
            }
            (Some(result), false) => crossing(result, false),
            // `into` with no result.
            (None, true) => None,
            (None, false) => Some(Vec::new()),
        };
        let takes: Option<Vec<Ty>> = takes
            .into_iter()
            .collect::<Option<Vec<Vec<Ty>>>>()
            .map(|parts| parts.concat());
        let own: Vec<Ty> = function.params().iter().map(|(_, ty)| *ty).collect();
        let same = export.at.len() == export.params.len()
            && takes == Some(own)
            && gives.as_ref() == Some(&function.results);
        if !same {
            report(errors, at, RirErrorKind::ExportTypes { export: number });
        }
    }
}

/// True when a C type holds a code address, as its own leaf, in a struct it
/// names or in a variant it holds, however deep.
pub(crate) fn holds_code(program: &Program, ctype: CType) -> bool {
    holds(program, ctype, |ty| ty == Ty::Code)
}

/// True when a C type holds a vector, as its own leaf, in a struct it names
/// or in a variant it holds, however deep.
pub(crate) fn holds_vector(program: &Program, ctype: CType) -> bool {
    holds(program, ctype, |ty| ty.vector().is_some())
}

/// True when a C type may cross: it holds no code address and no vector,
/// and a struct it names has no more leaves than cross. A float crosses in
/// the registers the C ABI of the target gives it (`crate::abi`).
pub(crate) fn crosses(program: &Program, ctype: CType) -> bool {
    if let CType::Struct(id) = ctype
        && program.layout_leaves(id).is_err()
    {
        return false;
    }
    !holds_code(program, ctype) && !holds_vector(program, ctype)
}

/// One thing the walk for a code address still has to look into.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Held {
    /// One leaf: a scalar, or a variant to be taken apart.
    Leaf(Ty),
    /// One struct, to be taken apart field by field.
    Struct(LayoutId),
}

/// True when a C type holds a scalar that `is` what is looked for: as its
/// own leaf, as a leaf of the struct it names, or in a field of a constructor
/// of a variant it holds, however deep. A variant crosses as its tag and the
/// leaves of its largest constructor (lang.md 5), so a `Code` in any
/// constructor reaches C.
fn holds(program: &Program, ctype: CType, is: fn(Ty) -> bool) -> bool {
    let mut stack = match ctype {
        CType::Int | CType::ConstPtr | CType::Signed(_) => return false,
        CType::Leaf(ty) => vec![Held::Leaf(ty)],
        CType::Struct(id) => vec![Held::Struct(id)],
    };
    // Each variant and each struct is taken apart once, so one that holds
    // itself cannot make the walk loop, and one that is shared is walked once.
    // Holding itself is an error of its own, reported elsewhere.
    let mut variants = vec![false; program.variants.len()];
    let mut layouts = vec![false; program.layouts.len()];
    while let Some(held) = stack.pop() {
        match held {
            Held::Leaf(Ty::Variant(id)) => {
                // An id the program does not have is out of the vector, and it
                // is reported where it is named.
                if seen(&mut variants, id.index()) {
                    continue;
                }
                let Some(def) = program.variant(id) else {
                    continue;
                };
                for ctor in &def.ctors {
                    for &field in &ctor.fields {
                        stack.push(Held::Leaf(field));
                    }
                }
            }
            Held::Leaf(ty) => {
                if is(ty) {
                    return true;
                }
            }
            Held::Struct(id) => {
                if seen(&mut layouts, id.index()) {
                    continue;
                }
                let Some(def) = program.layout(id) else {
                    continue;
                };
                for field in &def.fields {
                    // An array holds what its element holds.
                    match field.innermost().0 {
                        Lay::Leaf(ty) | Lay::Bounded { of: ty, .. } => {
                            stack.push(Held::Leaf(*ty));
                        }
                        Lay::Struct(id) => stack.push(Held::Struct(*id)),
                        Lay::Array { .. } | Lay::Unaligned(_) => {}
                    }
                }
            }
        }
    }
    false
}

/// Marks one index and says whether the walk had it already. An index the
/// vector does not hold counts as seen, so the walk leaves it alone.
fn seen(marks: &mut [bool], index: u32) -> bool {
    match marks.get_mut(index as usize) {
        None => true,
        Some(mark) => std::mem::replace(mark, true),
    }
}

/// `main`, when there is one, exists, takes nothing and returns nothing.
fn check_main(program: &Program, errors: &mut Vec<RirError>) {
    let Some(main) = program.main else {
        return;
    };
    let Some(function) = program.function(main) else {
        report(
            errors,
            Place::program(),
            RirErrorKind::UnknownFunction(main),
        );
        return;
    };
    let params = function.params().len();
    let results = function.results.len();
    if params != 0 || results != 0 {
        report(
            errors,
            Place::function(main),
            RirErrorKind::MainIsNotEmpty { params, results },
        );
    }
}

/// The edges of "holds by value" between the variants of a program.
fn variant_edges(program: &Program) -> Vec<Vec<usize>> {
    program
        .variants
        .iter()
        .map(|def| {
            let mut held = Vec::new();
            for ctor in &def.ctors {
                for field in &ctor.fields {
                    if let Ty::Variant(id) = field {
                        let index = id.index() as usize;
                        if index < program.variants.len() {
                            held.push(index);
                        }
                    }
                }
            }
            held
        })
        .collect()
}

/// The edges of "holds by value" between the layouts of a program. A leaf
/// holds nothing: a variant inside it is a value of its own.
fn layout_edges(program: &Program) -> Vec<Vec<usize>> {
    program
        .layouts
        .iter()
        .map(|layout| {
            layout
                .fields
                .iter()
                .filter_map(|field| match field.innermost().0 {
                    Lay::Struct(id) => Some(id.index() as usize),
                    Lay::Leaf(_) | Lay::Bounded { .. } | Lay::Array { .. } | Lay::Unaligned(_) => {
                        None
                    }
                })
                .filter(|index| *index < program.layouts.len())
                .collect()
        })
        .collect()
}

/// Which nodes of a graph sit on a cycle, by the two walks of Kosaraju. A node
/// is on one when its strongly connected component has more than one node, or
/// when it holds itself straight. Neither walk uses the Rust stack.
fn on_a_cycle(edges: &[Vec<usize>]) -> Vec<bool> {
    let count = edges.len();
    let mut order: Vec<usize> = Vec::with_capacity(count);
    let mut seen = vec![false; count];
    for start in 0..count {
        if seen.get(start).copied().unwrap_or(true) {
            continue;
        }
        if let Some(slot) = seen.get_mut(start) {
            *slot = true;
        }
        let mut stack: Vec<(usize, usize)> = vec![(start, 0)];
        while let Some(&(node, index)) = stack.last() {
            match edges.get(node).and_then(|list| list.get(index)) {
                Some(&next) => {
                    if let Some(top) = stack.last_mut() {
                        top.1 = index + 1;
                    }
                    if !seen.get(next).copied().unwrap_or(true) {
                        if let Some(slot) = seen.get_mut(next) {
                            *slot = true;
                        }
                        stack.push((next, 0));
                    }
                }
                None => {
                    order.push(node);
                    stack.pop();
                }
            }
        }
    }
    let mut back: Vec<Vec<usize>> = vec![Vec::new(); count];
    for (node, list) in edges.iter().enumerate() {
        for &next in list {
            if let Some(slot) = back.get_mut(next) {
                slot.push(node);
            }
        }
    }
    // The second walk, over the reversed graph in the reverse order of the
    // first, gives one component for each tree it grows.
    let mut component: Vec<Option<usize>> = vec![None; count];
    let mut sizes: Vec<usize> = Vec::new();
    for &root in order.iter().rev() {
        if component.get(root).copied().flatten().is_some() {
            continue;
        }
        let number = sizes.len();
        sizes.push(0);
        let mut stack = vec![root];
        while let Some(node) = stack.pop() {
            if component.get(node).copied().flatten().is_some() {
                continue;
            }
            if let Some(slot) = component.get_mut(node) {
                *slot = Some(number);
            }
            if let Some(size) = sizes.get_mut(number) {
                *size += 1;
            }
            for &previous in back.get(node).map(Vec::as_slice).unwrap_or(&[]) {
                if component.get(previous).copied().flatten().is_none() {
                    stack.push(previous);
                }
            }
        }
    }
    (0..count)
        .map(|node| {
            let big = component
                .get(node)
                .copied()
                .flatten()
                .and_then(|number| sizes.get(number))
                .is_some_and(|size| *size > 1);
            let itself = edges.get(node).is_some_and(|list| list.contains(&node));
            big || itself
        })
        .collect()
}

// ---- one function ---------------------------------------------------------

/// Where one value is defined: its block, when in the block, and which of the
/// values defined there it is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Def {
    block: usize,
    /// Zero for a parameter of the block, and the number of the instruction
    /// plus one for a value an instruction defines.
    order: usize,
    /// Which value of that parameter list or result list it is.
    slot: usize,
}

/// Where a use is: the block, how far down it, and which instruction to name.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Site {
    block: usize,
    order: usize,
    inst: Option<u32>,
}

/// What one function is checked against.
struct Body<'a> {
    program: &'a Program,
    function: &'a Function,
    id: FuncId,
    types: BTreeMap<u32, Ty>,
    defs: BTreeMap<u32, Def>,
    dom: Dominators,
}

impl Body<'_> {
    /// The place an error at a site goes.
    fn place(&self, site: Site) -> Place {
        Place {
            function: Some(self.id),
            block: Some(BlockId::new(as_index(site.block))),
            inst: site.inst,
        }
    }

    /// Reads one value: it is defined, this use sees it, and it has the type
    /// the place wants. The type comes back when it is known.
    fn read(
        &self,
        value: ValueId,
        want: Option<Want>,
        site: Site,
        errors: &mut Vec<RirError>,
    ) -> Option<Ty> {
        let at = self.place(site);
        let Some(def) = self.defs.get(&value.index()) else {
            report(errors, at, RirErrorKind::UnknownValue(value));
            return None;
        };
        if !self.visible(*def, site) {
            report(
                errors,
                at,
                RirErrorKind::ValueOutOfScope {
                    value,
                    defined: BlockId::new(as_index(def.block)),
                },
            );
        }
        let ty = self.types.get(&value.index()).copied()?;
        if let Some(want) = want
            && !fits(want, ty)
        {
            report(
                errors,
                at,
                RirErrorKind::WrongType {
                    value,
                    want,
                    got: ty,
                },
            );
        }
        Some(ty)
    }

    /// True when a use at a site sees a value defined at a place: in its own
    /// block after the definition, or in a block the definition dominates.
    fn visible(&self, def: Def, site: Site) -> bool {
        if def.block == site.block {
            return def.order < site.order;
        }
        self.dom.dominates(def.block, site.block)
    }

    /// Reads a list of values against a list of types, and reports a list of
    /// another length.
    fn read_all(
        &self,
        values: &[ValueId],
        types: &[Ty],
        of: Count,
        site: Site,
        errors: &mut Vec<RirError>,
    ) {
        if values.len() != types.len() {
            report(
                errors,
                self.place(site),
                RirErrorKind::WrongCount {
                    of,
                    want: types.len(),
                    got: values.len(),
                },
            );
        }
        for (value, ty) in values.iter().zip(types) {
            self.read(*value, Some(Want::Is(*ty)), site, errors);
        }
    }

    /// True when a value is the one a `null` instruction defines.
    fn made_by_null(&self, value: ValueId) -> bool {
        let Some(def) = self.defs.get(&value.index()) else {
            return false;
        };
        let Some(number) = def.order.checked_sub(1) else {
            return false;
        };
        self.function
            .blocks
            .get(def.block)
            .and_then(|block| block.insts.get(number))
            .is_some_and(|inst| inst.op == Op::ConstNull)
    }

    /// The variant of an id, with an error when the program has none.
    fn variant(
        &self,
        id: VariantId,
        site: Site,
        errors: &mut Vec<RirError>,
    ) -> Option<&VariantDef> {
        match self.program.variant(id) {
            Some(def) => Some(def),
            None => {
                report(errors, self.place(site), RirErrorKind::UnknownVariant(id));
                None
            }
        }
    }
}

/// Checks one function: its facts, its results, and each of its blocks.
fn check_function(program: &Program, id: FuncId, function: &Function, errors: &mut Vec<RirError>) {
    let at = Place::function(id);
    for &ty in &function.results {
        check_ty(program, ty, at, errors);
    }
    check_facts(function, at, errors);
    if function.blocks.is_empty() {
        report(errors, at, RirErrorKind::NoEntryBlock);
        return;
    }
    // The entry block's parameters are the function's: the RIR keeps one list,
    // so there is nothing to compare here.
    let body = Body {
        program,
        function,
        id,
        types: program.value_types(function),
        defs: definitions(function),
        dom: Dominators::of(&successors(function)),
    };
    for index in 0..function.blocks.len() {
        if !body.dom.reaches(index) {
            report(
                errors,
                Place {
                    function: Some(id),
                    block: Some(BlockId::new(as_index(index))),
                    inst: None,
                },
                RirErrorKind::BlockNotReachable,
            );
            continue;
        }
        check_block(&body, index, errors);
    }
}

/// The facts of a function: one for each parameter or none at all, and only on
/// an address; and `nonnull` on its result only when that is one address.
fn check_facts(function: &Function, at: Place, errors: &mut Vec<RirError>) {
    if function.facts.nonnull_result && function.results != [Ty::Ptr] {
        report(errors, at, RirErrorKind::FactOnAResult);
    }
    let params = function.params();
    let facts = &function.facts.params;
    if !facts.is_empty() && facts.len() != params.len() {
        report(
            errors,
            at,
            RirErrorKind::WrongCount {
                of: Count::ParamFacts,
                want: params.len(),
                got: facts.len(),
            },
        );
    }
    for (index, fact) in facts.iter().enumerate() {
        let Some(&(_, ty)) = params.get(index) else {
            continue;
        };
        if fact.power_of_two && !Ty::INTEGERS.contains(&ty) {
            report(
                errors,
                at,
                RirErrorKind::PowerOfTwoOnANonInteger {
                    param: as_index(index),
                    ty,
                },
            );
        }
        if fact.of_address() && ty != Ty::Ptr {
            report(
                errors,
                at,
                RirErrorKind::FactOnALeaf {
                    param: as_index(index),
                    ty,
                },
            );
        }
    }
}

/// Where every value of a function is defined, keeping the first definition of
/// a value that has more than one.
fn definitions(function: &Function) -> BTreeMap<u32, Def> {
    let mut defs = BTreeMap::new();
    for (index, block) in function.blocks.iter().enumerate() {
        for (slot, (value, _)) in block.params.iter().enumerate() {
            defs.entry(value.index()).or_insert(Def {
                block: index,
                order: 0,
                slot,
            });
        }
        for (number, inst) in block.insts.iter().enumerate() {
            for (slot, value) in inst.results.iter().enumerate() {
                defs.entry(value.index()).or_insert(Def {
                    block: index,
                    order: number + 1,
                    slot,
                });
            }
        }
    }
    defs
}

/// The blocks each block of a function can go to. A block it does not have is
/// left out here and reported where it is written.
pub(crate) fn successors(function: &Function) -> Vec<Vec<usize>> {
    let count = function.blocks.len();
    function
        .blocks
        .iter()
        .map(|block| {
            block
                .end
                .targets()
                .map(|to| to.index() as usize)
                .filter(|index| *index < count)
                .collect()
        })
        .collect()
}

/// Checks one block: its parameters, its instructions, and how it ends.
fn check_block(body: &Body<'_>, index: usize, errors: &mut Vec<RirError>) {
    let Some(block) = body.function.blocks.get(index) else {
        return;
    };
    let head = Site {
        block: index,
        order: 0,
        inst: None,
    };
    for (slot, (value, ty)) in block.params.iter().enumerate() {
        check_ty(body.program, *ty, body.place(head), errors);
        defined_once(
            body,
            *value,
            Def {
                block: index,
                order: 0,
                slot,
            },
            head,
            errors,
        );
    }
    for (number, inst) in block.insts.iter().enumerate() {
        let site = Site {
            block: index,
            order: number + 1,
            inst: Some(as_index(number)),
        };
        for (slot, value) in inst.results.iter().enumerate() {
            defined_once(
                body,
                *value,
                Def {
                    block: index,
                    order: number + 1,
                    slot,
                },
                site,
                errors,
            );
        }
        if let Some(count) = body.program.op_result_count(&inst.op)
            && count != inst.results.len()
        {
            report(
                errors,
                body.place(site),
                RirErrorKind::WrongCount {
                    of: Count::Results,
                    want: count,
                    got: inst.results.len(),
                },
            );
        }
        check_op(body, &inst.op, site, errors);
    }
    let end = Site {
        block: index,
        order: block.insts.len() + 1,
        inst: None,
    };
    check_end(body, &block.end, end, errors);
}

/// Reports a value that is defined somewhere else too.
fn defined_once(
    body: &Body<'_>,
    value: ValueId,
    here: Def,
    site: Site,
    errors: &mut Vec<RirError>,
) {
    if body.defs.get(&value.index()).copied() != Some(here) {
        report(
            errors,
            body.place(site),
            RirErrorKind::ValueDefinedTwice(value),
        );
    }
}

/// True when a type is what a place wants.
fn fits(want: Want, ty: Ty) -> bool {
    match want {
        Want::Is(wanted) => ty == wanted,
        Want::SomeVariant => matches!(ty, Ty::Variant(_)),
    }
}

/// Checks the operands of one instruction.
fn check_op(body: &Body<'_>, op: &Op, site: Site, errors: &mut Vec<RirError>) {
    let at = body.place(site);
    let int = Some(Want::Is(Ty::I64));
    let address = Some(Want::Is(Ty::Ptr));
    match op {
        Op::ConstI64(_) | Op::ConstNull => {}
        Op::Const { ty, bits } => {
            if check_integer(*ty, at, errors) && !fits_width(*ty, *bits) {
                let (ty, bits) = (*ty, *bits);
                report(errors, at, RirErrorKind::ConstTooWide { ty, bits });
            }
        }
        Op::Int { ty, a, b, .. } => {
            check_integer(*ty, at, errors);
            body.read(*a, Some(Want::Is(*ty)), site, errors);
            body.read(*b, Some(Want::Is(*ty)), site, errors);
        }
        Op::IntUnary { ty, a, .. } => {
            check_integer(*ty, at, errors);
            body.read(*a, Some(Want::Is(*ty)), site, errors);
        }
        Op::ConstVector { ty, lanes } => check_lanes(*ty, lanes, at, errors),
        Op::Splat { ty, a } => {
            body.read(*a, Some(Want::Is(ty.lane())), site, errors);
        }
        Op::Extract { ty, v, index } => {
            body.read(*v, Some(Want::Is(Ty::Vector(*ty))), site, errors);
            body.read(*index, Some(Want::Is(Ty::I64)), site, errors);
        }
        Op::Insert { ty, v, index, a } => {
            body.read(*v, Some(Want::Is(Ty::Vector(*ty))), site, errors);
            body.read(*index, Some(Want::Is(Ty::I64)), site, errors);
            body.read(*a, Some(Want::Is(ty.lane())), site, errors);
        }
        Op::VectorInt { op, ty, a, b } => {
            if !op.on_vectors() {
                report(errors, at, RirErrorKind::NotOnVectors(*op));
            }
            body.read(*a, Some(Want::Is(Ty::Vector(*ty))), site, errors);
            body.read(*b, Some(Want::Is(Ty::Vector(*ty))), site, errors);
        }
        Op::Shuffle {
            ty,
            out,
            a,
            b,
            mask,
        } => {
            let lanes = 2 * ty.count();
            let fits = out.lane() == ty.lane()
                && mask.len() == out.count() as usize
                && mask.iter().all(|index| *index < lanes);
            if !fits {
                report(errors, at, RirErrorKind::ShuffleMask { ty: *ty, out: *out });
            }
            body.read(*a, Some(Want::Is(Ty::Vector(*ty))), site, errors);
            body.read(*b, Some(Want::Is(Ty::Vector(*ty))), site, errors);
        }
        Op::VectorUnary { ty, a, .. } | Op::VectorReduce { ty, a, .. } => {
            body.read(*a, Some(Want::Is(Ty::Vector(*ty))), site, errors);
        }
        Op::VectorCompare { ty, a, b, .. } => {
            body.read(*a, Some(Want::Is(Ty::Vector(*ty))), site, errors);
            body.read(*b, Some(Want::Is(Ty::Vector(*ty))), site, errors);
        }
        Op::VectorSelect { ty, mask, a, b } => {
            for value in [mask, a, b] {
                body.read(*value, Some(Want::Is(Ty::Vector(*ty))), site, errors);
            }
        }
        Op::IntWide {
            ty, a, b, carry, ..
        } => {
            check_integer(*ty, at, errors);
            body.read(*a, Some(Want::Is(*ty)), site, errors);
            body.read(*b, Some(Want::Is(*ty)), site, errors);
            if let Some(carry) = carry {
                body.read(*carry, Some(Want::Is(*ty)), site, errors);
            }
        }
        Op::IntChecked {
            ty, a, b, option, ..
        } => {
            check_integer(*ty, at, errors);
            body.read(*a, Some(Want::Is(*ty)), site, errors);
            body.read(*b, Some(Want::Is(*ty)), site, errors);
            check_option_of(body, *option, *ty, site, errors);
        }
        Op::IntCompare { ty, a, b, dec, .. } => {
            check_integer(*ty, at, errors);
            body.read(*a, Some(Want::Is(*ty)), site, errors);
            body.read(*b, Some(Want::Is(*ty)), site, errors);
            check_decision(body, *dec, site, errors);
        }
        Op::Convert { from, to, a, .. } => {
            check_integer(*from, at, errors);
            check_integer(*to, at, errors);
            body.read(*a, Some(Want::Is(*from)), site, errors);
        }
        Op::ConvertChecked {
            from,
            to,
            a,
            option,
            ..
        } => {
            check_integer(*from, at, errors);
            check_integer(*to, at, errors);
            body.read(*a, Some(Want::Is(*from)), site, errors);
            check_option_of(body, *option, *to, site, errors);
        }
        Op::Bitcast { from, to, a } => {
            let paired = from.float_bits() == Some(*to) || to.float_bits() == Some(*from);
            if !paired {
                let (from, to) = (*from, *to);
                report(errors, at, RirErrorKind::BitcastWidth { from, to });
            }
            body.read(*a, Some(Want::Is(*from)), site, errors);
        }
        Op::FloatSign { op, ty, a, b } => {
            check_float(*ty, at, errors);
            body.read(*a, Some(Want::Is(*ty)), site, errors);
            match (op.binary(), b) {
                (true, Some(b)) => {
                    body.read(*b, Some(Want::Is(*ty)), site, errors);
                }
                (false, None) => {}
                _ => report(errors, at, RirErrorKind::SignOperands(*op)),
            }
        }
        Op::FloatArith { op, ty, a, b, c } => {
            check_float(*ty, at, errors);
            body.read(*a, Some(Want::Is(*ty)), site, errors);
            let more = [b, c].into_iter().flatten().count();
            if 1 + more != op.operands() || (c.is_some() && b.is_none()) {
                report(errors, at, RirErrorKind::ArithOperands(*op));
            }
            for operand in [b, c].into_iter().flatten() {
                body.read(*operand, Some(Want::Is(*ty)), site, errors);
            }
        }
        Op::FloatTest { ty, a, dec, .. } => {
            check_float(*ty, at, errors);
            body.read(*a, Some(Want::Is(*ty)), site, errors);
            check_decision(body, *dec, site, errors);
        }
        Op::FloatCompare { ty, a, b, dec, .. } => {
            check_float(*ty, at, errors);
            body.read(*a, Some(Want::Is(*ty)), site, errors);
            body.read(*b, Some(Want::Is(*ty)), site, errors);
            check_decision(body, *dec, site, errors);
        }
        Op::FloatToInt { from, to, a, .. } => {
            check_float(*from, at, errors);
            check_integer(*to, at, errors);
            body.read(*a, Some(Want::Is(*from)), site, errors);
        }
        Op::IntToFloat { from, to, a, .. } => {
            check_integer(*from, at, errors);
            check_float(*to, at, errors);
            body.read(*a, Some(Want::Is(*from)), site, errors);
        }
        Op::FloatConvert { from, to, a } => {
            check_float(*from, at, errors);
            check_float(*to, at, errors);
            if from == to {
                report(errors, at, RirErrorKind::ConvertToItself(*to));
            }
            body.read(*a, Some(Want::Is(*from)), site, errors);
        }
        Op::ConstString(id) => {
            if body.program.string(*id).is_none() {
                report(errors, at, RirErrorKind::UnknownString(*id));
            }
        }
        Op::ConstData(id) => {
            if body.program.data(*id).is_none() {
                report(errors, at, RirErrorKind::UnknownData(*id));
            }
        }
        Op::ConstDeclared(id) => {
            if body.program.declared(*id).is_none() {
                report(errors, at, RirErrorKind::UnknownDeclared(*id));
            }
        }
        Op::ConstCode(id) => match body.program.function(*id) {
            None => report(errors, at, RirErrorKind::UnknownFunction(*id)),
            // A code address is called through `callcode`, with the plain
            // convention, and a function of a cycle has another one.
            Some(func) => {
                if func.cycle.is_some() {
                    report(errors, at, RirErrorKind::CodeInACycle(*id));
                }
            }
        },
        Op::SizeOf(lay) | Op::Slot(lay) => check_lay(body.program, lay, at, errors),
        Op::Alloca { of, count } => {
            check_lay(body.program, of, at, errors);
            body.read(*count, int, site, errors);
        }
        Op::Equal { a, b, dec } | Op::Unequal { a, b, dec } => {
            body.read(*a, address, site, errors);
            body.read(*b, address, site, errors);
            check_decision(body, *dec, site, errors);
        }
        Op::Make {
            variant,
            ctor,
            fields,
        } => {
            let Some(def) = body.variant(*variant, site, errors) else {
                return;
            };
            let Some(ctor_def) = def.ctor(*ctor) else {
                report(
                    errors,
                    at,
                    RirErrorKind::UnknownCtor {
                        variant: *variant,
                        ctor: *ctor,
                    },
                );
                return;
            };
            body.read_all(fields, &ctor_def.fields, Count::CtorFields, site, errors);
            if def.niche() == Some(*ctor)
                && fields
                    .first()
                    .is_some_and(|field| body.made_by_null(*field))
            {
                report(errors, at, RirErrorKind::NullInNiche(*variant));
            }
        }
        Op::FieldAddr { base, of, field } => {
            body.read(*base, address, site, errors);
            match body.program.layout(*of) {
                None => report(errors, at, RirErrorKind::UnknownLayout(*of)),
                Some(def) => {
                    if *field as usize >= def.fields.len() {
                        report(
                            errors,
                            at,
                            RirErrorKind::UnknownField {
                                layout: *of,
                                field: *field,
                            },
                        );
                    }
                }
            }
        }
        Op::ElemAddr {
            base, of, index, ..
        } => {
            body.read(*base, address, site, errors);
            check_lay(body.program, of, at, errors);
            body.read(*index, int, site, errors);
        }
        Op::Load { from, ty, .. } => {
            body.read(*from, address, site, errors);
            check_ty(body.program, *ty, at, errors);
        }
        Op::Store { to, value, .. } => {
            body.read(*to, address, site, errors);
            body.read(*value, None, site, errors);
        }
        Op::AtomicLoad { from, order } => {
            body.read(*from, address, site, errors);
            if !order.of_a_read() {
                report(errors, at, RirErrorKind::OrderNotAdmitted(*order));
            }
        }
        Op::AtomicStore { to, value, order } => {
            body.read(*to, address, site, errors);
            body.read(*value, int, site, errors);
            if !order.of_a_write() {
                report(errors, at, RirErrorKind::OrderNotAdmitted(*order));
            }
        }
        Op::AtomicExchange {
            at: cell,
            expected,
            desired,
            failure,
            dec,
            ..
        } => {
            body.read(*cell, address, site, errors);
            body.read(*expected, int, site, errors);
            body.read(*desired, int, site, errors);
            if !failure.of_a_read() {
                report(errors, at, RirErrorKind::OrderNotAdmitted(*failure));
            }
            check_decision(body, *dec, site, errors);
        }
        Op::AtomicRmw { at: cell, by, .. } => {
            body.read(*cell, address, site, errors);
            body.read(*by, int, site, errors);
        }
        Op::Fence { order } => {
            if !order.of_a_fence() {
                report(errors, at, RirErrorKind::OrderNotAdmitted(*order));
            }
        }
        Op::Assume { value, facts } => {
            if let Some(ty) = body.read(*value, None, site, errors) {
                let of_a_call = facts.noalias || facts.readonly;
                let not_an_address = facts.of_address() && ty != Ty::Ptr;
                let not_an_integer = facts.power_of_two && !Ty::INTEGERS.contains(&ty);
                if of_a_call || not_an_address || not_an_integer {
                    report(errors, at, RirErrorKind::WrongAssume { ty });
                }
            }
        }
        Op::ByteOf { number: a } => {
            body.read(*a, Some(Want::Is(Ty::I8)), site, errors);
        }
        Op::NumberOf { byte } | Op::Freeze { byte } => {
            body.read(*byte, Some(Want::Is(Ty::Byte)), site, errors);
        }
        Op::Address { of } | Op::Expose { of } => {
            body.read(*of, address, site, errors);
        }
        Op::Offset { base, by } => {
            body.read(*base, address, site, errors);
            body.read(*by, int, site, errors);
        }
        Op::FromExposed { number } => {
            body.read(*number, int, site, errors);
        }
        Op::ThreadCreate { handle, entry, arg } => {
            body.read(*handle, address, site, errors);
            body.read(*arg, address, site, errors);
            match body.program.function(*entry) {
                None => report(errors, at, RirErrorKind::UnknownFunction(*entry)),
                Some(func) => {
                    // C calls the function through one convention, the plain
                    // one behind it, as a code address is called.
                    if func.cycle.is_some() {
                        report(errors, at, RirErrorKind::CodeInACycle(*entry));
                    }
                    let takes: Vec<Ty> = func.params().iter().map(|(_, ty)| *ty).collect();
                    if takes != [Ty::Ptr] || !func.results.is_empty() {
                        report(errors, at, RirErrorKind::NotAThreadEntry(*entry));
                    }
                }
            }
        }
        Op::ThreadJoin { thread } => {
            body.read(*thread, int, site, errors);
        }
        Op::Call { func, args } => {
            let Some(callee) = body.program.function(*func) else {
                report(errors, at, RirErrorKind::UnknownFunction(*func));
                return;
            };
            let params: Vec<Ty> = callee.params().iter().map(|(_, ty)| *ty).collect();
            body.read_all(args, &params, Count::Arguments, site, errors);
        }
        Op::CallCode {
            code,
            params,
            results,
            args,
        } => {
            body.read(*code, Some(Want::Is(Ty::Code)), site, errors);
            for &ty in params.iter().chain(results) {
                check_ty(body.program, ty, at, errors);
            }
            body.read_all(args, params, Count::Arguments, site, errors);
        }
        Op::CallSymbol { symbol, args } => {
            check_call_symbol(body, *symbol, args, None, site, errors);
        }
        Op::CallSymbolInto { symbol, args, into } => {
            check_call_symbol(body, *symbol, args, Some(*into), site, errors);
        }
    }
}

/// The variant of a `compare` or an `equal`: two constructors, neither with
/// fields.
fn check_decision(body: &Body<'_>, id: VariantId, site: Site, errors: &mut Vec<RirError>) {
    if let Some(def) = body.variant(id, site, errors)
        && !is_decision(def)
    {
        report(errors, body.place(site), RirErrorKind::NotADecision(id));
    }
}

/// Reports a type an instruction on integers names that is no integer, and
/// says whether it is one.
fn check_integer(ty: Ty, at: Place, errors: &mut Vec<RirError>) -> bool {
    if !ty.is_integer() {
        report(errors, at, RirErrorKind::NotAnInteger(ty));
    }
    ty.is_integer()
}

/// Reports a type that is no float where an instruction on floats names one.
fn check_float(ty: Ty, at: Place, errors: &mut Vec<RirError>) -> bool {
    if !ty.is_float() {
        report(errors, at, RirErrorKind::NotAFloat(ty));
    }
    ty.is_float()
}

/// True when no bit of `bits` is set above the width of an integer type.
fn fits_width(ty: Ty, bits: u64) -> bool {
    match ty.bits() {
        Some(width) if width < 64 => bits >> width == 0,
        _ => true,
    }
}

/// Reports a vector constant that does not have one value for each lane, or
/// a lane with a bit set above its width.
fn check_lanes(ty: VectorTy, lanes: &[u64], at: Place, errors: &mut Vec<RirError>) {
    if lanes.len() as u64 != u64::from(ty.count()) {
        let got = lanes.len() as u64;
        report(errors, at, RirErrorKind::VectorLanes { ty, got });
    }
    if let Some(&bits) = lanes.iter().find(|bits| !fits_width(ty.lane(), **bits)) {
        let ty = ty.lane();
        report(errors, at, RirErrorKind::ConstTooWide { ty, bits });
    }
}

/// The variant of a checked operation at an integer type: constructor 0
/// holds one value of that type, constructor 1 holds nothing.
fn check_option_of(body: &Body<'_>, id: VariantId, ty: Ty, site: Site, errors: &mut Vec<RirError>) {
    let Some(def) = body.variant(id, site, errors) else {
        return;
    };
    let some = def.ctor(0).is_some_and(|ctor| ctor.fields == [ty]);
    let none = def.ctor(1).is_some_and(|ctor| ctor.fields.is_empty());
    if def.ctors.len() != 2 || !some || !none {
        let kind = RirErrorKind::NotAnOptionOf { variant: id, ty };
        report(errors, body.place(site), kind);
    }
}

/// True when a variant is a decision: two constructors, neither with fields.
fn is_decision(def: &VariantDef) -> bool {
    def.ctors.len() == 2 && def.ctors.iter().all(|ctor| ctor.fields.is_empty())
}

/// The arguments of a `callsymbol`: one for each parameter, in its C type, a
/// struct built from exactly the leaves of its layout, and a block where the
/// parameter crosses through memory. The result, written `into` an address
/// where it crosses through memory, or given as its leaves, of which a
/// struct has no more than [`crate::rir::MOST_LEAVES`].
fn check_call_symbol(
    body: &Body<'_>,
    id: SymbolId,
    args: &[CArg],
    into: Option<ValueId>,
    site: Site,
    errors: &mut Vec<RirError>,
) {
    let at = body.place(site);
    let Some(symbol) = body.program.symbol(id) else {
        report(errors, at, RirErrorKind::UnknownSymbol(id));
        return;
    };
    let fits = match symbol.variadic {
        true => args.len() >= symbol.params.len(),
        false => args.len() == symbol.params.len(),
    };
    if !fits {
        report(
            errors,
            at,
            RirErrorKind::WrongCount {
                of: Count::Arguments,
                want: symbol.params.len(),
                got: args.len(),
            },
        );
    }
    // After `...` a call passes words, integers of 32 bits or more and
    // doubles, which C passes there as they are (`lang.md` 5).
    for (index, arg) in args.iter().enumerate().skip(symbol.params.len()) {
        let passed = match arg {
            CArg::Leaf(value) => body.read(*value, None, site, errors),
            CArg::Struct(..) | CArg::Block(_) => None,
        };
        if symbol.variadic && !matches!(passed, Some(Ty::I32 | Ty::I64 | Ty::Ptr | Ty::F64)) {
            let param = as_index(index);
            report(errors, at, RirErrorKind::WrongCArg { param });
        }
    }
    for (index, (arg, param)) in args.iter().zip(&symbol.params).enumerate() {
        let number = as_index(index);
        match (arg, param.crossing()) {
            (CArg::Leaf(value), CType::Leaf(ty) | CType::Signed(ty)) => {
                body.read(*value, Some(Want::Is(ty)), site, errors);
            }
            (CArg::Leaf(value), CType::Int) => {
                // C's `int` takes one `i64`, which the emitter truncates.
                body.read(*value, Some(Want::Is(Ty::I64)), site, errors);
            }
            (CArg::Struct(layout, leaves), CType::Struct(wanted)) if *layout == wanted => {
                match body.program.layout_leaves(*layout) {
                    Err(LeavesError::Cycle(id)) => {
                        report(errors, at, RirErrorKind::LayoutHoldsItself(id));
                    }
                    Err(LeavesError::Unknown(id)) => {
                        report(errors, at, RirErrorKind::UnknownLayout(id));
                    }
                    Err(LeavesError::TooMany(id)) => {
                        report(errors, at, RirErrorKind::TooManyLeaves(id));
                    }
                    Err(LeavesError::TooManyInArray) => {
                        report(errors, at, RirErrorKind::TooManyLeaves(*layout));
                    }
                    Ok(types) => {
                        body.read_all(leaves, &types, Count::StructLeaves, site, errors);
                    }
                }
            }
            (CArg::Block(block), ctype) if in_memory(body.program, ctype) => {
                body.read(*block, Some(Want::Is(Ty::Ptr)), site, errors);
            }
            // A leaf where a struct crosses, a struct where a leaf or an `int`
            // crosses, a struct of another layout and a block where nothing
            // crosses through memory are all the wrong kind.
            _ => report(errors, at, RirErrorKind::WrongCArg { param: number }),
        }
    }
    match (into, symbol.result) {
        (Some(into), Some(ctype)) if in_memory(body.program, ctype) => {
            body.read(into, Some(Want::Is(Ty::Ptr)), site, errors);
        }
        (Some(_), _) => report(errors, at, RirErrorKind::WrongCResult(id)),
        (None, Some(CType::Struct(layout))) => match body.program.layout_leaves(layout) {
            Err(LeavesError::TooMany(_) | LeavesError::TooManyInArray) => {
                report(errors, at, RirErrorKind::TooManyLeaves(layout));
            }
            // A struct that holds itself or that the program does not have
            // is reported where the symbol is.
            Err(LeavesError::Cycle(_) | LeavesError::Unknown(_)) | Ok(_) => {}
        },
        (None, _) => {}
    }
}

/// True when a C type crosses through a block of memory, whatever its size
/// on the target: a struct, or a variant with fields that is no niche,
/// which crosses as the struct of its tag and its payload (`lang.md` 5).
fn in_memory(program: &Program, ctype: CType) -> bool {
    match ctype {
        CType::Struct(_) => true,
        CType::Leaf(Ty::Variant(id)) => program.variant(id).is_some_and(|def| {
            def.niche().is_none() && def.ctors.iter().any(|ctor| !ctor.fields.is_empty())
        }),
        CType::Leaf(_) | CType::Signed(_) | CType::ConstPtr | CType::Int => false,
    }
}

/// Checks how a block ends.
fn check_end(body: &Body<'_>, end: &End, site: Site, errors: &mut Vec<RirError>) {
    let at = body.place(site);
    match end {
        End::Unreachable => {}
        End::Jump { to, args } => {
            let Some(block) = body.function.block(*to) else {
                report(errors, at, RirErrorKind::UnknownBlock(*to));
                return;
            };
            if to.index() == 0 {
                report(errors, at, RirErrorKind::JumpToTheEntry);
            }
            let params: Vec<Ty> = block.params.iter().map(|(_, ty)| *ty).collect();
            body.read_all(args, &params, Count::BlockArguments, site, errors);
        }
        End::Switch { on, arms } => check_switch(body, *on, arms, site, errors),
        End::Return(values) => {
            let results = body.function.results.clone();
            body.read_all(values, &results, Count::ReturnValues, site, errors);
        }
        End::TailCall { func, args } => {
            let Some(callee) = body.program.function(*func) else {
                report(errors, at, RirErrorKind::UnknownFunction(*func));
                return;
            };
            if callee.results != body.function.results {
                report(errors, at, RirErrorKind::TailCallResults);
            }
            let here = body.function.cycle;
            let there = callee.cycle;
            if here.is_none() || here != there {
                report(errors, at, RirErrorKind::TailCallCycle { here, there });
            }
            let params: Vec<Ty> = callee.params().iter().map(|(_, ty)| *ty).collect();
            body.read_all(args, &params, Count::Arguments, site, errors);
        }
    }
}

/// A `switch`: on a variant, each constructor at most once, only constructors
/// it has, and the block of an arm takes the fields of its constructor.
fn check_switch(
    body: &Body<'_>,
    on: ValueId,
    arms: &[(u32, BlockId)],
    site: Site,
    errors: &mut Vec<RirError>,
) {
    let at = body.place(site);
    let ty = body.read(on, Some(Want::SomeVariant), site, errors);
    let def = match ty {
        Some(Ty::Variant(id)) => body.variant(id, site, errors).map(|def| (id, def)),
        _ => None,
    };
    let mut seen: Vec<u32> = Vec::new();
    for (ctor, label) in arms {
        let fields = match def {
            None => None,
            Some((id, def)) => {
                if seen.contains(ctor) {
                    report(
                        errors,
                        at,
                        RirErrorKind::CtorTwice {
                            variant: id,
                            ctor: *ctor,
                        },
                    );
                }
                seen.push(*ctor);
                match def.ctor(*ctor) {
                    Some(ctor_def) => Some(ctor_def.fields.clone()),
                    None => {
                        report(
                            errors,
                            at,
                            RirErrorKind::UnknownCtor {
                                variant: id,
                                ctor: *ctor,
                            },
                        );
                        None
                    }
                }
            }
        };
        let Some(block) = body.function.block(*label) else {
            report(errors, at, RirErrorKind::UnknownBlock(*label));
            continue;
        };
        if label.index() == 0 {
            report(errors, at, RirErrorKind::JumpToTheEntry);
        }
        let Some(fields) = fields else {
            continue;
        };
        if block.params.len() != fields.len() {
            report(
                errors,
                at,
                RirErrorKind::WrongCount {
                    of: Count::BlockArguments,
                    want: fields.len(),
                    got: block.params.len(),
                },
            );
        }
        for ((value, ty), field) in block.params.iter().zip(&fields) {
            if ty != field {
                report(
                    errors,
                    at,
                    RirErrorKind::WrongType {
                        value: *value,
                        want: Want::Is(*field),
                        got: *ty,
                    },
                );
            }
        }
    }
}

// ---- dominators -----------------------------------------------------------

/// The dominator tree of one function. A walk of the tree numbers every block
/// as it is entered and as it is left, so that one block dominating another is
/// one pair of numbers around the other.
pub(crate) struct Dominators {
    /// When each block is entered, or zero when the entry does not reach it.
    enter: Vec<u32>,
    /// When each block is left, or zero when the entry does not reach it.
    leave: Vec<u32>,
}

impl Dominators {
    /// The dominators of a graph whose node zero is the entry, by the
    /// iterative algorithm of Cooper, Harvey and Kennedy.
    pub(crate) fn of(successors: &[Vec<usize>]) -> Self {
        let count = successors.len();
        let mut dominators = Dominators {
            enter: vec![0; count],
            leave: vec![0; count],
        };
        if count == 0 {
            return dominators;
        }
        let order = reverse_postorder(successors);
        let mut rank: Vec<Option<u32>> = vec![None; count];
        for (number, &node) in order.iter().enumerate() {
            if let Some(slot) = rank.get_mut(node) {
                *slot = Some(as_index(number));
            }
        }
        let mut before: Vec<Vec<usize>> = vec![Vec::new(); count];
        for &node in &order {
            for &next in successors.get(node).map(Vec::as_slice).unwrap_or(&[]) {
                if let Some(slot) = before.get_mut(next) {
                    slot.push(node);
                }
            }
        }
        let mut idom: Vec<Option<usize>> = vec![None; count];
        if let Some(slot) = idom.first_mut() {
            *slot = Some(0);
        }
        // The passes settle in the depth of the graph. The bound is never
        // reached; it only keeps this loop total.
        let mut left = count.saturating_add(2);
        let mut changed = true;
        while changed && left > 0 {
            changed = false;
            left -= 1;
            for &node in order.iter().skip(1) {
                let mut found: Option<usize> = None;
                for &previous in before.get(node).map(Vec::as_slice).unwrap_or(&[]) {
                    if idom.get(previous).copied().flatten().is_none() {
                        continue;
                    }
                    found = Some(match found {
                        None => previous,
                        Some(sofar) => meet(previous, sofar, &idom, &rank),
                    });
                }
                if let Some(found) = found
                    && idom.get(node).copied().flatten() != Some(found)
                {
                    if let Some(slot) = idom.get_mut(node) {
                        *slot = Some(found);
                    }
                    changed = true;
                }
            }
        }
        dominators.walk(&idom, &order);
        dominators
    }

    /// Numbers the blocks by a walk of the dominator tree, from the entry.
    fn walk(&mut self, idom: &[Option<usize>], order: &[usize]) {
        let count = idom.len();
        let mut children: Vec<Vec<usize>> = vec![Vec::new(); count];
        for &node in order.iter().skip(1) {
            if let Some(parent) = idom.get(node).copied().flatten()
                && let Some(slot) = children.get_mut(parent)
            {
                slot.push(node);
            }
        }
        let mut clock = 1u32;
        let mut stack: Vec<(usize, usize)> = vec![(0, 0)];
        if let Some(slot) = self.enter.first_mut() {
            *slot = clock;
        }
        clock = clock.saturating_add(1);
        while let Some(&(node, index)) = stack.last() {
            match children.get(node).and_then(|list| list.get(index)) {
                Some(&child) => {
                    if let Some(top) = stack.last_mut() {
                        top.1 = index + 1;
                    }
                    if let Some(slot) = self.enter.get_mut(child) {
                        *slot = clock;
                    }
                    clock = clock.saturating_add(1);
                    stack.push((child, 0));
                }
                None => {
                    if let Some(slot) = self.leave.get_mut(node) {
                        *slot = clock;
                    }
                    clock = clock.saturating_add(1);
                    stack.pop();
                }
            }
        }
    }

    /// True when the entry reaches a block.
    pub(crate) fn reaches(&self, node: usize) -> bool {
        self.enter.get(node).copied().unwrap_or(0) != 0
    }

    /// True when one block dominates another. A block dominates itself.
    pub(crate) fn dominates(&self, above: usize, below: usize) -> bool {
        let (Some(&enter), Some(&leave)) = (self.enter.get(above), self.leave.get(above)) else {
            return false;
        };
        let (Some(&low), Some(&high)) = (self.enter.get(below), self.leave.get(below)) else {
            return false;
        };
        enter != 0 && low != 0 && enter <= low && high <= leave
    }
}

/// The nodes a graph reaches from its node zero, in reverse postorder, found
/// with a stack of its own.
fn reverse_postorder(successors: &[Vec<usize>]) -> Vec<usize> {
    let count = successors.len();
    let mut order: Vec<usize> = Vec::with_capacity(count);
    if count == 0 {
        return order;
    }
    let mut seen = vec![false; count];
    if let Some(slot) = seen.first_mut() {
        *slot = true;
    }
    let mut stack: Vec<(usize, usize)> = vec![(0, 0)];
    while let Some(&(node, index)) = stack.last() {
        match successors.get(node).and_then(|list| list.get(index)) {
            Some(&next) => {
                if let Some(top) = stack.last_mut() {
                    top.1 = index + 1;
                }
                if !seen.get(next).copied().unwrap_or(true) {
                    if let Some(slot) = seen.get_mut(next) {
                        *slot = true;
                    }
                    stack.push((next, 0));
                }
            }
            None => {
                order.push(node);
                stack.pop();
            }
        }
    }
    order.reverse();
    order
}

/// Where two blocks meet in the dominator tree being built. Walking up a chain
/// of immediate dominators always lowers the reverse postorder number, so the
/// two meet; the budget only keeps this loop total.
fn meet(mut a: usize, mut b: usize, idom: &[Option<usize>], rank: &[Option<u32>]) -> usize {
    let mut left = idom.len().saturating_mul(2).saturating_add(2);
    while a != b && left > 0 {
        left -= 1;
        if number(rank, a) > number(rank, b) {
            a = idom.get(a).copied().flatten().unwrap_or(a);
        } else {
            b = idom.get(b).copied().flatten().unwrap_or(b);
        }
    }
    a
}

/// The reverse postorder number of a node. A node the entry does not reach is
/// last, which no node on an idom chain ever is.
fn number(rank: &[Option<u32>], node: usize) -> u32 {
    rank.get(node).copied().flatten().unwrap_or(u32::MAX)
}

/// An index as a `u32`. A program never has that many of anything, so the
/// saturation is not reachable; it only keeps this total.
fn as_index(index: usize) -> u32 {
    u32::try_from(index).unwrap_or(u32::MAX)
}

// ---- how an error reads ---------------------------------------------------

impl RirError {
    /// The sentence `Display` writes, with the function, the variant, the
    /// constructor, the layout and the symbol named as the program names them.
    /// An id the program does not have reads `?N`, as the printer writes it.
    pub fn describe(&self, program: &Program) -> String {
        let mut out = String::new();
        // Writing into a `String` never fails.
        let _ = write_error(&mut out, self, Some(program));
        out
    }
}

impl fmt::Display for RirError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_error(out, self, None)
    }
}

/// One error, from where it is to what is wrong. With a program, everything
/// that has a name is written by its name.
fn write_error(
    out: &mut impl fmt::Write,
    error: &RirError,
    names: Option<&Program>,
) -> fmt::Result {
    let mut first = true;
    if let Some(function) = error.function {
        write!(out, "in function {}", func_text(names, function))?;
        first = false;
    }
    if let Some(block) = error.block {
        let lead = if first { "in " } else { ", " };
        write!(out, "{lead}b{}", block.index())?;
        first = false;
    }
    if let Some(inst) = error.inst {
        let lead = if first { "in " } else { ", " };
        write!(out, "{lead}instruction {inst}")?;
        first = false;
    }
    if !first {
        out.write_str(": ")?;
    }
    write_kind(out, &error.kind, names)
}

impl fmt::Display for RirErrorKind {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_kind(out, self, None)
    }
}

/// What is wrong, in one sentence.
fn write_kind(
    out: &mut impl fmt::Write,
    kind: &RirErrorKind,
    names: Option<&Program>,
) -> fmt::Result {
    match kind {
        RirErrorKind::UnknownFunction(id) => {
            write!(out, "the program has no function {}", func_text(names, *id))
        }
        RirErrorKind::UnknownBlock(id) => {
            write!(out, "this function has no block b{}", id.index())
        }
        RirErrorKind::UnknownValue(id) => {
            write!(out, "this function defines no value v{}", id.index())
        }
        RirErrorKind::UnknownVariant(id) => {
            write!(
                out,
                "the program has no variant {}",
                variant_text(names, *id)
            )
        }
        RirErrorKind::UnknownCtor { variant, ctor } => write!(
            out,
            "the variant {} has no constructor {}",
            variant_text(names, *variant),
            ctor_text(names, *variant, *ctor)
        ),
        RirErrorKind::UnknownLayout(id) => {
            write!(out, "the program has no layout {}", layout_text(names, *id))
        }
        RirErrorKind::UnknownSymbol(id) => {
            write!(out, "the program has no symbol {}", symbol_text(names, *id))
        }
        RirErrorKind::UnknownString(id) => {
            write!(out, "the program has no string s{}", id.index())
        }
        RirErrorKind::UnknownData(id) => {
            write!(out, "the program has no constant d{}", id.index())
        }
        RirErrorKind::UnknownDeclared(id) => {
            write!(out, "the program has no declared value {}", id.index())
        }
        RirErrorKind::DataLeaves { data, want, got } => write!(
            out,
            "the constant d{} holds {got} values and its layout has {want} leaves",
            data.index()
        ),
        RirErrorKind::DataLeaf { data, leaf, want } => write!(
            out,
            "value {leaf} of the constant d{} stands where {} is held, and is none",
            data.index(),
            ty_text(names, *want)
        ),
        RirErrorKind::UnknownField { layout, field } => write!(
            out,
            "the layout {} has no field {field}",
            layout_text(names, *layout)
        ),
        RirErrorKind::JumpToTheEntry => {
            out.write_str("this goes to b0, and nothing goes to the entry block")
        }
        RirErrorKind::CodeCrossesToC { symbol, place } => write!(
            out,
            "{place} of the symbol {} holds a code address, and a code address may not cross to C",
            symbol_text(names, *symbol)
        ),
        RirErrorKind::VectorCrossesToC { symbol, place } => write!(
            out,
            "{place} of the symbol {} holds a vector, and a vector may not cross to C",
            symbol_text(names, *symbol)
        ),
        RirErrorKind::VectorCrossesFromC { export, place } => write!(
            out,
            "{place} of the export {} holds a vector, and a vector may not cross to C",
            export_text(names, *export)
        ),
        RirErrorKind::VariadicShape {
            symbol,
            place: None,
        } => write!(
            out,
            "the symbol {} has `...` and no parameter before it",
            symbol_text(names, *symbol)
        ),
        RirErrorKind::VariadicShape {
            symbol,
            place: Some(place),
        } => write!(
            out,
            "{place} of the symbol {} is no C type a function with `...` takes there",
            symbol_text(names, *symbol)
        ),
        RirErrorKind::CodeCrossesFromC { export, place } => write!(
            out,
            "{place} of the export {} holds a code address, and a code address may not cross to C",
            export_text(names, *export)
        ),
        RirErrorKind::ExportInACycle { export } => write!(
            out,
            "the export {} names a function in a cycle, and C reaches a function through the plain convention",
            export_text(names, *export)
        ),
        RirErrorKind::ExportTypes { export } => write!(
            out,
            "the C types of the export {} do not hold what its function takes and gives back",
            export_text(names, *export)
        ),
        RirErrorKind::ExportName { export } => write!(
            out,
            "the name of the export {} is not one C has for it alone",
            export_text(names, *export)
        ),
        RirErrorKind::CodeInACycle(id) => write!(
            out,
            "the function {} is in a cycle, and the address of a function is called with the plain convention",
            func_text(names, *id)
        ),
        RirErrorKind::TooFewCtors(id) => write!(
            out,
            "the variant {} has fewer than two constructors",
            variant_text(names, *id)
        ),
        RirErrorKind::VariantHoldsItself(id) => write!(
            out,
            "the variant {} holds itself by value",
            variant_text(names, *id)
        ),
        RirErrorKind::VariantTooDeep(id) => write!(
            out,
            "the variant {} holds variants more than {VARIANT_DEPTH_LIMIT} levels deep",
            variant_text(names, *id)
        ),
        RirErrorKind::VariantTooBig(id) => write!(
            out,
            "the variant {} holds more than {VARIANT_SCALAR_LIMIT} scalars, its tag counted",
            variant_text(names, *id)
        ),
        RirErrorKind::UntaggedInRegisters(id) => write!(
            out,
            "the variant {} has no tag, and a value holds it in registers",
            variant_text(names, *id)
        ),
        RirErrorKind::CtorMemory { variant, ctor } => write!(
            out,
            "what the constructor {ctor} of the variant {} holds in memory is not its fields",
            variant_text(names, *variant)
        ),
        RirErrorKind::BadBound { ty, lo, hi } => write!(
            out,
            "{} in {lo}..={hi} is no range of the values of an integer",
            ty_text(names, *ty)
        ),
        RirErrorKind::LayoutHoldsItself(id) => write!(
            out,
            "the layout {} holds itself by value",
            layout_text(names, *id)
        ),
        RirErrorKind::NoEntryBlock => out.write_str("this function has no block"),
        RirErrorKind::FactOnALeaf { param, ty } => write!(
            out,
            "parameter {param} is {} and carries a fact only an address may carry",
            ty_text(names, *ty)
        ),
        RirErrorKind::PowerOfTwoOnANonInteger { param, ty } => write!(
            out,
            "parameter {param} is {} and is said to be a power of two, which only an integer may be",
            ty_text(names, *ty)
        ),
        RirErrorKind::FactOnAResult => out.write_str(
            "this function says its result is never null, and it gives back no one address",
        ),
        RirErrorKind::WrongAssume { ty } => write!(
            out,
            "this assume states of a value of {} a fact it cannot have",
            ty_text(names, *ty)
        ),
        RirErrorKind::ValueDefinedTwice(id) => {
            write!(out, "v{} is defined more than once", id.index())
        }
        RirErrorKind::ValueOutOfScope { value, defined } => write!(
            out,
            "v{} is defined in b{}, which does not reach this use",
            value.index(),
            defined.index()
        ),
        RirErrorKind::BlockNotReachable => out.write_str("the entry does not reach this block"),
        RirErrorKind::WrongType { value, want, got } => write!(
            out,
            "v{} is {} and {} is needed here",
            value.index(),
            ty_text(names, *got),
            want_text(names, *want)
        ),
        RirErrorKind::WrongCount { of, want, got } => {
            write!(out, "there are {got} {of} and {want} are needed")
        }
        RirErrorKind::WrongCArg { param } => write!(
            out,
            "argument {param} does not have the C type the symbol takes"
        ),
        RirErrorKind::NotADecision(id) => write!(
            out,
            "the variant {} is no decision: two constructors, neither with fields",
            variant_text(names, *id)
        ),
        RirErrorKind::NotAnInteger(ty) => write!(
            out,
            "this instruction is on integers, and {} is none",
            ty_text(names, *ty)
        ),
        RirErrorKind::NotAFloat(ty) => write!(
            out,
            "this instruction is on floats, and {} is none",
            ty_text(names, *ty)
        ),
        RirErrorKind::ConvertToItself(ty) => write!(
            out,
            "this `fpconvert` goes from {} to itself, which no instruction does",
            ty_text(names, *ty)
        ),
        RirErrorKind::ShuffleMask { ty, out: result } => write!(
            out,
            "a `shuffle` of `{}` to `{}` takes one index for each lane of the result, each below {}, and keeps the lane",
            ty.text(),
            result.text(),
            2 * ty.count()
        ),
        RirErrorKind::NotOnVectors(op) => write!(
            out,
            "`int {}` does not act on the lanes of a vector: a lane wraps and does not divide",
            op.text()
        ),
        RirErrorKind::SignOperands(op) => write!(
            out,
            "`{}` takes {} float",
            op.text(),
            if op.binary() { "a second" } else { "no second" }
        ),
        RirErrorKind::ArithOperands(op) => {
            write!(out, "`{}` takes {} floats", op.text(), op.operands())
        }
        RirErrorKind::BitcastWidth { from, to } => write!(
            out,
            "a bitcast is between a float and the integer of its width, and {} to {} is not",
            ty_text(names, *from),
            ty_text(names, *to)
        ),
        RirErrorKind::ConstTooWide { ty, bits } => write!(
            out,
            "the constant {bits} does not fit {}",
            ty_text(names, *ty)
        ),
        RirErrorKind::VectorLanes { ty, got } => write!(
            out,
            "the vector constant has {got} lanes and {} has {}",
            ty.text(),
            ty.count()
        ),
        RirErrorKind::NotAnOptionOf { variant, ty } => write!(
            out,
            "the variant {} is no option of {}: two constructors, the first with that one field, the second with nothing",
            variant_text(names, *variant),
            ty_text(names, *ty)
        ),
        RirErrorKind::NotAThreadEntry(id) => write!(
            out,
            "a thread runs the function {}, which does not take one ptr and give nothing back",
            func_text(names, *id)
        ),
        RirErrorKind::OrderNotAdmitted(order) => write!(
            out,
            "this instruction does not admit the order `{}`",
            order.text()
        ),
        RirErrorKind::CtorTwice { variant, ctor } => write!(
            out,
            "this switch names the constructor {} of the variant {} twice",
            ctor_text(names, *variant, *ctor),
            variant_text(names, *variant)
        ),
        RirErrorKind::NullInNiche(id) => write!(
            out,
            "the address of the niche {} is made from null, which is its other constructor",
            variant_text(names, *id)
        ),
        RirErrorKind::TooManyLeaves(id) => write!(
            out,
            "the struct {} crosses to C with more than {} leaves",
            layout_text(names, *id),
            crate::rir::MOST_LEAVES
        ),
        RirErrorKind::WrongCResult(id) => write!(
            out,
            "this call writes the result of {} at an address, and it gives back nothing that crosses through memory",
            symbol_text(names, *id)
        ),
        RirErrorKind::TailCallResults => {
            out.write_str("this tailcall goes to a function that gives back something else")
        }
        RirErrorKind::TailCallCycle { here, there } => write!(
            out,
            "this tailcall goes from {} to {}, and both have to be in one cycle",
            cycle_name(*here),
            cycle_name(*there)
        ),
        RirErrorKind::MainIsNotEmpty { params, results } => write!(
            out,
            "main takes {params} and gives back {results}, and it takes and gives back nothing"
        ),
    }
}

impl fmt::Display for Want {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(&want_text(None, *self))
    }
}

impl fmt::Display for CPlace {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            CPlace::Param(number) => write!(out, "parameter {number}"),
            CPlace::Result => out.write_str("the result"),
        }
    }
}

impl fmt::Display for Count {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        let text = match self {
            Count::Results => "values on the left of this instruction",
            Count::Arguments => "arguments",
            Count::BlockArguments => "arguments for the block",
            Count::ReturnValues => "values returned",
            Count::CtorFields => "fields for the constructor",
            Count::StructLeaves => "leaves for the struct",
            Count::ParamFacts => "facts on the parameters",
        };
        out.write_str(text)
    }
}

/// How a type reads in a message.
fn ty_text(names: Option<&Program>, ty: Ty) -> String {
    match ty {
        Ty::I64 => "an i64".to_string(),
        Ty::I32 => "an i32".to_string(),
        Ty::I16 => "an i16".to_string(),
        Ty::I8 => "an i8".to_string(),
        Ty::F32 => "an f32".to_string(),
        Ty::F64 => "an f64".to_string(),
        Ty::Vector(vector) => format!("an {}", vector.text()),
        Ty::Byte => "a byte".to_string(),
        Ty::Ptr => "a ptr".to_string(),
        Ty::Code => "a code address".to_string(),
        Ty::Variant(id) => format!("the variant {}", variant_text(names, id)),
    }
}

/// How what a place wants reads in a message.
fn want_text(names: Option<&Program>, want: Want) -> String {
    match want {
        Want::Is(ty) => ty_text(names, ty),
        Want::SomeVariant => "a variant".to_string(),
    }
}

/// How an id reads: its number on its own, the name the program gives it, and
/// `?N` when the program has no such thing.
fn id_text(names: Option<&Program>, index: u32, found: Option<&str>) -> String {
    match (names, found) {
        (None, _) => index.to_string(),
        (Some(_), Some(name)) => name.to_string(),
        (Some(_), None) => format!("?{index}"),
    }
}

/// How a function reads in a message.
fn func_text(names: Option<&Program>, id: FuncId) -> String {
    let found = names.and_then(|program| program.function(id));
    id_text(names, id.index(), found.map(|func| func.name.as_str()))
}

/// How a variant reads in a message.
fn variant_text(names: Option<&Program>, id: VariantId) -> String {
    let found = names.and_then(|program| program.variant(id));
    id_text(names, id.index(), found.map(|def| def.name.as_str()))
}

/// How a constructor of a variant reads in a message.
fn ctor_text(names: Option<&Program>, variant: VariantId, ctor: u32) -> String {
    let found = names
        .and_then(|program| program.variant(variant))
        .and_then(|def| def.ctor(ctor));
    id_text(names, ctor, found.map(|def| def.name.as_str()))
}

/// How a layout reads in a message.
fn layout_text(names: Option<&Program>, id: LayoutId) -> String {
    let found = names.and_then(|program| program.layout(id));
    id_text(names, id.index(), found.map(|def| def.name.as_str()))
}

/// How an export reads in a message.
fn export_text(names: Option<&Program>, index: u32) -> String {
    let found = names.and_then(|program| program.exports.get(index as usize));
    id_text(names, index, found.map(|export| export.name.as_str()))
}

/// How a symbol reads in a message.
fn symbol_text(names: Option<&Program>, id: SymbolId) -> String {
    let found = names.and_then(|program| program.symbol(id));
    id_text(names, id.index(), found.map(|symbol| symbol.name.as_str()))
}

/// How the cycle of a function reads in a message.
fn cycle_name(cycle: Option<u32>) -> String {
    match cycle {
        Some(number) => format!("cycle {number}"),
        None => "no cycle".to_string(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The successors of a diamond: one block that splits and joins again.
    fn diamond() -> Vec<Vec<usize>> {
        vec![vec![1, 2], vec![3], vec![3], Vec::new()]
    }

    #[test]
    fn a_block_dominates_itself_and_what_hangs_below_it() {
        let dom = Dominators::of(&diamond());
        assert!(dom.dominates(0, 0));
        assert!(dom.dominates(0, 3));
        assert!(dom.dominates(0, 1));
        assert!(!dom.dominates(1, 3));
        assert!(!dom.dominates(1, 2));
        assert!(!dom.dominates(3, 0));
    }

    #[test]
    fn a_block_the_entry_does_not_reach_dominates_nothing() {
        // Block 2 goes to block 1, and nothing goes to block 2.
        let dom = Dominators::of(&[vec![1], Vec::new(), vec![1]]);
        assert!(dom.reaches(0));
        assert!(dom.reaches(1));
        assert!(!dom.reaches(2));
        assert!(!dom.dominates(2, 1));
        assert!(dom.dominates(0, 1));
    }

    #[test]
    fn the_header_of_a_loop_dominates_its_body() {
        // 0 -> 1, 1 -> 2 and 1 -> 3, 2 -> 1.
        let dom = Dominators::of(&[vec![1], vec![2, 3], vec![1], Vec::new()]);
        assert!(dom.dominates(1, 2));
        assert!(dom.dominates(1, 3));
        assert!(!dom.dominates(2, 1));
        assert!(!dom.dominates(2, 3));
    }

    #[test]
    fn a_chain_of_many_blocks_does_not_use_the_rust_stack() {
        let count = 50_000;
        let mut edges: Vec<Vec<usize>> = Vec::with_capacity(count);
        for index in 1..count {
            edges.push(vec![index]);
        }
        edges.push(Vec::new());
        let dom = Dominators::of(&edges);
        assert!(dom.dominates(0, count - 1));
        assert!(dom.dominates(count - 2, count - 1));
        assert!(!dom.dominates(count - 1, 0));
    }

    #[test]
    fn a_graph_without_a_cycle_has_no_node_on_one() {
        assert_eq!(on_a_cycle(&diamond()), vec![false, false, false, false]);
        assert_eq!(on_a_cycle(&[]), Vec::<bool>::new());
    }

    #[test]
    fn a_node_that_holds_itself_is_on_a_cycle() {
        assert_eq!(on_a_cycle(&[vec![0]]), vec![true]);
    }

    #[test]
    fn only_the_nodes_of_a_cycle_are_on_it() {
        // 0 holds 1, 1 holds 2, 2 holds 1: the cycle is 1 and 2.
        assert_eq!(
            on_a_cycle(&[vec![1], vec![2], vec![1]]),
            vec![false, true, true]
        );
    }

    #[test]
    fn an_edge_to_a_node_that_is_not_there_is_left_out() {
        // The graph builders drop such an edge, and nothing here reads past
        // the end of its lists.
        assert_eq!(on_a_cycle(&[vec![0], Vec::new()]), vec![true, false]);
    }
}
