//! The verifier of the runtime IR. It runs on every program before it is
//! emitted, and it reports every error it finds, never the first one only.
//!
//! The order is fixed: the variants, the layouts, the symbols and `main`
//! first, then the functions in order, each by its blocks in order, each block
//! by its parameters, its instructions in order, and how it ends.
//!
//! What each instruction wants of its operands. The type of the values an
//! instruction defines is `Program::op_result_types`, which this file only
//! reads:
//!
//! | op | its operands |
//! |---|---|
//! | `const`, `null`, `string`, `sizeof` | nothing; the id it names exists |
//! | `code` | a function the program has, and one with no `cycle`: a code address is always called with the plain convention |
//! | `add`, `sub`, `mul` | two `i64` |
//! | `shr` | one `i64`, by less than 64 |
//! | `add checked`, `mul checked` | two `i64`; a variant of exactly two constructors, the first with one `i64` field and the second with none |
//! | `less` | two `i64`; a variant with exactly two constructors, neither with fields |
//! | `equal` | two `i64` or two `ptr`; the same variant as `less` |
//! | `make` | one value for each field of the constructor, of its type; the constructor of a niche that holds the address is not made from `null`, which reads back as the other one |
//! | `fieldaddr` | a `ptr` base, a `Struct` layout, a field it has |
//! | `elemaddr` | a `ptr` base, any layout, an `i64` index |
//! | `load` | a `ptr` |
//! | `store` | a `ptr`, and any value |
//! | `slot` | a layout the program has |
//! | `alloca` | a layout the program has, an `i64` count |
//! | `call` | one argument for each parameter of the callee, of its type |
//! | `callcode` | a `code` callee, one argument for each of its `params`, of its type |
//! | `callsymbol` | one argument for each parameter of the symbol, of the kind its `CType` says |
//!
//! Every `CArg` against every `CType`: a `Leaf` against a `Leaf` is a value of
//! that type, against a `ConstPtr` a value of `ptr`, against an `Int` a value
//! of `i64`, which the emitter truncates,
//! and against a `Struct` it is wrong; a `Struct` against a `Struct` names the
//! very layout of the parameter and holds exactly the leaves of that layout, in
//! order, and against a `Leaf` or an `Int` it is wrong.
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
//! `VARIANT_DEPTH_LIMIT` levels deep and holds at most `VARIANT_SCALAR_LIMIT`
//! scalars, the limits the emitter enforces, each reported at the outermost
//! variant, the depth before the count; and no C type of a
//! symbol holds a code address, straight, in the struct it names, or in a
//! field of a constructor of a variant it holds, however deep. A variant
//! crosses as its tag and the leaves of its largest constructor, so a `Code` in
//! any constructor reaches C just as a field of a struct does.
//! A function of the program is called with the plain convention
//! of the emitter, C calls what it is given with its own, and LLVM makes a call
//! under the wrong convention undefined, silently.
//!
//! An address of the stack does not outlive what it points at. The address a
//! `slot` gives, and every address and variant made from it, reaches no
//! `return` and no `tailcall`: the slot dies with the call, and a `musttail`
//! callee may not see the frame it replaces. The address an `alloca` gives,
//! and every one made from it, reaches no `return`, no `tailcall`, no `store`
//! as the value written, and no block the block of the `alloca` does not
//! strictly dominate, through a `jump` or the arm of a `switch`: the stack is
//! restored where control leaves the blocks that block dominates, and again
//! before that block runs a second time. "Made from it" is followed through
//! `fieldaddr`, `elemaddr`, `make`, block parameters, the fields of an arm
//! of a `switch` that are an address or a variant, the address or variant a
//! call gives back when an argument holds one, and the address or variant a
//! `load` reads through any address of the stack, which may be the address
//! of a slot stored there: it is taken as one.
//!
//! A value is visible in the block that defines it, after its definition, and
//! in every block that block dominates. The dominators come from the iterative
//! algorithm of Cooper, Harvey and Kennedy over a reverse postorder; nothing
//! here recurses on the Rust stack. A block the entry does not reach is an
//! error of its own, and nothing inside it is checked further.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use super::{
    BlockId, CArg, CType, End, FuncId, Function, Lay, LayoutId, LeavesError, Op, Program, StringId,
    SymbolId, Ty, ValueId, VariantDef, VariantId,
};

/// How deep one variant may nest inside another. The variant itself is level
/// one, and the emitter enforces the same limit.
pub const VARIANT_DEPTH_LIMIT: u32 = 64;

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
    /// The variant has fewer than two constructors.
    TooFewCtors(VariantId),
    /// The variant holds itself by value, straight or through another.
    VariantHoldsItself(VariantId),
    /// The variant nests deeper than `VARIANT_DEPTH_LIMIT`.
    VariantTooDeep(VariantId),
    /// The variant holds more scalars than `VARIANT_SCALAR_LIMIT`.
    VariantTooBig(VariantId),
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
    /// `less` or `equal` names a variant that is no decision.
    NotADecision(VariantId),
    /// A checked operation names a variant that is no option.
    NotAnOption(VariantId),
    /// A shift by 64 or more, which no machine word has.
    ShiftTooFar(u8),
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
    /// An address of the stack reaches a place where what it points at is
    /// gone.
    StackEscapes {
        /// The value that holds the address.
        value: ValueId,
        /// Where it goes.
        by: Escape,
    },
    /// The constructor of a niche variant that holds the address is made from
    /// `null`, which is the other constructor.
    NullInNiche(VariantId),
    /// A struct that crosses to C holds more leaves than
    /// [`crate::rir::MOST_LEAVES`].
    TooManyLeaves(LayoutId),
    /// `main` takes something or gives something back.
    MainIsNotEmpty {
        /// How many leaves it takes.
        params: usize,
        /// How many it gives back.
        results: usize,
    },
}

/// Where an address of the stack goes that it may not.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Escape {
    /// Out of the function by a `return`.
    Return,
    /// Into the callee of a `tailcall`.
    TailCall,
    /// Into memory, as the value a `store` writes.
    Store,
    /// Into a block the block of its `alloca` does not strictly dominate.
    Jump(BlockId),
}

/// What a place wants of the value that is used there.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Want {
    /// This very type.
    Is(Ty),
    /// An `i64` or a `ptr`, the two that `equal` compares.
    IntOrAddress,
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
    check_main(program, &mut errors);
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
        Lay::Struct(id) => {
            if program.layout(*id).is_none() {
                report(errors, at, RirErrorKind::UnknownLayout(*id));
            }
        }
        Lay::Array { .. } => {}
    }
}

// ---- the declarations of a program ----------------------------------------

/// The variants: two constructors or more, known field types, and none that
/// holds itself.
fn check_variants(program: &Program, errors: &mut Vec<RirError>) {
    let edges = variant_edges(program);
    let cycles = on_a_cycle(&edges);
    let sizes = variant_sizes(program, &edges);
    let at = Place::program();
    for (index, def) in program.variants.iter().enumerate() {
        let id = VariantId::new(as_index(index));
        if def.ctors.len() < 2 {
            report(errors, at, RirErrorKind::TooFewCtors(id));
        }
        for ctor in &def.ctors {
            for &field in &ctor.fields {
                check_ty(program, field, at, errors);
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
        if size.scalars > VARIANT_SCALAR_LIMIT {
            report(errors, at, RirErrorKind::VariantTooBig(id));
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
    let at = Place::program();
    match ctype {
        CType::Int | CType::ConstPtr => {}
        CType::Leaf(ty) => check_ty(program, ty, at, errors),
        CType::Struct(id) => {
            if program.layout(id).is_none() {
                report(errors, at, RirErrorKind::UnknownLayout(id));
            } else if let Err(LeavesError::TooMany(_)) = program.layout_leaves(id) {
                report(errors, at, RirErrorKind::TooManyLeaves(id));
            }
        }
    }
    if holds_code(program, ctype) {
        report(errors, at, RirErrorKind::CodeCrossesToC { symbol, place });
    }
}

/// One thing the walk for a code address still has to look into.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Held {
    /// One leaf: a scalar, or a variant to be taken apart.
    Leaf(Ty),
    /// One struct, to be taken apart field by field.
    Struct(LayoutId),
}

/// True when a C type holds a code address: as its own leaf, as a leaf of the
/// struct it names, or in a field of a constructor of a variant it holds,
/// however deep. A variant crosses as its tag and the leaves of its largest
/// constructor (lang.md 5), so a `Code` in any constructor reaches C.
fn holds_code(program: &Program, ctype: CType) -> bool {
    let mut stack = match ctype {
        CType::Int | CType::ConstPtr => return false,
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
            Held::Leaf(Ty::Code) => return true,
            Held::Leaf(Ty::I64 | Ty::Ptr) => {}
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
                        Lay::Leaf(ty) => stack.push(Held::Leaf(*ty)),
                        Lay::Struct(id) => stack.push(Held::Struct(*id)),
                        Lay::Array { .. } => {}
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
                    Lay::Leaf(_) | Lay::Array { .. } => None,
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
    check_stack(&body, errors);
}

/// The facts of a function: one for each parameter or none at all, and only on
/// an address.
fn check_facts(function: &Function, at: Place, errors: &mut Vec<RirError>) {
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
        let says_something =
            fact.noalias || fact.readonly || fact.nonnull || fact.dereferenceable != 0;
        let Some(&(_, ty)) = params.get(index) else {
            continue;
        };
        if says_something && ty != Ty::Ptr {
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
            let mut next = Vec::new();
            match &block.end {
                End::Jump { to, .. } => next.push(to.index() as usize),
                End::Switch { arms, .. } => {
                    for (_, block) in arms {
                        next.push(block.index() as usize);
                    }
                }
                End::Return(_) | End::TailCall { .. } | End::Unreachable => {}
            }
            next.retain(|index| *index < count);
            next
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
        Want::IntOrAddress => ty == Ty::I64 || ty == Ty::Ptr,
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
        Op::ConstString(id) => {
            if body.program.string(*id).is_none() {
                report(errors, at, RirErrorKind::UnknownString(*id));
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
        Op::Add { a, b, .. } | Op::Sub { a, b, .. } | Op::Mul { a, b, .. } => {
            body.read(*a, int, site, errors);
            body.read(*b, int, site, errors);
        }
        Op::ShiftRight { a, by } => {
            body.read(*a, int, site, errors);
            if *by >= 64 {
                report(errors, at, RirErrorKind::ShiftTooFar(*by));
            }
        }
        Op::AddChecked { a, b, option } | Op::MulChecked { a, b, option } => {
            body.read(*a, int, site, errors);
            body.read(*b, int, site, errors);
            if let Some(def) = body.variant(*option, site, errors)
                && !is_option(def)
            {
                report(errors, at, RirErrorKind::NotAnOption(*option));
            }
        }
        Op::Less { a, b, dec } => {
            body.read(*a, int, site, errors);
            body.read(*b, int, site, errors);
            check_decision(body, *dec, site, errors);
        }
        Op::Equal { a, b, dec } => {
            let first = body.read(*a, Some(Want::IntOrAddress), site, errors);
            // The second operand has the type of the first, and any of the two
            // when the first is not one of them.
            let want = match first {
                Some(ty) if ty == Ty::I64 || ty == Ty::Ptr => Want::Is(ty),
                _ => Want::IntOrAddress,
            };
            body.read(*b, Some(want), site, errors);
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
        Op::CallSymbol { symbol, args } => check_call_symbol(body, *symbol, args, site, errors),
    }
}

/// The variant of a `less` or an `equal`: two constructors, neither with
/// fields.
fn check_decision(body: &Body<'_>, id: VariantId, site: Site, errors: &mut Vec<RirError>) {
    if let Some(def) = body.variant(id, site, errors)
        && !is_decision(def)
    {
        report(errors, body.place(site), RirErrorKind::NotADecision(id));
    }
}

/// True when a variant is a decision: two constructors, neither with fields.
fn is_decision(def: &VariantDef) -> bool {
    def.ctors.len() == 2 && def.ctors.iter().all(|ctor| ctor.fields.is_empty())
}

/// True when a variant is what a checked operation gives back: constructor 0
/// holds one `i64`, constructor 1 holds nothing.
fn is_option(def: &VariantDef) -> bool {
    let some = def.ctor(0).is_some_and(|ctor| ctor.fields == [Ty::I64]);
    let none = def.ctor(1).is_some_and(|ctor| ctor.fields.is_empty());
    def.ctors.len() == 2 && some && none
}

/// The arguments of a `callsymbol`: one for each parameter, in its C type, and
/// a struct built from exactly the leaves of its layout.
fn check_call_symbol(
    body: &Body<'_>,
    id: SymbolId,
    args: &[CArg],
    site: Site,
    errors: &mut Vec<RirError>,
) {
    let at = body.place(site);
    let Some(symbol) = body.program.symbol(id) else {
        report(errors, at, RirErrorKind::UnknownSymbol(id));
        return;
    };
    if args.len() != symbol.params.len() {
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
    for (index, (arg, param)) in args.iter().zip(&symbol.params).enumerate() {
        let number = as_index(index);
        match (arg, param.crossing()) {
            (CArg::Leaf(value), CType::Leaf(ty)) => {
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
            // A leaf where a struct crosses, a struct where a leaf or an `int`
            // crosses, and a struct of another layout are all the wrong kind.
            _ => report(errors, at, RirErrorKind::WrongCArg { param: number }),
        }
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

// ---- addresses of the stack -----------------------------------------------

/// Where the stack addresses a value may hold come from.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
struct Origins {
    /// It may hold the address of a `slot`.
    slot: bool,
    /// The blocks whose `alloca` it may hold an address of.
    allocas: BTreeSet<usize>,
}

impl Origins {
    /// True when it holds no stack address at all.
    fn is_empty(&self) -> bool {
        !self.slot && self.allocas.is_empty()
    }

    /// Adds what another value may hold, and says whether that added anything.
    fn join(&mut self, other: &Origins) -> bool {
        let before = (self.slot, self.allocas.len());
        self.slot |= other.slot;
        self.allocas.extend(other.allocas.iter().copied());
        before != (self.slot, self.allocas.len())
    }
}

/// True when a value of this type can hold an address: an address, or a
/// variant, whose fields may be addresses.
fn holds_address(ty: Ty) -> bool {
    matches!(ty, Ty::Ptr | Ty::Variant(_))
}

/// The type of each field of the constructor an arm of a `switch` takes, or
/// `None` when the value switched on is no variant the program has.
fn arm_fields(body: &Body<'_>, on: ValueId, ctor: u32) -> Option<Vec<Ty>> {
    let Some(Ty::Variant(id)) = body.types.get(&on.index()) else {
        return None;
    };
    let def = body.program.variant(*id)?;
    Some(def.ctor(ctor)?.fields.clone())
}

/// For each parameter of the block an arm of a `switch` goes to, whether it
/// can hold an address: its field is an address or a variant. An arm whose
/// fields are numbers gives no address to its block. A field that is not known
/// is taken as one that can, and the error about it is reported elsewhere.
fn arm_holds(body: &Body<'_>, on: ValueId, ctor: u32, to: BlockId) -> Vec<bool> {
    let count = body
        .function
        .block(to)
        .map_or(0, |block| block.params.len());
    let fields = arm_fields(body, on, ctor);
    (0..count)
        .map(|number| match &fields {
            Some(fields) => fields.get(number).is_none_or(|ty| holds_address(*ty)),
            None => true,
        })
        .collect()
}

/// The values a call reads, whatever the kind of call.
fn call_args(op: &Op) -> Option<Vec<ValueId>> {
    match op {
        Op::Call { args, .. } | Op::CallCode { args, .. } => Some(args.clone()),
        Op::CallSymbol { args, .. } => Some(
            args.iter()
                .flat_map(|arg| match arg {
                    CArg::Leaf(value) => vec![*value],
                    CArg::Struct(_, leaves) => leaves.clone(),
                })
                .collect(),
        ),
        _ => None,
    }
}

/// Which values of a function may hold an address of the stack, and from
/// where. An address made from one by `fieldaddr` or `elemaddr`, a variant
/// made with one, a block parameter given one, the field of an arm of a
/// `switch` on one when that field can hold an address, the address or
/// variant a call gives back when an argument holds one, and an address or a
/// variant read by `load` through an address of the stack all may. The sets
/// only grow, so the passes end.
fn stack_origins(body: &Body<'_>) -> BTreeMap<u32, Origins> {
    let function = body.function;
    let mut found: BTreeMap<u32, Origins> = BTreeMap::new();
    let get = |found: &BTreeMap<u32, Origins>, value: &ValueId| {
        found.get(&value.index()).cloned().unwrap_or_default()
    };
    // A result of a call is given what the arguments hold when it can hold an
    // address itself; the other results of the same call are numbers.
    let holds = |value: &ValueId| {
        body.types
            .get(&value.index())
            .is_none_or(|ty| holds_address(*ty))
    };
    let mut changed = true;
    while changed {
        changed = false;
        for (index, block) in function.blocks.iter().enumerate() {
            if !body.dom.reaches(index) {
                continue;
            }
            for inst in &block.insts {
                let made = match &inst.op {
                    Op::Slot(_) => Origins {
                        slot: true,
                        allocas: BTreeSet::new(),
                    },
                    Op::Alloca { .. } => Origins {
                        slot: false,
                        allocas: BTreeSet::from([index]),
                    },
                    Op::FieldAddr { base, .. } | Op::ElemAddr { base, .. } => get(&found, base),
                    Op::Make { fields, .. } => {
                        let mut all = Origins::default();
                        for field in fields {
                            all.join(&get(&found, field));
                        }
                        all
                    }
                    // The callee may give back the address it was given.
                    Op::Call { .. } | Op::CallCode { .. } | Op::CallSymbol { .. } => {
                        let mut all = Origins::default();
                        for arg in call_args(&inst.op).unwrap_or_default() {
                            all.join(&get(&found, &arg));
                        }
                        all
                    }
                    // Only the address of a slot can be stored as data, so an
                    // address or a variant read through the stack, from a
                    // slot or from an array, may hold the address of a slot.
                    Op::Load { from, ty, .. }
                        if holds_address(*ty) && !get(&found, from).is_empty() =>
                    {
                        Origins {
                            slot: true,
                            allocas: BTreeSet::new(),
                        }
                    }
                    _ => continue,
                };
                if made.is_empty() {
                    continue;
                }
                for value in inst.results.iter().filter(|value| holds(value)) {
                    changed |= found.entry(value.index()).or_default().join(&made);
                }
            }
            // What each block this one goes to is given, one entry for each
            // parameter.
            let given: Vec<(BlockId, Vec<Origins>)> = match &block.end {
                End::Jump { to, args } => {
                    vec![(*to, args.iter().map(|arg| get(&found, arg)).collect())]
                }
                End::Switch { on, arms } => {
                    let from = get(&found, on);
                    arms.iter()
                        .map(|(ctor, to)| {
                            let given = arm_holds(body, *on, *ctor, *to)
                                .into_iter()
                                .map(|can| {
                                    if can {
                                        from.clone()
                                    } else {
                                        Origins::default()
                                    }
                                })
                                .collect();
                            (*to, given)
                        })
                        .collect()
                }
                End::Return(_) | End::TailCall { .. } | End::Unreachable => Vec::new(),
            };
            for (to, values) in given {
                let Some(target) = function.block(to) else {
                    continue;
                };
                for ((param, _), mut from) in target.params.iter().zip(values) {
                    // An address that may not go there is reported where it
                    // goes, and is not followed further.
                    let there = to.index() as usize;
                    from.allocas
                        .retain(|block| *block != there && body.dom.dominates(*block, there));
                    if !from.is_empty() {
                        changed |= found.entry(param.index()).or_default().join(&from);
                    }
                }
            }
        }
    }
    found
}

/// Reports every address of the stack that reaches a place where what it
/// points at is gone: out of the function, into memory, or past the blocks
/// its `alloca` dominates.
fn check_stack(body: &Body<'_>, errors: &mut Vec<RirError>) {
    let function = body.function;
    let found = stack_origins(body);
    let origins = |value: &ValueId| found.get(&value.index());
    let escapes = |value: ValueId, by: Escape| RirErrorKind::StackEscapes { value, by };
    // An address of an `alloca` may go to a block only when the block of the
    // `alloca` strictly dominates it: anywhere else the stack is restored on
    // the way.
    let may_go = |from: &Origins, to: BlockId| {
        let to = to.index() as usize;
        from.allocas
            .iter()
            .all(|block| *block != to && body.dom.dominates(*block, to))
    };
    for (index, block) in function.blocks.iter().enumerate() {
        if !body.dom.reaches(index) {
            continue;
        }
        for (number, inst) in block.insts.iter().enumerate() {
            if let Op::Store { value, .. } = &inst.op
                && origins(value).is_some_and(|from| !from.allocas.is_empty())
            {
                let site = Site {
                    block: index,
                    order: number + 1,
                    inst: Some(as_index(number)),
                };
                report(errors, body.place(site), escapes(*value, Escape::Store));
            }
        }
        let site = Site {
            block: index,
            order: block.insts.len() + 1,
            inst: None,
        };
        let at = body.place(site);
        match &block.end {
            End::Return(values) | End::TailCall { args: values, .. } => {
                let by = match &block.end {
                    End::Return(_) => Escape::Return,
                    _ => Escape::TailCall,
                };
                for value in values {
                    if origins(value).is_some_and(|from| !from.is_empty()) {
                        report(errors, at, escapes(*value, by));
                    }
                }
            }
            End::Jump { to, args } => {
                for value in args {
                    if origins(value).is_some_and(|from| !may_go(from, *to)) {
                        report(errors, at, escapes(*value, Escape::Jump(*to)));
                    }
                }
            }
            End::Switch { on, arms } => {
                let Some(from) = origins(on) else {
                    continue;
                };
                for (ctor, to) in arms {
                    let takes = arm_holds(body, *on, *ctor, *to).contains(&true);
                    if takes && !may_go(from, *to) {
                        report(errors, at, escapes(*on, Escape::Jump(*to)));
                    }
                }
            }
            End::Unreachable => {}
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
        RirErrorKind::NotAnOption(id) => write!(
            out,
            "the variant {} is no option: two constructors, the first with one i64, the second with nothing",
            variant_text(names, *id)
        ),
        RirErrorKind::ShiftTooFar(by) => {
            write!(out, "a shift by {by} leaves nothing of a 64 bit word")
        }
        RirErrorKind::CtorTwice { variant, ctor } => write!(
            out,
            "this switch names the constructor {} of the variant {} twice",
            ctor_text(names, *variant, *ctor),
            variant_text(names, *variant)
        ),
        RirErrorKind::StackEscapes { value, by } => {
            write!(
                out,
                "v{} holds an address of the stack, and ",
                value.index()
            )?;
            match by {
                Escape::Return => out.write_str("it is returned past the frame it points into"),
                Escape::TailCall => out.write_str(
                    "it is handed to a tail call, which replaces the frame it points into",
                ),
                Escape::Store => out
                    .write_str("it is written to memory, where it would outlive what it points at"),
                Escape::Jump(to) => write!(
                    out,
                    "it goes to b{}, which the block of its `alloca` does not strictly dominate, so the stack is restored on the way",
                    to.index()
                ),
            }
        }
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
        Ty::Ptr => "a ptr".to_string(),
        Ty::Code => "a code address".to_string(),
        Ty::Variant(id) => format!("the variant {}", variant_text(names, id)),
    }
}

/// How what a place wants reads in a message.
fn want_text(names: Option<&Program>, want: Want) -> String {
    match want {
        Want::Is(ty) => ty_text(names, ty),
        Want::IntOrAddress => "an i64 or a ptr".to_string(),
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
