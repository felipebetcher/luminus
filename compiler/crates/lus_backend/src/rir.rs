//! The runtime IR (m5.md A2): what is left of a program once everything erased
//! is gone. It is first order, monomorphic, and in SSA form with block
//! parameters.
//!
//! A record is its fields: the RIR has no record values, only leaves. Struct
//! layouts exist for memory alone.

use std::collections::BTreeMap;
use std::num::NonZeroU32;

pub mod build;
pub mod parse;
pub mod print;
pub mod verify;

/// Makes one `NonZeroU32` newtype for each name it is given. The number is the
/// index plus one, so zero is free for the niche.
macro_rules! define_id {
    ($($(#[$note:meta])* $name:ident),+ $(,)?) => {
        $(
            $(#[$note])*
            #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
            pub struct $name(NonZeroU32);

            impl $name {
                /// The id of the thing that sits at `index` in its vector.
                pub fn new(index: u32) -> Self {
                    // A program never has `u32::MAX` of anything, so the
                    // saturation below is not reachable; it only keeps this
                    // total.
                    let number = index.saturating_add(1);
                    $name(NonZeroU32::new(number).unwrap_or(NonZeroU32::MAX))
                }

                /// The index of the thing in its vector.
                pub fn index(self) -> u32 {
                    self.0.get() - 1
                }
            }
        )+
    };
}

define_id! {
    /// A function of the program.
    FuncId,
    /// A block of one function. It indexes `Function::blocks`.
    BlockId,
    /// A value of one function. Values are numbered inside their function.
    ValueId,
    /// A variant type of the program.
    VariantId,
    /// A layout of the program: a leaf or a struct.
    LayoutId,
    /// A C function the program calls.
    SymbolId,
    /// A string constant of the program.
    StringId,
}

/// How many leaves one layout may hold. A deeper or wider layout is refused,
/// so that a file written by hand cannot make the reader run out of time.
const LEAF_LIMIT: usize = 4096;

/// How deep the walk over a layout goes. A layout that holds itself hits this
/// limit instead of running forever.
const DEPTH_LIMIT: usize = 64;

/// How many steps the walk over a layout takes. A layout that shares its parts
/// has more paths than nodes, so the path count is bounded too.
const STEP_LIMIT: usize = LEAF_LIMIT * DEPTH_LIMIT;

/// A runtime type: a machine word, an address, a code address, or a variant.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum Ty {
    /// A 64 bit machine integer.
    I64,
    /// An address in memory.
    Ptr,
    /// The address of a function.
    Code,
    /// A value of a variant type.
    Variant(VariantId),
}

/// A type with two constructors or more. It is a value, made by `Make` and
/// taken apart by the `Switch` that ends a block.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct VariantDef {
    /// What the variant is called in the text form.
    pub name: String,
    /// Its constructors, in order. The number of a constructor is its index.
    pub ctors: Vec<CtorDef>,
}

/// One constructor of a variant and the leaves it holds.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct CtorDef {
    /// What the constructor is called in the text form.
    pub name: String,
    /// The leaves it holds, in order.
    pub fields: Vec<Ty>,
}

/// What a place in memory holds. A nested record stays nested, so a struct is
/// laid out as the C compiler of the target lays it out.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Layout {
    /// One scalar or one variant.
    Leaf(Ty),
    /// A C struct: its fields in the order they are declared.
    Struct {
        /// What the struct is called in the text form.
        name: String,
        /// Its fields, in order.
        fields: Vec<LayoutId>,
    },
}

/// A C function the program calls, with the C types it takes and gives back.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Symbol {
    /// The name the linker sees.
    pub name: String,
    /// What it takes.
    pub params: Vec<CType>,
    /// What it gives back, if anything.
    pub result: Option<CType>,
}

/// A type that crosses the C boundary: one leaf, or a struct by value.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum CType {
    /// One scalar or variant.
    Leaf(Ty),
    /// A struct by value, built from its leaves in order.
    Struct(LayoutId),
}

/// What a proof gave about a function and its parameters. Everything is off
/// until a proof turns it on (M6).
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct FunctionFacts {
    /// The function returns on every input.
    pub total: bool,
    /// One entry for each parameter of the entry block.
    pub params: Vec<ParamFacts>,
}

/// What a proof gave about one parameter.
#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct ParamFacts {
    /// No other parameter points into what this one points at.
    pub noalias: bool,
    /// The function never writes through it.
    pub readonly: bool,
    /// It is never the null address.
    pub nonnull: bool,
    /// How many bytes from it may be read. Zero says nothing.
    pub dereferenceable: u64,
}

/// One function: its blocks in order, the first of them the entry.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Function {
    /// What the function is called in the text form.
    pub name: String,
    /// The leaves it gives back.
    pub results: Vec<Ty>,
    /// Its blocks. `blocks[0]` is the entry and its parameters are the
    /// function's.
    pub blocks: Vec<Block>,
    /// The recursion cycle it belongs to. Functions of one cycle share a
    /// number and a calling convention.
    pub cycle: Option<u32>,
    /// What a proof gave about it.
    pub facts: FunctionFacts,
}

/// One block: its parameters, its instructions, and how it ends.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Block {
    /// The values the block takes, with their types. Block parameters are the
    /// only merge.
    pub params: Vec<(ValueId, Ty)>,
    /// What it does, in order.
    pub insts: Vec<Inst>,
    /// Where it goes.
    pub end: End,
}

/// One instruction: the values it defines and what it does.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Inst {
    /// The values it defines, in order.
    pub results: Vec<ValueId>,
    /// What it does.
    pub op: Op,
}

/// What one instruction does.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Op {
    /// A 64 bit constant.
    ConstI64(u64),
    /// The null address.
    ConstNull,
    /// The address of a string constant.
    ConstString(StringId),
    /// The address of a function.
    ConstCode(FuncId),
    /// The size in bytes of a layout, on the target.
    SizeOf(LayoutId),
    /// `a + b`, with `no_wrap` when a proof says it does not wrap.
    Add {
        /// The left operand.
        a: ValueId,
        /// The right operand.
        b: ValueId,
        /// A proof says the sum fits.
        no_wrap: bool,
    },
    /// `a - b`, with `no_wrap` when a proof says it does not wrap.
    Sub {
        /// The left operand.
        a: ValueId,
        /// The right operand.
        b: ValueId,
        /// A proof says the difference fits.
        no_wrap: bool,
    },
    /// `a * b`, with `no_wrap` when a proof says it does not wrap.
    Mul {
        /// The left operand.
        a: ValueId,
        /// The right operand.
        b: ValueId,
        /// A proof says the product fits.
        no_wrap: bool,
    },
    /// `a >> by`, unsigned, by a constant.
    ShiftRight {
        /// What is shifted.
        a: ValueId,
        /// How far.
        by: u8,
    },
    /// `a + b` with the overflow: constructor 0 holds the sum, constructor 1
    /// holds nothing.
    AddChecked {
        /// The left operand.
        a: ValueId,
        /// The right operand.
        b: ValueId,
        /// The variant it gives back.
        option: VariantId,
    },
    /// `a * b` with the overflow, like `AddChecked`.
    MulChecked {
        /// The left operand.
        a: ValueId,
        /// The right operand.
        b: ValueId,
        /// The variant it gives back.
        option: VariantId,
    },
    /// `a < b`, unsigned: constructor 0 when it holds.
    Less {
        /// The left operand.
        a: ValueId,
        /// The right operand.
        b: ValueId,
        /// The variant it gives back.
        dec: VariantId,
    },
    /// `a == b`, on two `I64` or two `Ptr`: constructor 0 when it holds.
    Equal {
        /// The left operand.
        a: ValueId,
        /// The right operand.
        b: ValueId,
        /// The variant it gives back.
        dec: VariantId,
    },
    /// Makes a variant value from the leaves of one constructor.
    Make {
        /// The variant type.
        variant: VariantId,
        /// The number of the constructor.
        ctor: u32,
        /// Its leaves, in order.
        fields: Vec<ValueId>,
    },
    /// The address of one field of a struct in memory.
    FieldAddr {
        /// The address of the struct.
        base: ValueId,
        /// The struct layout. It has to be a `Struct`.
        of: LayoutId,
        /// The number of the field.
        field: u32,
    },
    /// The address of one element of an array in memory.
    ElemAddr {
        /// The address of the first element.
        base: ValueId,
        /// The layout of one element.
        of: LayoutId,
        /// Which element.
        index: ValueId,
        /// A proof says the element is inside the array.
        in_bounds: bool,
    },
    /// Reads one leaf from memory.
    Load {
        /// Where from.
        from: ValueId,
        /// What is read.
        ty: Ty,
    },
    /// Writes one leaf to memory.
    Store {
        /// Where to.
        to: ValueId,
        /// What is written.
        value: ValueId,
    },
    /// Calls a function of the program.
    Call {
        /// Which function.
        func: FuncId,
        /// Its arguments, one for each leaf it takes.
        args: Vec<ValueId>,
    },
    /// Calls through a code address.
    CallCode {
        /// The code address.
        code: ValueId,
        /// What the callee takes.
        params: Vec<Ty>,
        /// What the callee gives back.
        results: Vec<Ty>,
        /// The arguments.
        args: Vec<ValueId>,
    },
    /// Calls a C function. A struct result gives the leaves of the struct.
    CallSymbol {
        /// Which symbol.
        symbol: SymbolId,
        /// The arguments, in the C types of the symbol.
        args: Vec<CArg>,
    },
}

/// One argument of a `CallSymbol`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum CArg {
    /// One leaf.
    Leaf(ValueId),
    /// A struct, built from its leaves in order.
    Struct(LayoutId, Vec<ValueId>),
}

/// How a block ends.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum End {
    /// Goes to another block of the same function.
    Jump {
        /// Where to.
        to: BlockId,
        /// What the block takes.
        args: Vec<ValueId>,
    },
    /// Takes a variant apart: each arm names a constructor and the block that
    /// takes its fields.
    Switch {
        /// The variant value.
        on: ValueId,
        /// The arms, by the number of the constructor. A constructor a proof
        /// ruled out has no arm.
        arms: Vec<(u32, BlockId)>,
    },
    /// Leaves the function with its results.
    Return(Vec<ValueId>),
    /// A call in tail position, inside one recursion cycle. It is a jump.
    TailCall {
        /// Which function.
        func: FuncId,
        /// Its arguments.
        args: Vec<ValueId>,
    },
    /// A proof says control never gets here.
    Unreachable,
}

/// A whole program: everything the emitter reads.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Program {
    /// The variant types, by id.
    pub variants: Vec<VariantDef>,
    /// The layouts, by id.
    pub layouts: Vec<Layout>,
    /// The C functions, by id.
    pub symbols: Vec<Symbol>,
    /// The string constants as written, by id. The emitter adds the final 0.
    pub strings: Vec<Vec<u8>>,
    /// The functions, by id.
    pub functions: Vec<Function>,
    /// Where the program starts. It takes nothing and returns nothing.
    pub main: Option<FuncId>,
}

impl Program {
    /// An empty program.
    pub fn new() -> Self {
        Program::default()
    }

    /// The variant of an id, or `None` when no variant has it.
    pub fn variant(&self, id: VariantId) -> Option<&VariantDef> {
        self.variants.get(id.index() as usize)
    }

    /// The layout of an id, or `None` when no layout has it.
    pub fn layout(&self, id: LayoutId) -> Option<&Layout> {
        self.layouts.get(id.index() as usize)
    }

    /// The symbol of an id, or `None` when no symbol has it.
    pub fn symbol(&self, id: SymbolId) -> Option<&Symbol> {
        self.symbols.get(id.index() as usize)
    }

    /// The bytes of a string constant, or `None` when no string has that id.
    pub fn string(&self, id: StringId) -> Option<&[u8]> {
        self.strings.get(id.index() as usize).map(Vec::as_slice)
    }

    /// The function of an id, or `None` when no function has it.
    pub fn function(&self, id: FuncId) -> Option<&Function> {
        self.functions.get(id.index() as usize)
    }

    /// The leaves a layout holds, in order. A layout that holds itself, or one
    /// past the limits of `LEAF_LIMIT` and `DEPTH_LIMIT`, gives `None`.
    pub fn layout_leaves(&self, id: LayoutId) -> Option<Vec<Ty>> {
        let mut leaves = Vec::new();
        // The walk keeps its own stack: a layout that holds itself must hit a
        // limit, never the bottom of the Rust stack.
        let mut stack: Vec<(LayoutId, usize)> = vec![(id, 0)];
        let mut steps = 0usize;
        while let Some(&(current, index)) = stack.last() {
            steps += 1;
            if steps > STEP_LIMIT {
                return None;
            }
            match self.layout(current)? {
                Layout::Leaf(ty) => {
                    if leaves.len() >= LEAF_LIMIT {
                        return None;
                    }
                    leaves.push(*ty);
                    stack.pop();
                }
                Layout::Struct { fields, .. } => match fields.get(index) {
                    None => {
                        stack.pop();
                    }
                    Some(&field) => {
                        if let Some(top) = stack.last_mut() {
                            top.1 = index + 1;
                        }
                        if stack.len() >= DEPTH_LIMIT {
                            return None;
                        }
                        stack.push((field, 0));
                    }
                },
            }
        }
        Some(leaves)
    }

    /// The leaves a C type holds, in order.
    pub fn ctype_leaves(&self, ctype: CType) -> Option<Vec<Ty>> {
        match ctype {
            CType::Leaf(ty) => Some(vec![ty]),
            CType::Struct(id) => self.layout_leaves(id),
        }
    }

    /// The types of the values an instruction defines. An id it names that no
    /// definition has gives `None`.
    pub fn op_result_types(&self, op: &Op) -> Option<Vec<Ty>> {
        let one = |ty: Ty| Some(vec![ty]);
        match op {
            Op::ConstI64(_) | Op::SizeOf(_) => one(Ty::I64),
            Op::ConstNull | Op::ConstString(_) => one(Ty::Ptr),
            Op::ConstCode(_) => one(Ty::Code),
            Op::Add { .. } | Op::Sub { .. } | Op::Mul { .. } | Op::ShiftRight { .. } => {
                one(Ty::I64)
            }
            Op::AddChecked { option, .. } | Op::MulChecked { option, .. } => {
                one(Ty::Variant(*option))
            }
            Op::Less { dec, .. } | Op::Equal { dec, .. } => one(Ty::Variant(*dec)),
            Op::Make { variant, .. } => one(Ty::Variant(*variant)),
            Op::FieldAddr { .. } | Op::ElemAddr { .. } => one(Ty::Ptr),
            Op::Load { ty, .. } => one(*ty),
            Op::Store { .. } => Some(Vec::new()),
            Op::Call { func, .. } => self.function(*func).map(|func| func.results.clone()),
            Op::CallCode { results, .. } => Some(results.clone()),
            Op::CallSymbol { symbol, .. } => match self.symbol(*symbol)?.result {
                None => Some(Vec::new()),
                Some(ctype) => self.ctype_leaves(ctype),
            },
        }
    }

    /// How many values an instruction defines, or `None` when an id it names
    /// has no definition.
    pub fn op_result_count(&self, op: &Op) -> Option<usize> {
        self.op_result_types(op).map(|types| types.len())
    }

    /// The type of every value a function defines, by the number of the value.
    /// A value whose instruction names an unknown id is left out.
    pub fn value_types(&self, func: &Function) -> BTreeMap<u32, Ty> {
        let mut types = BTreeMap::new();
        for block in &func.blocks {
            for &(value, ty) in &block.params {
                types.insert(value.index(), ty);
            }
            for inst in &block.insts {
                let Some(results) = self.op_result_types(&inst.op) else {
                    continue;
                };
                for (value, ty) in inst.results.iter().zip(results) {
                    types.insert(value.index(), ty);
                }
            }
        }
        types
    }
}

impl VariantDef {
    /// The constructor of a number, or `None` when the variant has no such
    /// constructor.
    pub fn ctor(&self, number: u32) -> Option<&CtorDef> {
        self.ctors.get(number as usize)
    }

    /// The number of the constructor of a name, or `None` when the variant has
    /// none.
    pub fn ctor_number(&self, name: &str) -> Option<u32> {
        let found = self.ctors.iter().position(|ctor| ctor.name == name)?;
        u32::try_from(found).ok()
    }
}

impl Function {
    /// The block of an id, or `None` when the function has no such block.
    pub fn block(&self, id: BlockId) -> Option<&Block> {
        self.blocks.get(id.index() as usize)
    }

    /// The entry block, or `None` when the function has no block at all.
    pub fn entry(&self) -> Option<&Block> {
        self.blocks.first()
    }

    /// The parameters of the function: those of its entry block.
    pub fn params(&self) -> &[(ValueId, Ty)] {
        match self.blocks.first() {
            Some(block) => &block.params,
            None => &[],
        }
    }
}

impl Layout {
    /// The name of a struct layout, or `None` for a leaf.
    pub fn name(&self) -> Option<&str> {
        match self {
            Layout::Leaf(_) => None,
            Layout::Struct { name, .. } => Some(name),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn an_id_keeps_its_index() {
        for index in [0u32, 1, 7, 1000, u32::MAX - 1] {
            assert_eq!(ValueId::new(index).index(), index);
        }
    }

    #[test]
    fn an_id_is_four_bytes_and_an_option_of_one_too() {
        assert_eq!(size_of::<FuncId>(), 4);
        assert_eq!(size_of::<Option<FuncId>>(), 4);
    }

    #[test]
    fn a_reader_of_an_unknown_id_gives_none() {
        let program = Program::new();
        assert!(program.variant(VariantId::new(0)).is_none());
        assert!(program.layout(LayoutId::new(3)).is_none());
        assert!(program.symbol(SymbolId::new(0)).is_none());
        assert!(program.string(StringId::new(1)).is_none());
        assert!(program.function(FuncId::new(9)).is_none());
    }

    /// A program with `Pair = struct { i64, Node }` and `Node = struct { i64,
    /// ptr }`, so that the leaves of `Pair` come from two levels.
    fn nested() -> Program {
        let mut program = Program::new();
        program.layouts = vec![
            Layout::Leaf(Ty::I64),
            Layout::Leaf(Ty::Ptr),
            Layout::Struct {
                name: "Node".to_string(),
                fields: vec![LayoutId::new(0), LayoutId::new(1)],
            },
            Layout::Struct {
                name: "Pair".to_string(),
                fields: vec![LayoutId::new(0), LayoutId::new(2)],
            },
        ];
        program
    }

    #[test]
    fn the_leaves_of_a_layout_come_out_in_order() {
        let program = nested();
        assert_eq!(
            program.layout_leaves(LayoutId::new(3)),
            Some(vec![Ty::I64, Ty::I64, Ty::Ptr])
        );
        assert_eq!(program.layout_leaves(LayoutId::new(0)), Some(vec![Ty::I64]));
    }

    #[test]
    fn a_layout_that_holds_itself_gives_none() {
        let mut program = Program::new();
        program.layouts = vec![Layout::Struct {
            name: "Loop".to_string(),
            fields: vec![LayoutId::new(0)],
        }];
        assert_eq!(program.layout_leaves(LayoutId::new(0)), None);
    }

    #[test]
    fn a_layout_that_doubles_at_every_level_gives_none() {
        // Sixty levels of `struct { A, A }` have more paths than the walk may
        // take, and the step limit stops it.
        let mut program = Program::new();
        program.layouts.push(Layout::Leaf(Ty::I64));
        for level in 1..60u32 {
            let below = LayoutId::new(level - 1);
            program.layouts.push(Layout::Struct {
                name: format!("L{level}"),
                fields: vec![below, below],
            });
        }
        assert_eq!(program.layout_leaves(LayoutId::new(59)), None);
    }

    #[test]
    fn an_empty_struct_has_no_leaf() {
        let mut program = Program::new();
        program.layouts.push(Layout::Struct {
            name: "Unit".to_string(),
            fields: Vec::new(),
        });
        assert_eq!(program.layout_leaves(LayoutId::new(0)), Some(Vec::new()));
    }

    #[test]
    fn the_results_of_an_op_follow_from_the_op() {
        let program = Program::new();
        assert_eq!(
            program.op_result_types(&Op::ConstI64(3)),
            Some(vec![Ty::I64])
        );
        assert_eq!(program.op_result_types(&Op::ConstNull), Some(vec![Ty::Ptr]));
        assert_eq!(
            program.op_result_types(&Op::Store {
                to: ValueId::new(0),
                value: ValueId::new(1)
            }),
            Some(Vec::new())
        );
        assert_eq!(
            program.op_result_types(&Op::Load {
                from: ValueId::new(0),
                ty: Ty::Code
            }),
            Some(vec![Ty::Code])
        );
    }

    #[test]
    fn the_results_of_a_call_come_from_the_callee() {
        let mut program = Program::new();
        program.functions.push(Function {
            name: "two".to_string(),
            results: vec![Ty::I64, Ty::Ptr],
            blocks: Vec::new(),
            cycle: None,
            facts: FunctionFacts::default(),
        });
        let call = Op::Call {
            func: FuncId::new(0),
            args: Vec::new(),
        };
        assert_eq!(program.op_result_count(&call), Some(2));
        let missing = Op::Call {
            func: FuncId::new(1),
            args: Vec::new(),
        };
        assert_eq!(program.op_result_count(&missing), None);
    }

    #[test]
    fn a_symbol_with_a_struct_result_gives_its_leaves() {
        let mut program = nested();
        program.symbols.push(Symbol {
            name: "make_node".to_string(),
            params: Vec::new(),
            result: Some(CType::Struct(LayoutId::new(2))),
        });
        let call = Op::CallSymbol {
            symbol: SymbolId::new(0),
            args: Vec::new(),
        };
        assert_eq!(program.op_result_types(&call), Some(vec![Ty::I64, Ty::Ptr]));
    }

    #[test]
    fn a_ctor_is_found_by_name_and_by_number() {
        let def = VariantDef {
            name: "Dec".to_string(),
            ctors: vec![
                CtorDef {
                    name: "yes".to_string(),
                    fields: Vec::new(),
                },
                CtorDef {
                    name: "no".to_string(),
                    fields: Vec::new(),
                },
            ],
        };
        assert_eq!(def.ctor_number("no"), Some(1));
        assert_eq!(def.ctor_number("maybe"), None);
        assert_eq!(def.ctor(0).map(|ctor| ctor.name.as_str()), Some("yes"));
        assert!(def.ctor(2).is_none());
    }
}
