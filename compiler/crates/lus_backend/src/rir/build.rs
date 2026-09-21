//! A builder for the runtime IR: it makes a `Program` from Rust code without
//! anyone counting values by hand.
//!
//! It gives ids in the order the text form gives them, so that a program built
//! here prints and reads back as itself: a struct layout takes an id before
//! the leaves of its fields. Make the struct layouts first, then the leaf
//! layouts that only instructions name.

use super::{
    Block, CtorDef, End, FuncId, Function, FunctionFacts, Inst, Layout, LayoutId, Op, Program,
    Symbol, SymbolId, Ty, ValueId, VariantDef, VariantId,
};
use crate::rir::{BlockId, CType, StringId};

/// One field of a struct layout: a leaf type, or a layout already made.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Field {
    /// A scalar or a variant, which gets a `Layout::Leaf` of its own.
    Leaf(Ty),
    /// A layout that is already there.
    Layout(LayoutId),
}

/// Makes a program. Declarations come first, then the body of each function.
#[derive(Default)]
pub struct Builder {
    program: Program,
}

impl Builder {
    /// A builder for an empty program.
    pub fn new() -> Self {
        Builder::default()
    }

    /// Declares a variant type and gives back its id.
    pub fn variant(&mut self, name: &str, ctors: Vec<CtorDef>) -> VariantId {
        let id = VariantId::new(as_index(self.program.variants.len()));
        self.program.variants.push(VariantDef {
            name: name.to_string(),
            ctors,
        });
        id
    }

    /// The layout of one leaf type. The same type always gives the same id.
    pub fn leaf_layout(&mut self, ty: Ty) -> LayoutId {
        let found = self
            .program
            .layouts
            .iter()
            .position(|layout| *layout == Layout::Leaf(ty));
        match found {
            Some(index) => LayoutId::new(as_index(index)),
            None => {
                let id = LayoutId::new(as_index(self.program.layouts.len()));
                self.program.layouts.push(Layout::Leaf(ty));
                id
            }
        }
    }

    /// Declares a struct layout and gives back its id. The struct takes an id
    /// before the leaves of its fields, as the text form does.
    pub fn struct_layout(&mut self, name: &str, fields: &[Field]) -> LayoutId {
        let id = LayoutId::new(as_index(self.program.layouts.len()));
        self.program.layouts.push(Layout::Struct {
            name: name.to_string(),
            fields: Vec::new(),
        });
        let mut resolved = Vec::with_capacity(fields.len());
        for field in fields {
            resolved.push(match field {
                Field::Leaf(ty) => self.leaf_layout(*ty),
                Field::Layout(id) => *id,
            });
        }
        if let Some(Layout::Struct { fields, .. }) =
            self.program.layouts.get_mut(id.index() as usize)
        {
            *fields = resolved;
        }
        id
    }

    /// Declares a C function and gives back its id.
    pub fn symbol(&mut self, name: &str, params: Vec<CType>, result: Option<CType>) -> SymbolId {
        let id = SymbolId::new(as_index(self.program.symbols.len()));
        self.program.symbols.push(Symbol {
            name: name.to_string(),
            params,
            result,
        });
        id
    }

    /// Adds a string constant and gives back its id.
    pub fn string(&mut self, bytes: &[u8]) -> StringId {
        let id = StringId::new(as_index(self.program.strings.len()));
        self.program.strings.push(bytes.to_vec());
        id
    }

    /// Declares a function with no body. Every function is declared before any
    /// body is built, so that a call may go to a function built later.
    pub fn declare_function(&mut self, name: &str, results: Vec<Ty>) -> FuncId {
        let id = FuncId::new(as_index(self.program.functions.len()));
        self.program.functions.push(Function {
            name: name.to_string(),
            results,
            blocks: Vec::new(),
            cycle: None,
            facts: FunctionFacts::default(),
        });
        id
    }

    /// Opens the body of a function that was declared. An id no function has
    /// gives `None`.
    pub fn function(&mut self, func: FuncId) -> Option<FunctionBuilder<'_>> {
        self.program.function(func)?;
        Some(FunctionBuilder {
            program: &mut self.program,
            func,
            blocks: Vec::new(),
            ends: Vec::new(),
            open: None,
            next_value: 0,
        })
    }

    /// Says where the program starts.
    pub fn set_main(&mut self, func: FuncId) {
        self.program.main = Some(func);
    }

    /// What has been built so far.
    pub fn program(&self) -> &Program {
        &self.program
    }

    /// The program.
    pub fn finish(self) -> Program {
        self.program
    }
}

/// Builds the blocks of one function. Values are numbered as they are made.
pub struct FunctionBuilder<'a> {
    program: &'a mut Program,
    func: FuncId,
    blocks: Vec<Block>,
    ends: Vec<Option<End>>,
    open: Option<usize>,
    next_value: u32,
}

impl FunctionBuilder<'_> {
    /// Makes a block with one value for each parameter type, opens it, and
    /// gives back its id and its parameters. The first block is the entry, and
    /// its parameters are the function's.
    pub fn block(&mut self, params: &[Ty]) -> (BlockId, Vec<ValueId>) {
        let id = BlockId::new(as_index(self.blocks.len()));
        let mut values = Vec::with_capacity(params.len());
        let mut pairs = Vec::with_capacity(params.len());
        for &ty in params {
            let value = self.value();
            values.push(value);
            pairs.push((value, ty));
        }
        self.open = Some(self.blocks.len());
        self.blocks.push(Block {
            params: pairs,
            insts: Vec::new(),
            end: End::Unreachable,
        });
        self.ends.push(None);
        (id, values)
    }

    /// Opens a block that was made before, to add to it. An id no block has
    /// gives `false`.
    pub fn at(&mut self, block: BlockId) -> bool {
        let index = block.index() as usize;
        if index >= self.blocks.len() {
            return false;
        }
        self.open = Some(index);
        true
    }

    /// Adds an instruction to the open block and gives back the values it
    /// defines. With no open block, or with an id the program does not have,
    /// it gives `None` and adds nothing.
    pub fn op(&mut self, op: Op) -> Option<Vec<ValueId>> {
        let count = self.program.op_result_count(&op)?;
        let open = self.open?;
        let mut results = Vec::with_capacity(count);
        for _ in 0..count {
            results.push(self.value());
        }
        let block = self.blocks.get_mut(open)?;
        block.insts.push(Inst {
            results: results.clone(),
            op,
        });
        Some(results)
    }

    /// Ends the open block and closes it. With no open block it gives `false`.
    pub fn end(&mut self, end: End) -> bool {
        let Some(open) = self.open else {
            return false;
        };
        let Some(slot) = self.ends.get_mut(open) else {
            return false;
        };
        *slot = Some(end);
        self.open = None;
        true
    }

    /// Says the function returns on every input.
    pub fn set_facts(&mut self, facts: FunctionFacts) {
        if let Some(function) = self.program.functions.get_mut(self.func.index() as usize) {
            function.facts = facts;
        }
    }

    /// Puts the function in a recursion cycle.
    pub fn set_cycle(&mut self, cycle: u32) {
        if let Some(function) = self.program.functions.get_mut(self.func.index() as usize) {
            function.cycle = Some(cycle);
        }
    }

    /// Writes the blocks into the function. A block that was left without an
    /// end gives `None`, and then the function keeps no blocks.
    pub fn finish(mut self) -> Option<()> {
        for (index, end) in self.ends.iter().enumerate() {
            let end = end.clone()?;
            self.blocks.get_mut(index)?.end = end;
        }
        let function = self.program.functions.get_mut(self.func.index() as usize)?;
        function.blocks = std::mem::take(&mut self.blocks);
        Some(())
    }

    /// The next value of the function.
    fn value(&mut self) -> ValueId {
        let value = ValueId::new(self.next_value);
        self.next_value = self.next_value.saturating_add(1);
        value
    }
}

/// An index as a `u32`. A program never has that many of anything, so the
/// saturation is not reachable; it only keeps this total.
fn as_index(index: usize) -> u32 {
    u32::try_from(index).unwrap_or(u32::MAX)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rir::{CArg, ParamFacts};

    #[test]
    fn a_block_gives_one_value_for_each_parameter() {
        let mut builder = Builder::new();
        let func = builder.declare_function("f", vec![Ty::I64]);
        let mut body = builder.function(func).expect("the function was declared");
        let (entry, params) = body.block(&[Ty::I64, Ty::Ptr]);
        assert_eq!(entry, BlockId::new(0));
        assert_eq!(params, vec![ValueId::new(0), ValueId::new(1)]);
        assert!(body.end(End::Return(vec![params[0]])));
        assert_eq!(body.finish(), Some(()));
        let program = builder.finish();
        let function = program.function(func).expect("the function is there");
        assert_eq!(function.params().len(), 2);
        assert_eq!(function.blocks.len(), 1);
    }

    #[test]
    fn an_op_gives_back_the_values_it_defines() {
        let mut builder = Builder::new();
        let func = builder.declare_function("f", vec![Ty::I64]);
        let mut body = builder.function(func).expect("the function was declared");
        let (_, params) = body.block(&[Ty::I64]);
        let sum = body
            .op(Op::Add {
                a: params[0],
                b: params[0],
                no_wrap: true,
            })
            .expect("add has one result");
        assert_eq!(sum, vec![ValueId::new(1)]);
        let nothing = body
            .op(Op::Store {
                to: params[0],
                value: sum[0],
            })
            .expect("store has no result");
        assert!(nothing.is_empty());
        assert!(body.end(End::Return(sum)));
        assert!(body.finish().is_some());
    }

    #[test]
    fn the_results_of_a_call_come_from_the_callee() {
        let mut builder = Builder::new();
        let two = builder.declare_function("two", vec![Ty::I64, Ty::Ptr]);
        let main = builder.declare_function("main", Vec::new());
        let mut body = builder.function(main).expect("the function was declared");
        body.block(&[]);
        let results = body
            .op(Op::Call {
                func: two,
                args: Vec::new(),
            })
            .expect("the callee is declared");
        assert_eq!(results.len(), 2);
        assert!(body.end(End::Return(Vec::new())));
        assert!(body.finish().is_some());
    }

    #[test]
    fn the_results_of_a_symbol_with_a_struct_are_its_leaves() {
        let mut builder = Builder::new();
        let node = builder.struct_layout("Node", &[Field::Leaf(Ty::I64), Field::Leaf(Ty::Ptr)]);
        let make = builder.symbol("make_node", Vec::new(), Some(CType::Struct(node)));
        let func = builder.declare_function("f", Vec::new());
        let mut body = builder.function(func).expect("the function was declared");
        body.block(&[]);
        let results = body
            .op(Op::CallSymbol {
                symbol: make,
                args: vec![CArg::Struct(node, Vec::new())],
            })
            .expect("the symbol is declared");
        assert_eq!(results.len(), 2);
        assert!(body.end(End::Return(Vec::new())));
        assert!(body.finish().is_some());
    }

    #[test]
    fn a_leaf_layout_is_made_once() {
        let mut builder = Builder::new();
        let first = builder.leaf_layout(Ty::I64);
        let second = builder.leaf_layout(Ty::I64);
        let other = builder.leaf_layout(Ty::Ptr);
        assert_eq!(first, second);
        assert_ne!(first, other);
        assert_eq!(builder.program().layouts.len(), 2);
    }

    #[test]
    fn an_op_with_an_unknown_id_is_not_added() {
        let mut builder = Builder::new();
        let func = builder.declare_function("f", Vec::new());
        let mut body = builder.function(func).expect("the function was declared");
        body.block(&[]);
        let missing = body.op(Op::Call {
            func: FuncId::new(7),
            args: Vec::new(),
        });
        assert_eq!(missing, None);
        assert!(body.end(End::Unreachable));
        assert!(body.finish().is_some());
        let program = builder.finish();
        let entry = program
            .function(func)
            .and_then(Function::entry)
            .expect("the entry is there");
        assert!(entry.insts.is_empty());
    }

    #[test]
    fn a_block_without_an_end_stops_the_function() {
        let mut builder = Builder::new();
        let func = builder.declare_function("f", Vec::new());
        let mut body = builder.function(func).expect("the function was declared");
        body.block(&[]);
        assert_eq!(body.finish(), None);
        let program = builder.finish();
        assert!(
            program
                .function(func)
                .is_some_and(|function| function.blocks.is_empty())
        );
    }

    #[test]
    fn a_later_block_is_opened_again_by_its_id() {
        let mut builder = Builder::new();
        let func = builder.declare_function("f", Vec::new());
        let mut body = builder.function(func).expect("the function was declared");
        let (entry, _) = body.block(&[]);
        let (next, _) = body.block(&[Ty::I64]);
        assert!(body.end(End::Return(Vec::new())));
        assert!(body.at(entry));
        let value = body.op(Op::ConstI64(3)).expect("const has one result");
        assert!(body.end(End::Jump {
            to: next,
            args: value
        }));
        assert!(!body.at(BlockId::new(9)));
        assert!(body.finish().is_some());
    }

    #[test]
    fn facts_and_a_cycle_reach_the_function() {
        let mut builder = Builder::new();
        let func = builder.declare_function("f", Vec::new());
        let mut body = builder.function(func).expect("the function was declared");
        body.block(&[Ty::Ptr]);
        body.set_cycle(2);
        body.set_facts(FunctionFacts {
            total: true,
            params: vec![ParamFacts {
                noalias: true,
                readonly: false,
                nonnull: true,
                dereferenceable: 64,
            }],
        });
        assert!(body.end(End::Unreachable));
        assert!(body.finish().is_some());
        let program = builder.finish();
        let function = program.function(func).expect("the function is there");
        assert_eq!(function.cycle, Some(2));
        assert!(function.facts.total);
        assert_eq!(function.facts.params.len(), 1);
    }

    #[test]
    fn an_unknown_function_has_no_builder() {
        let mut builder = Builder::new();
        assert!(builder.function(FuncId::new(0)).is_none());
    }
}
