//! One function of the RIR as an LLVM function (M5.B5): its signature, its
//! blocks, the `phi` of each block parameter, its instructions and its end.
//!
//! A constant of the RIR is not an instruction here. LLVM has no instruction
//! that moves one, so a `const`, a `null`, a string, a code address, a `sizeof`
//! and a `make` of a variant with no field are operands: [`constants`] gives
//! each of them its text once, and every use writes that text.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use crate::layout::Layouts;
use crate::llvm::intrinsic::{Intrinsic, Used};
use crate::llvm::text::Names;
use crate::llvm::ty::{
    RESULT_ADDRESS, STRUCT_ACROSS_C, VARIANT_WITH_A_FIELD, VariantKind, ctype_text,
    no_code_across_c, results_text, returns_through_memory, ty_text, variant_def, variant_kind,
};
use crate::llvm::{EmitError, EmitOptions};
use crate::rir::build::is_name;
use crate::rir::{
    Block, BlockId, CArg, CType, End, FuncId, Function, Inst, Op, Program, SymbolId, Ty, ValueId,
    VariantId,
};

/// The text `emit` gives back for the four memory ops M5.B7 owns.
pub const MEMORY_OPS: &str = "the memory ops `fieldaddr`, `elemaddr`, `load` and `store`";

/// What the module gathers while its functions are written: everything that is
/// declared once at its top.
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Collected {
    /// The C functions that are called, by the index of their id. A set sorted
    /// by id, so the declarations come out in the order the program declares
    /// the symbols.
    pub symbols: BTreeSet<u32>,
    /// The LLVM intrinsics that are called.
    pub intrinsics: Used,
}

/// The LLVM IR of one function, with the comment line that names it. What the
/// function calls is added to `collected`.
pub fn function_text(
    program: &Program,
    layouts: &Layouts,
    options: EmitOptions,
    function: &Function,
    collected: &mut Collected,
) -> Result<String, EmitError> {
    Func::new(program, layouts, options, function, collected)?.run()
}

/// The calling convention of a function: one recursion cycle shares one, and
/// `musttail` needs it to be `tailcc`.
pub fn convention(function: &Function) -> &'static str {
    match function.cycle {
        Some(_) => "tailcc",
        None => "fastcc",
    }
}

/// One edge into a block: where it comes from and what it carries. A `switch`
/// with two arms to one block makes two edges, which is what LLVM counts.
struct Edge {
    from: u32,
    args: Vec<ValueId>,
}

/// Where one call puts the results of a callee that gives them back through
/// memory: an `alloca` of the caller, one for each such call site.
struct Landing {
    /// The name of the `alloca`, which the entry block makes.
    address: String,
    /// The literal struct the results make.
    whole: String,
}

/// Which comparison an `icmp` is for.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Compare {
    /// `less`: two machine words, unsigned.
    Less,
    /// `equal`: two words or two addresses, both the same type.
    Equal,
}

impl Compare {
    /// The condition of the `icmp`. Constructor 0 is the one the comparison
    /// holds for and its value is 0, so the condition is turned around.
    fn condition(self) -> &'static str {
        match self {
            Compare::Less => "uge",
            Compare::Equal => "ne",
        }
    }

    /// What it is called in a message.
    fn name(self) -> &'static str {
        match self {
            Compare::Less => "less",
            Compare::Equal => "equal",
        }
    }
}

/// One call, ready to be written.
struct CallText {
    /// `call fastcc`, `call tailcc`, `musttail call tailcc`, or `call` for a C
    /// function.
    head: String,
    /// What it gives back: `void`, one type, or a literal struct.
    ret: String,
    /// Whether the result is `noundef`. C's `int` is not, because the sign
    /// extension that follows is what makes the `i64`.
    noundef: bool,
    /// What is called: `@f.NAME`, `@NAME`, or the value of a code address.
    target: String,
    /// The arguments, each with its type.
    args: String,
}

impl CallText {
    /// The call as LLVM reads it, with nothing bound to it yet.
    fn text(&self) -> String {
        let attribute = if self.noundef && self.ret != "void" {
            "noundef "
        } else {
            ""
        };
        format!(
            "{} {attribute}{} {}({})",
            self.head, self.ret, self.target, self.args
        )
    }
}

/// Everything the emission of one function reads and keeps.
struct Func<'a> {
    program: &'a Program,
    options: EmitOptions,
    function: &'a Function,
    /// The type of every value the function defines.
    types: BTreeMap<u32, Ty>,
    /// The text of every value that is a constant, by the number of the value.
    constants: BTreeMap<u32, String>,
    /// The edges into each block, by the number of the block.
    edges: Vec<Vec<Edge>>,
    /// True when this function writes its results to the address it is given.
    through_memory: bool,
    /// The `alloca` lines the entry block makes, in the order they were made.
    allocas: Vec<String>,
    /// Where each call that gives its results back through memory puts them,
    /// by the number of the call's first result.
    landings: BTreeMap<u32, Landing>,
    names: Names,
    collected: &'a mut Collected,
    /// The block being written, for the messages.
    at: usize,
}

impl<'a> Func<'a> {
    /// Reads the function and works out what the text needs before it writes
    /// anything.
    fn new(
        program: &'a Program,
        layouts: &'a Layouts,
        options: EmitOptions,
        function: &'a Function,
        collected: &'a mut Collected,
    ) -> Result<Func<'a>, EmitError> {
        // Every name of the program goes into the text, so a name the text
        // form cannot write is a name LLVM may not read either.
        if !is_name(&function.name) {
            return Err(EmitError::Broken(format!(
                "the name {:?} is not one the text form can write",
                function.name
            )));
        }
        if function.blocks.is_empty() {
            return Err(EmitError::Broken(format!(
                "the function `{}` has no block",
                function.name
            )));
        }
        let constants = constants(program, layouts, function)?;
        let edges = edges(function)?;
        // The `alloca` of a call has to stand in the entry block, so the names
        // are taken before anything is written.
        let mut names = Names::new();
        let mut allocas = Vec::new();
        let landings = landings(program, function, &mut names, &mut allocas)?;
        Ok(Func {
            program,
            options,
            function,
            types: program.value_types(function),
            constants,
            edges,
            through_memory: returns_through_memory(program, function)?,
            allocas,
            landings,
            names,
            collected,
            at: 0,
        })
    }

    /// The whole function.
    fn run(&mut self) -> Result<String, EmitError> {
        let function = self.function;
        let mut out = String::new();
        let _ = writeln!(out, "; function {}", function.name);
        let _ = writeln!(out, "{} {{", self.signature()?);
        for (index, block) in function.blocks.iter().enumerate() {
            self.at = index;
            self.block(&mut out, index, block)?;
        }
        out.push_str("}\n");
        Ok(out)
    }

    /// The head of the function: its linkage, its convention, what it gives
    /// back, what it takes, and the facts that hold of every function.
    fn signature(&self) -> Result<String, EmitError> {
        let program = self.program;
        let function = self.function;
        // A function that writes its results to an address gives nothing back
        // and takes that address first. There is no `sret` on it: that
        // attribute carries a C ABI meaning this does not want.
        let ret = if self.through_memory {
            "void".to_string()
        } else {
            results_text(program, &function.results)?
        };
        let mut out = String::from("define internal ");
        let _ = write!(out, "{} ", convention(function));
        if ret != "void" {
            out.push_str("noundef ");
        }
        let _ = write!(out, "{ret} @f.{}(", function.name);
        let mut written = 0;
        if self.through_memory {
            let _ = write!(out, "ptr noundef {RESULT_ADDRESS}");
            written += 1;
        }
        for (value, ty) in function.params() {
            if written > 0 {
                out.push_str(", ");
            }
            written += 1;
            // M6.B2 writes the facts of `FunctionFacts::params` right here.
            let _ = write!(
                out,
                "{} noundef %v{}",
                ty_text(program, *ty)?,
                value.index()
            );
        }
        // M6.B2 adds `willreturn mustprogress` for a total function here.
        out.push_str(") nounwind");
        Ok(out)
    }

    /// One block: its label, the `phi` of each parameter, its instructions and
    /// its end. The entry block makes every `alloca` of the function first, so
    /// that none of them stands after a call.
    fn block(&mut self, out: &mut String, index: usize, block: &Block) -> Result<(), EmitError> {
        let _ = writeln!(out, "b{index}:");
        if index == 0 {
            for line in &self.allocas {
                let _ = writeln!(out, "{line}");
            }
        }
        self.phis(out, index, block)?;
        for inst in &block.insts {
            self.inst(out, inst)?;
        }
        self.end(out, index, block)
    }

    /// The parameters of a block, as one `phi` each. The entry takes the
    /// parameters of the function instead, and LLVM forbids a jump to it.
    fn phis(&self, out: &mut String, index: usize, block: &Block) -> Result<(), EmitError> {
        let edges: &[Edge] = match self.edges.get(index) {
            Some(found) => found,
            None => &[],
        };
        if index == 0 {
            if !edges.is_empty() {
                return Err(self.broken("the entry block b0 is jumped to"));
            }
            return Ok(());
        }
        for (slot, (value, ty)) in block.params.iter().enumerate() {
            if edges.is_empty() {
                return Err(self.broken(format!(
                    "the block b{index} takes parameters and nothing goes to it"
                )));
            }
            let mut line = format!(
                "  %v{} = phi {}",
                value.index(),
                ty_text(self.program, *ty)?
            );
            // One entry for each edge: two arms of one `switch` to one block
            // are two edges, and LLVM counts them both.
            for (number, edge) in edges.iter().enumerate() {
                let Some(arg) = edge.args.get(slot) else {
                    return Err(self.broken(format!(
                        "what goes to the block b{index} from b{} is short of an argument",
                        edge.from
                    )));
                };
                let separator = if number > 0 { "," } else { "" };
                let _ = write!(
                    line,
                    "{separator} [ {}, %b{} ]",
                    self.operand(*arg)?,
                    edge.from
                );
            }
            let _ = writeln!(out, "{line}");
        }
        Ok(())
    }

    /// One instruction.
    fn inst(&mut self, out: &mut String, inst: &Inst) -> Result<(), EmitError> {
        match &inst.op {
            // These are operands, not instructions: `constants` gave each one
            // its text, so there is nothing to write.
            Op::ConstI64(_)
            | Op::ConstNull
            | Op::ConstString(_)
            | Op::ConstCode(_)
            | Op::SizeOf(_)
            | Op::Make { .. } => Ok(()),
            Op::Add { a, b, no_wrap } => self.arith(out, inst, "add", *a, *b, *no_wrap),
            Op::Sub { a, b, no_wrap } => self.arith(out, inst, "sub", *a, *b, *no_wrap),
            Op::Mul { a, b, no_wrap } => self.arith(out, inst, "mul", *a, *b, *no_wrap),
            Op::ShiftRight { a, by } => {
                let result = self.one_result(inst)?;
                self.wants(*a, Ty::I64, "shr")?;
                // A shift of 64 or more is poison in LLVM, and the verifier
                // refuses it, so it never reaches the text.
                if *by >= 64 {
                    return Err(
                        self.broken(format!("this shr goes {by} places, and 64 is the most"))
                    );
                }
                let left = self.operand(*a)?;
                let _ = writeln!(out, "  %v{result} = lshr i64 {left}, {by}");
                Ok(())
            }
            // M5.B7 builds these: the intrinsic is in `llvm::intrinsic`, and
            // what is missing is the variant with a field it comes out as.
            Op::AddChecked { .. } => Err(EmitError::NotBuiltYet("`add checked`")),
            Op::MulChecked { .. } => Err(EmitError::NotBuiltYet("`mul checked`")),
            Op::Less { a, b, dec } => self.compare(out, inst, Compare::Less, *a, *b, *dec),
            Op::Equal { a, b, dec } => self.compare(out, inst, Compare::Equal, *a, *b, *dec),
            // This is the seam of M5.B7: `llvm/memory.rs` writes the
            // `getelementptr`, the `load` and the `store`.
            Op::FieldAddr { .. } | Op::ElemAddr { .. } | Op::Load { .. } | Op::Store { .. } => {
                Err(EmitError::NotBuiltYet(MEMORY_OPS))
            }
            Op::Call { func, args } => self.call(out, inst, *func, args),
            Op::CallCode {
                code,
                params,
                results,
                args,
            } => self.call_code(out, inst, *code, params, results, args),
            Op::CallSymbol { symbol, args } => self.call_symbol(out, inst, *symbol, args),
        }
    }

    /// An add, a subtraction or a multiplication of two words.
    fn arith(
        &mut self,
        out: &mut String,
        inst: &Inst,
        kind: &str,
        a: ValueId,
        b: ValueId,
        no_wrap: bool,
    ) -> Result<(), EmitError> {
        let result = self.one_result(inst)?;
        self.wants(a, Ty::I64, kind)?;
        self.wants(b, Ty::I64, kind)?;
        let left = self.operand(a)?;
        let right = self.operand(b)?;
        // `nuw` is a fact a proof gave, so `--no-attributes` drops it.
        let flag = if no_wrap && self.options.facts {
            " nuw"
        } else {
            ""
        };
        let _ = writeln!(out, "  %v{result} = {kind}{flag} i64 {left}, {right}");
        Ok(())
    }

    /// A `less` or an `equal`.
    fn compare(
        &mut self,
        out: &mut String,
        inst: &Inst,
        which: Compare,
        a: ValueId,
        b: ValueId,
        dec: VariantId,
    ) -> Result<(), EmitError> {
        let result = self.one_result(inst)?;
        let def = variant_def(self.program, dec)?;
        if variant_kind(def) != VariantKind::Bit {
            return Err(self.broken(format!(
                "the variant `{}` is not two constructors without a field",
                def.name
            )));
        }
        let left_ty = self.ty_of(a)?;
        match which {
            Compare::Less => {
                self.wants(a, Ty::I64, which.name())?;
                self.wants(b, Ty::I64, which.name())?;
            }
            // An `equal` is on two words or on two addresses, and both have to
            // be the same: LLVM has one `icmp` for one type.
            Compare::Equal => {
                if left_ty != Ty::I64 && left_ty != Ty::Ptr {
                    return Err(self.broken(format!(
                        "the value v{} is {left_ty:?}, and `equal` is on two words or two addresses",
                        a.index()
                    )));
                }
                self.wants(b, left_ty, which.name())?;
            }
        }
        let ty = ty_text(self.program, left_ty)?;
        let left = self.operand(a)?;
        let right = self.operand(b)?;
        let _ = writeln!(
            out,
            "  %v{result} = icmp {} {ty} {left}, {right}",
            which.condition()
        );
        Ok(())
    }

    /// A call of a function of the program, with that function's convention:
    /// the convention follows the callee, from inside its cycle or from
    /// outside.
    fn call(
        &mut self,
        out: &mut String,
        inst: &Inst,
        func: FuncId,
        args: &[ValueId],
    ) -> Result<(), EmitError> {
        let callee = self
            .program
            .function(func)
            .ok_or_else(|| self.broken(format!("no function has the id {}", func.index())))?;
        if !is_name(&callee.name) {
            return Err(self.broken("a function has a name the text form cannot write"));
        }
        let params: Vec<Ty> = callee.params().iter().map(|(_, ty)| *ty).collect();
        self.check_args("this call", args, &params)?;
        let results = callee.results.clone();
        let head = format!("call {}", convention(callee));
        let target = format!("@f.{}", callee.name);
        if returns_through_memory(self.program, callee)? {
            return self.call_through_memory(out, inst, &head, &target, args, &results);
        }
        let call = CallText {
            head,
            ret: results_text(self.program, &results)?,
            noundef: true,
            target,
            args: self.argument_list(args)?,
        };
        self.bind(out, inst, &call, &results)
    }

    /// A call of a function that writes its results to an address. The address
    /// is an `alloca` of this function's entry block, one for each call site,
    /// and each result is read back out of it. The `alloca` of a caller is
    /// never handed to a `musttail`, which would leave it behind.
    fn call_through_memory(
        &mut self,
        out: &mut String,
        inst: &Inst,
        head: &str,
        target: &str,
        args: &[ValueId],
        results: &[Ty],
    ) -> Result<(), EmitError> {
        if inst.results.len() != results.len() {
            return Err(self.broken(format!(
                "this call gives back {} values and {} are named",
                results.len(),
                inst.results.len()
            )));
        }
        let Some(first) = inst.results.first() else {
            return Err(self.broken("this call gives back nothing through memory"));
        };
        let Some(landing) = self.landings.get(&first.index()) else {
            return Err(self.broken(format!(
                "the call that gives v{} has no place to put its results",
                first.index()
            )));
        };
        let address = landing.address.clone();
        let whole = landing.whole.clone();
        let rest = self.argument_list(args)?;
        let separator = if rest.is_empty() { "" } else { ", " };
        let _ = writeln!(
            out,
            "  {head} void {target}(ptr noundef {address}{separator}{rest})"
        );
        let values: Vec<ValueId> = inst.results.clone();
        for (slot, (value, ty)) in values.iter().zip(results).enumerate() {
            let ty = ty_text(self.program, *ty)?;
            let field = self.names.take();
            let _ = writeln!(
                out,
                "  {field} = getelementptr inbounds {whole}, ptr {address}, i32 0, i32 {slot}"
            );
            let _ = writeln!(out, "  %v{} = load {ty}, ptr {field}", value.index());
        }
        Ok(())
    }

    /// A call through a code address. The verifier refuses the address of a
    /// function of a cycle, so the convention here is always `fastcc`.
    fn call_code(
        &mut self,
        out: &mut String,
        inst: &Inst,
        code: ValueId,
        params: &[Ty],
        results: &[Ty],
        args: &[ValueId],
    ) -> Result<(), EmitError> {
        if self.ty_of(code)? != Ty::Code {
            return Err(self.broken(format!(
                "the value v{} this callcode goes through is not a code address",
                code.index()
            )));
        }
        self.check_args("this callcode", args, params)?;
        let call = CallText {
            head: "call fastcc".to_string(),
            ret: results_text(self.program, results)?,
            noundef: true,
            target: self.operand(code)?,
            args: self.argument_list(args)?,
        };
        self.bind(out, inst, &call, results)
    }

    /// A call of a C function. An `int` argument is truncated and an `int`
    /// result sign extended, which is what makes the `i64` of the RIR.
    ///
    /// Every result is frozen. C is outside what the checker proved, so a
    /// `noundef` on it would be a claim and not a fact; `freeze` costs no
    /// instruction and makes the value defined whatever C gave, which is what
    /// keeps the `noundef` on the program's own parameters true.
    fn call_symbol(
        &mut self,
        out: &mut String,
        inst: &Inst,
        symbol: SymbolId,
        args: &[CArg],
    ) -> Result<(), EmitError> {
        let found = self
            .program
            .symbol(symbol)
            .ok_or_else(|| self.broken(format!("no symbol has the id {}", symbol.index())))?;
        if !is_name(&found.name) {
            return Err(self.broken("a C symbol has a name the text form cannot write"));
        }
        no_code_across_c(self.program, found)?;
        if args.len() != found.params.len() {
            return Err(self.broken(format!(
                "the symbol `{}` takes {} arguments and this call has {}",
                found.name,
                found.params.len(),
                args.len()
            )));
        }
        let list = self.c_argument_list(out, found.params.clone(), args)?;
        self.collected.symbols.insert(symbol.index());
        let head = "call".to_string();
        let target = format!("@{}", found.name);
        match found.result {
            None => {
                let call = CallText {
                    head,
                    ret: "void".to_string(),
                    noundef: false,
                    target,
                    args: list,
                };
                self.bind(out, inst, &call, &[])
            }
            Some(CType::Int) => {
                let call = CallText {
                    head,
                    ret: "i32".to_string(),
                    noundef: false,
                    target,
                    args: list,
                };
                let result = self.one_result(inst)?;
                let given = self.names.take();
                let frozen = self.names.take();
                let _ = writeln!(out, "  {given} = {}", call.text());
                let _ = writeln!(out, "  {frozen} = freeze i32 {given}");
                let _ = writeln!(out, "  %v{result} = sext i32 {frozen} to i64");
                Ok(())
            }
            Some(CType::Leaf(ty)) => {
                let text = ty_text(self.program, ty)?;
                let call = CallText {
                    head,
                    ret: text.to_string(),
                    noundef: false,
                    target,
                    args: list,
                };
                let result = self.one_result(inst)?;
                let given = self.names.take();
                let _ = writeln!(out, "  {given} = {}", call.text());
                let _ = writeln!(out, "  %v{result} = freeze {text} {given}");
                Ok(())
            }
            // This is the seam of M6.B1.
            Some(CType::Struct(_)) => Err(EmitError::NotBuiltYet(STRUCT_ACROSS_C)),
        }
    }

    /// Writes a call and binds what it gives back: nothing, one value, or a
    /// literal struct that `extractvalue` takes apart.
    fn bind(
        &mut self,
        out: &mut String,
        inst: &Inst,
        call: &CallText,
        results: &[Ty],
    ) -> Result<(), EmitError> {
        if inst.results.len() != results.len() {
            return Err(self.broken(format!(
                "this call gives back {} values and {} are named",
                results.len(),
                inst.results.len()
            )));
        }
        match inst.results.as_slice() {
            [] => {
                let _ = writeln!(out, "  {}", call.text());
            }
            [only] => {
                let _ = writeln!(out, "  %v{} = {}", only.index(), call.text());
            }
            many => {
                let temporary = self.names.take();
                let _ = writeln!(out, "  {temporary} = {}", call.text());
                for (slot, value) in many.iter().enumerate() {
                    let _ = writeln!(
                        out,
                        "  %v{} = extractvalue {} {temporary}, {slot}",
                        value.index(),
                        call.ret
                    );
                }
            }
        }
        Ok(())
    }

    /// How a block ends.
    fn end(&mut self, out: &mut String, index: usize, block: &Block) -> Result<(), EmitError> {
        match &block.end {
            End::Jump { to, args } => {
                let target = self.block_number(*to)?;
                if target == 0 {
                    return Err(self.broken("the entry block b0 is jumped to"));
                }
                let params = self.block_params(*to)?;
                // The arguments are written in the `phi`s of the block they go
                // to; here they are only checked.
                self.check_args(&format!("the jump to b{target}"), args, &params)?;
                let _ = writeln!(out, "  br label %b{target}");
                Ok(())
            }
            End::Switch { on, arms } => self.switch(out, index, *on, arms),
            End::Return(values) => self.ret(out, values),
            End::TailCall { func, args } => self.tail_call(out, *func, args),
            End::Unreachable => {
                self.unreachable(out);
                Ok(())
            }
        }
    }

    /// A `switch` on a variant. A variant of two constructors is an `i1` and a
    /// `br`; one of more is an `i64` and a `switch`. A constructor a proof
    /// ruled out has no arm and goes to a block that cannot be reached.
    fn switch(
        &mut self,
        out: &mut String,
        index: usize,
        on: ValueId,
        arms: &[(u32, BlockId)],
    ) -> Result<(), EmitError> {
        let Ty::Variant(id) = self.ty_of(on)? else {
            return Err(self.broken(format!(
                "the switch is on v{}, which is not a variant",
                on.index()
            )));
        };
        let def = variant_def(self.program, id)?;
        let kind = variant_kind(def);
        let mut targets: Vec<Option<u32>> = vec![None; def.ctors.len()];
        for (ctor, block) in arms {
            let number = self.block_number(*block)?;
            let name = def.name.clone();
            let Some(slot) = targets.get_mut(*ctor as usize) else {
                return Err(self.broken(format!("the variant `{name}` has no constructor {ctor}")));
            };
            if slot.is_some() {
                return Err(self.broken(format!(
                    "the switch names the constructor {ctor} of `{name}` twice"
                )));
            }
            *slot = Some(number);
        }
        let missing = format!("b{index}.missing");
        let mut needed = false;
        let value = self.operand(on)?;
        match kind {
            // This is the seam of M5.B7: the arm of a constructor with a field
            // takes that field, and the tag has to be read first.
            VariantKind::Fields => {
                return Err(EmitError::NotBuiltYet(VARIANT_WITH_A_FIELD));
            }
            VariantKind::Bit => {
                let on_true = label(targets.get(1), &missing, &mut needed);
                let on_false = label(targets.first(), &missing, &mut needed);
                let _ = writeln!(out, "  br i1 {value}, label %{on_true}, label %{on_false}");
            }
            VariantKind::Word => {
                // LLVM wants a default even when every constructor has an arm.
                needed = true;
                let _ = writeln!(out, "  switch i64 {value}, label %{missing} [");
                for (ctor, target) in targets.iter().enumerate() {
                    if let Some(number) = target {
                        let _ = writeln!(out, "    i64 {ctor}, label %b{number}");
                    }
                }
                out.push_str("  ]\n");
            }
        }
        if needed {
            let _ = writeln!(out, "{missing}:");
            self.unreachable(out);
        }
        Ok(())
    }

    /// Leaves the function. One result is bare, several are built into a
    /// literal struct, and none is `void`. A function that writes its results
    /// to an address stores each one there and gives back nothing.
    fn ret(&mut self, out: &mut String, values: &[ValueId]) -> Result<(), EmitError> {
        let program = self.program;
        let results = self.function.results.as_slice();
        self.check_args("this return", values, results)?;
        if self.through_memory {
            let whole = results_text(program, results)?;
            for (slot, (value, ty)) in values.iter().zip(results).enumerate() {
                let operand = self.operand(*value)?;
                let ty = ty_text(program, *ty)?;
                let field = self.names.take();
                let _ = writeln!(
                    out,
                    "  {field} = getelementptr inbounds {whole}, ptr {RESULT_ADDRESS}, i32 0, i32 {slot}"
                );
                let _ = writeln!(out, "  store {ty} {operand}, ptr {field}");
            }
            out.push_str("  ret void\n");
            return Ok(());
        }
        match (results, values) {
            ([], _) => {
                out.push_str("  ret void\n");
            }
            ([only], [value]) => {
                let _ = writeln!(
                    out,
                    "  ret {} {}",
                    ty_text(program, *only)?,
                    self.operand(*value)?
                );
            }
            (many, values) => {
                let whole = results_text(program, many)?;
                let mut held = "poison".to_string();
                for (slot, (value, ty)) in values.iter().zip(many).enumerate() {
                    let operand = self.operand(*value)?;
                    let ty = ty_text(program, *ty)?;
                    let temporary = self.names.take();
                    let _ = writeln!(
                        out,
                        "  {temporary} = insertvalue {whole} {held}, {ty} {operand}, {slot}"
                    );
                    held = temporary;
                }
                let _ = writeln!(out, "  ret {whole} {held}");
            }
        }
        Ok(())
    }

    /// A call in tail position inside one recursion cycle. `musttail` is what
    /// makes it a jump and not a hope, and it needs `tailcc` on both sides.
    fn tail_call(
        &mut self,
        out: &mut String,
        func: FuncId,
        args: &[ValueId],
    ) -> Result<(), EmitError> {
        let function = self.function;
        let callee = self
            .program
            .function(func)
            .ok_or_else(|| self.broken(format!("no function has the id {}", func.index())))?;
        if !is_name(&callee.name) {
            return Err(self.broken("a function has a name the text form cannot write"));
        }
        if function.cycle.is_none() || function.cycle != callee.cycle {
            return Err(self.broken(format!(
                "this tailcall goes to `{}`, and both have to be in one cycle",
                callee.name
            )));
        }
        if callee.results != function.results {
            return Err(self.broken(format!(
                "this tailcall goes to `{}`, which does not give back what this function does",
                callee.name
            )));
        }
        let params: Vec<Ty> = callee.params().iter().map(|(_, ty)| *ty).collect();
        self.check_args("this tailcall", args, &params)?;
        // The callee has this function's results, so it made the same choice:
        // it takes the address this one was given and writes there.
        if self.through_memory {
            let rest = self.argument_list(args)?;
            let separator = if rest.is_empty() { "" } else { ", " };
            let _ = writeln!(
                out,
                "  musttail call tailcc void @f.{}(ptr noundef {RESULT_ADDRESS}{separator}{rest})",
                callee.name
            );
            out.push_str("  ret void\n");
            return Ok(());
        }
        let call = CallText {
            head: "musttail call tailcc".to_string(),
            ret: results_text(self.program, &callee.results)?,
            noundef: true,
            target: format!("@f.{}", callee.name),
            args: self.argument_list(args)?,
        };
        if call.ret == "void" {
            let _ = writeln!(out, "  {}", call.text());
            out.push_str("  ret void\n");
        } else {
            let temporary = self.names.take();
            let _ = writeln!(out, "  {temporary} = {}", call.text());
            let _ = writeln!(out, "  ret {} {temporary}", call.ret);
        }
        Ok(())
    }

    /// A place a proof says control never gets to. Without the proof the
    /// program stops there instead of walking into what LLVM may do.
    fn unreachable(&mut self, out: &mut String) {
        if !self.options.facts {
            self.collected.intrinsics.add(Intrinsic::Trap);
            out.push_str("  call void @llvm.trap()\n");
        }
        out.push_str("  unreachable\n");
    }

    /// The arguments of a call of a function of the program.
    fn argument_list(&self, args: &[ValueId]) -> Result<String, EmitError> {
        let mut out = String::new();
        for (index, value) in args.iter().enumerate() {
            if index > 0 {
                out.push_str(", ");
            }
            let ty = ty_text(self.program, self.ty_of(*value)?)?;
            let _ = write!(out, "{ty} noundef {}", self.operand(*value)?);
        }
        Ok(out)
    }

    /// The arguments of a call of a C function. An `i64` that crosses as C's
    /// `int` is truncated first, which is a line of its own.
    fn c_argument_list(
        &mut self,
        out: &mut String,
        params: Vec<CType>,
        args: &[CArg],
    ) -> Result<String, EmitError> {
        let mut list = String::new();
        for (index, (arg, ctype)) in args.iter().zip(params).enumerate() {
            if index > 0 {
                list.push_str(", ");
            }
            let CArg::Leaf(value) = arg else {
                // This is the seam of M6.B1: a struct is built from its leaves
                // as the C ABI of the target wants it.
                return Err(EmitError::NotBuiltYet(STRUCT_ACROSS_C));
            };
            let ty = ctype_text(self.program, ctype)?;
            if ctype == CType::Int {
                let operand = self.operand(*value)?;
                let temporary = self.names.take();
                let _ = writeln!(out, "  {temporary} = trunc i64 {operand} to i32");
                let _ = write!(list, "i32 noundef {temporary}");
            } else {
                let _ = write!(list, "{ty} noundef {}", self.operand(*value)?);
            }
        }
        Ok(list)
    }

    /// Checks that a list of values is the list of types it has to be.
    fn check_args(&self, what: &str, args: &[ValueId], params: &[Ty]) -> Result<(), EmitError> {
        if args.len() != params.len() {
            return Err(self.broken(format!(
                "{what} takes {} values and has {}",
                params.len(),
                args.len()
            )));
        }
        for (index, (value, ty)) in args.iter().zip(params).enumerate() {
            if self.ty_of(*value)? != *ty {
                return Err(self.broken(format!(
                    "the value v{} is not the type {what} takes at {index}",
                    value.index()
                )));
            }
        }
        Ok(())
    }

    /// Checks that a value has the type an op needs. LLVM writes the type of
    /// an operand, so an op on the wrong one would write IR that says one
    /// thing and means another.
    fn wants(&self, value: ValueId, ty: Ty, what: &str) -> Result<(), EmitError> {
        let found = self.ty_of(value)?;
        if found != ty {
            return Err(self.broken(format!(
                "the value v{} is {found:?}, and `{what}` takes {ty:?}",
                value.index()
            )));
        }
        Ok(())
    }

    /// The one value an instruction defines.
    fn one_result(&self, inst: &Inst) -> Result<u32, EmitError> {
        match inst.results.as_slice() {
            [only] => Ok(only.index()),
            other => Err(self.broken(format!(
                "this instruction defines one value and {} are named",
                other.len()
            ))),
        }
    }

    /// The type of a value.
    fn ty_of(&self, value: ValueId) -> Result<Ty, EmitError> {
        match self.types.get(&value.index()) {
            Some(ty) => Ok(*ty),
            None => Err(self.broken(format!("the value v{} has no definition", value.index()))),
        }
    }

    /// What LLVM calls a value: its SSA name, or the text of the constant it
    /// is.
    fn operand(&self, value: ValueId) -> Result<String, EmitError> {
        let number = value.index();
        if !self.types.contains_key(&number) {
            return Err(self.broken(format!("the value v{number} has no definition")));
        }
        match self.constants.get(&number) {
            Some(text) => Ok(text.clone()),
            None => Ok(format!("%v{number}")),
        }
    }

    /// The number of a block of this function.
    fn block_number(&self, block: BlockId) -> Result<u32, EmitError> {
        if self.function.block(block).is_none() {
            return Err(self.broken(format!("no block has the number {}", block.index())));
        }
        Ok(block.index())
    }

    /// The types a block takes.
    fn block_params(&self, block: BlockId) -> Result<Vec<Ty>, EmitError> {
        let found = self
            .function
            .block(block)
            .ok_or_else(|| self.broken(format!("no block has the number {}", block.index())))?;
        Ok(found.params.iter().map(|(_, ty)| *ty).collect())
    }

    /// Says where something the emitter cannot make sense of is.
    fn broken(&self, what: impl Into<String>) -> EmitError {
        EmitError::Broken(format!(
            "in the function `{}`, block b{}: {}",
            self.function.name,
            self.at,
            what.into()
        ))
    }
}

/// The label of one side of a `switch`: the block of the constructor, or the
/// block that cannot be reached when a proof ruled the constructor out.
fn label(target: Option<&Option<u32>>, missing: &str, needed: &mut bool) -> String {
    match target {
        Some(Some(number)) => format!("b{number}"),
        _ => {
            *needed = true;
            missing.to_string()
        }
    }
}

/// Where each call of this function that gives its results back through
/// memory puts them, with the `alloca` line the entry block makes for it. The
/// names are taken before anything is written, because an `alloca` stands in
/// the entry block and the call it belongs to stands anywhere.
fn landings(
    program: &Program,
    function: &Function,
    names: &mut Names,
    allocas: &mut Vec<String>,
) -> Result<BTreeMap<u32, Landing>, EmitError> {
    let broken = |what: String| EmitError::Broken(format!("in `{}`: {what}", function.name));
    let mut found = BTreeMap::new();
    for block in &function.blocks {
        for inst in &block.insts {
            let Op::Call { func, .. } = &inst.op else {
                continue;
            };
            let callee = program
                .function(*func)
                .ok_or_else(|| broken(format!("no function has the id {}", func.index())))?;
            if !returns_through_memory(program, callee)? {
                continue;
            }
            let Some(first) = inst.results.first() else {
                return Err(broken(format!(
                    "the call of `{}` gives back {} values and none is named",
                    callee.name,
                    callee.results.len()
                )));
            };
            let whole = results_text(program, &callee.results)?;
            let address = names.take();
            allocas.push(format!("  {address} = alloca {whole}"));
            found.insert(first.index(), Landing { address, whole });
        }
    }
    Ok(found)
}

/// The text of every value of a function that is a constant. LLVM has no
/// instruction that moves a constant, so each one is an operand instead.
fn constants(
    program: &Program,
    layouts: &Layouts,
    function: &Function,
) -> Result<BTreeMap<u32, String>, EmitError> {
    let broken = |what: String| EmitError::Broken(format!("in `{}`: {what}", function.name));
    let mut found = BTreeMap::new();
    for block in &function.blocks {
        for inst in &block.insts {
            let text = match &inst.op {
                Op::ConstI64(word) => word.to_string(),
                Op::ConstNull => "null".to_string(),
                Op::ConstString(id) => {
                    if program.string(*id).is_none() {
                        return Err(broken(format!("no string has the id {}", id.index())));
                    }
                    format!("@s.{}", id.index())
                }
                Op::ConstCode(id) => {
                    let callee = program
                        .function(*id)
                        .ok_or_else(|| broken(format!("no function has the id {}", id.index())))?;
                    if !is_name(&callee.name) {
                        return Err(broken(
                            "a function has a name the text form cannot write".to_string(),
                        ));
                    }
                    // A code address is `fastcc` and nothing else: the
                    // verifier refuses the address of a function of a cycle,
                    // which is what this checks, and `no_code_across_c` keeps
                    // a `code` leaf from coming out of C with C's convention.
                    if callee.cycle.is_some() {
                        return Err(broken(format!(
                            "`{}` is in a cycle, so its address cannot be taken",
                            callee.name
                        )));
                    }
                    format!("@f.{}", callee.name)
                }
                Op::SizeOf(lay) => {
                    let size = layouts.of_lay(*lay).ok_or_else(|| {
                        broken("this sizeof is of nothing the program has".into())
                    })?;
                    size.size.to_string()
                }
                Op::Make {
                    variant,
                    ctor,
                    fields,
                } => {
                    let def = variant_def(program, *variant)?;
                    let kind = variant_kind(def);
                    if kind == VariantKind::Fields {
                        return Err(EmitError::NotBuiltYet(VARIANT_WITH_A_FIELD));
                    }
                    if def.ctor(*ctor).is_none() {
                        return Err(broken(format!(
                            "the variant `{}` has no constructor {ctor}",
                            def.name
                        )));
                    }
                    if !fields.is_empty() {
                        return Err(broken(format!(
                            "the constructor {ctor} of `{}` holds no field",
                            def.name
                        )));
                    }
                    match kind {
                        VariantKind::Bit if *ctor == 0 => "false".to_string(),
                        VariantKind::Bit => "true".to_string(),
                        _ => ctor.to_string(),
                    }
                }
                _ => continue,
            };
            let [value] = inst.results.as_slice() else {
                return Err(broken(format!(
                    "this instruction defines one value and {} are named",
                    inst.results.len()
                )));
            };
            found.insert(value.index(), text);
        }
    }
    Ok(found)
}

/// The edges into each block of a function, in the order the emitter writes
/// them. The block a constructor a proof ruled out goes to takes nothing, so
/// it is left out here.
fn edges(function: &Function) -> Result<Vec<Vec<Edge>>, EmitError> {
    let broken = |what: String| EmitError::Broken(format!("in `{}`: {what}", function.name));
    let mut edges: Vec<Vec<Edge>> = (0..function.blocks.len()).map(|_| Vec::new()).collect();
    for (index, block) in function.blocks.iter().enumerate() {
        let from = u32::try_from(index)
            .map_err(|_| broken("the function has more blocks than can be named".to_string()))?;
        let going: Vec<(BlockId, Vec<ValueId>)> = match &block.end {
            End::Jump { to, args } => vec![(*to, args.clone())],
            // An arm of a `switch` takes the fields of its constructor, and a
            // constructor with a field is M5.B7, so nothing is carried today.
            //
            // M5.B7: once arms carry fields, two arms into one block that
            // takes parameters cannot stay two edges from one block. One
            // predecessor cannot give two `phi` entries with different values,
            // so each such arm needs a block of its own that jumps on.
            End::Switch { arms, .. } => arms
                .iter()
                .map(|(_, target)| (*target, Vec::new()))
                .collect(),
            _ => Vec::new(),
        };
        for (to, args) in going {
            let slot = edges
                .get_mut(to.index() as usize)
                .ok_or_else(|| broken(format!("no block has the number {}", to.index())))?;
            slot.push(Edge { from, args });
        }
    }
    Ok(edges)
}
