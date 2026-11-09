//! The printer of the text form. The grammar it writes is the one in the doc
//! comment of `parse.rs`, and the two round trip.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use super::{
    Block, CArg, CType, Datum, End, Function, Inlining, Inst, Lay, LayoutId, Op, ParamFacts,
    Program, SymbolId, Ty, ValueId, VariantId,
};

/// The longest line a constant is written on whole. One that is longer is
/// written in rows, so that it can be read; the reader takes a line of any
/// length.
const ONE_LINE: usize = 65_536;

/// How wide a row of a constant written over lines is, the comma at its end
/// counted, and a piece of a string written over lines, its quotes counted.
const ROW_WIDTH: usize = 100;

/// What stands before a row of a constant, or a piece of a string, written
/// over lines.
const ROW_INDENT: &str = "    ";

/// The program in the text form. The same program always gives the same text.
/// An id with no definition prints as `?` and its number, which no program the
/// verifier accepts ever holds.
pub fn print_program(program: &Program) -> String {
    let mut out = String::new();
    for def in &program.variants {
        out.push_str("variant ");
        // The word says what the layout is: the shape alone decides a niche,
        // and a variant with no tag, or with a tag of a width its type fixes,
        // says so itself.
        if def.untagged {
            out.push_str("untagged ");
        } else if let Some(width) = def.tagged {
            let _ = write!(out, "tagged(i{}) ", u64::from(width).saturating_mul(8));
        } else if def.niche().is_some() {
            out.push_str("niche ");
        }
        out.push_str(&def.name);
        out.push_str(" {");
        for ctor in &def.ctors {
            out.push(' ');
            out.push_str(&ctor.name);
            // A constructor that holds a struct or an array in memory is
            // written as it holds them.
            let fields: Vec<String> = match &ctor.memory {
                Some(lays) => lays.iter().map(|lay| lay_text(program, lay)).collect(),
                None => ctor.fields.iter().map(|ty| ty_text(program, *ty)).collect(),
            };
            if !fields.is_empty() {
                let _ = write!(out, "({})", fields.join(", "));
            }
            out.push(';');
        }
        out.push_str(" }\n");
    }
    for layout in &program.layouts {
        out.push_str("layout ");
        out.push_str(&layout.name);
        out.push_str(" = struct ");
        let fields: Vec<String> = layout
            .fields
            .iter()
            .map(|field| lay_text(program, field))
            .collect();
        out.push_str(&braces(&fields));
        out.push('\n');
    }
    for symbol in &program.symbols {
        out.push_str("symbol ");
        out.push_str(&symbol.name);
        let mut params: Vec<String> = symbol
            .params
            .iter()
            .map(|ctype| ctype_text(program, *ctype))
            .collect();
        if symbol.variadic {
            params.push("...".to_string());
        }
        let _ = write!(out, "({})", params.join(", "));
        if let Some(result) = symbol.result {
            let _ = write!(out, " -> {}", ctype_text(program, result));
        }
        out.push('\n');
    }
    for declared in &program.declared {
        let _ = writeln!(
            out,
            "declared {}: {}",
            declared.name,
            lay_text(program, &declared.lay)
        );
    }
    for (index, bytes) in program.strings.iter().enumerate() {
        let head = format!("string s{index} = ");
        let text = escape(bytes);
        out.push_str(&head);
        // On one line the bytes stand between two quotes.
        if head.len() + text.len() + 2 <= ONE_LINE {
            let _ = writeln!(out, "\"{text}\"");
        } else {
            print_pieces(bytes, &mut out);
        }
    }
    for (index, def) in program.data.iter().enumerate() {
        let leaves: Vec<String> = def
            .leaves
            .iter()
            .map(|datum| datum_text(program, datum))
            .collect();
        let item = if def.cell { "cell" } else { "data" };
        let head = format!("{item} d{index}: {} = ", lay_text(program, &def.lay));
        // On one line the leaves stand between `{ ` and ` }`, two bytes
        // between each two of them.
        let length = leaves.iter().fold(head.len() + 2, |length, leaf| {
            length.saturating_add(leaf.len()).saturating_add(2)
        });
        out.push_str(&head);
        if length <= ONE_LINE {
            out.push_str(&braces(&leaves));
            out.push('\n');
        } else {
            print_rows(&leaves, &mut out);
        }
    }
    for function in &program.functions {
        if !out.is_empty() {
            out.push('\n');
        }
        print_function(program, function, &mut out);
    }
    if !program.exports.is_empty() && !out.is_empty() {
        out.push('\n');
    }
    for export in &program.exports {
        out.push_str("export ");
        out.push_str(&export.name);
        let params: Vec<String> = export
            .params
            .iter()
            .enumerate()
            .map(|(place, ctype)| {
                let mark = match export.at.get(place) {
                    Some(true) => "at ",
                    _ => "",
                };
                format!("{mark}{}", ctype_text(program, *ctype))
            })
            .collect();
        let _ = write!(out, "({})", params.join(", "));
        if let Some(result) = export.result {
            let mark = if export.into { "into " } else { "" };
            let _ = write!(out, " -> {mark}{}", ctype_text(program, result));
        }
        let name = program
            .function(export.func)
            .map(|function| function.name.clone())
            .unwrap_or_else(|| format!("?{}", export.func.index()));
        let _ = writeln!(out, " = {name}");
    }
    if let Some(main) = program.main {
        if !out.is_empty() {
            out.push('\n');
        }
        let name = program
            .function(main)
            .map(|function| function.name.clone())
            .unwrap_or_else(|| format!("?{}", main.index()));
        let _ = writeln!(out, "main = {name}");
    }
    out
}

/// The leaves of a constant too long for one line, from the `{` that ends
/// its first line to the `}` that is its last: rows of at most [`ROW_WIDTH`]
/// bytes, each with a comma at its end but the last. A leaf wider than a row
/// is a row of its own.
fn print_rows(leaves: &[String], out: &mut String) {
    out.push_str("{\n");
    let mut width = 0usize;
    for (number, leaf) in leaves.iter().enumerate() {
        if number == 0 {
            out.push_str(ROW_INDENT);
            width = ROW_INDENT.len();
        } else if width + 2 + leaf.len() + 1 > ROW_WIDTH {
            out.push_str(",\n");
            out.push_str(ROW_INDENT);
            width = ROW_INDENT.len();
        } else {
            out.push_str(", ");
            width += 2;
        }
        out.push_str(leaf);
        width = width.saturating_add(leaf.len());
    }
    out.push_str("\n}\n");
}

/// The bytes of a string too long for one line, from the `{` that ends its
/// first line to the `}` that is its last: pieces of at most [`ROW_WIDTH`]
/// bytes of text, each a string on a line of its own. A piece ends between
/// two bytes, so no escape is cut.
fn print_pieces(bytes: &[u8], out: &mut String) {
    out.push_str("{\n");
    let mut piece = String::new();
    for byte in bytes {
        let text = escape(std::slice::from_ref(byte));
        // The indent and the two quotes stand around the piece.
        if !piece.is_empty() && ROW_INDENT.len() + piece.len() + text.len() + 2 > ROW_WIDTH {
            let _ = writeln!(out, "{ROW_INDENT}\"{piece}\"");
            piece.clear();
        }
        piece.push_str(&text);
    }
    if !piece.is_empty() {
        let _ = writeln!(out, "{ROW_INDENT}\"{piece}\"");
    }
    out.push_str("}\n");
}

/// The value of one leaf of a constant. The walk keeps its own stack: a
/// value holds the pieces of text still to be written, so a variant that
/// nests deep never goes deep on the machine stack.
fn datum_text(program: &Program, datum: &Datum) -> String {
    /// What is still to be written: a value, or text between two values.
    enum Piece<'a> {
        Datum(&'a Datum),
        Text(&'static str),
        Owned(String),
    }
    let mut out = String::new();
    let mut todo = vec![Piece::Datum(datum)];
    while let Some(piece) = todo.pop() {
        let datum = match piece {
            Piece::Text(text) => {
                out.push_str(text);
                continue;
            }
            Piece::Owned(text) => {
                out.push_str(&text);
                continue;
            }
            Piece::Datum(datum) => datum,
        };
        match datum {
            Datum::I64(value) => {
                let _ = write!(out, "{value}");
            }
            Datum::Int { ty, bits } => {
                let _ = write!(out, "{} {bits}", ty_text(program, *ty));
            }
            Datum::Vector { ty, lanes } => {
                let _ = write!(out, "{} {}", ty.text(), lanes_text(lanes));
            }
            Datum::Null => out.push_str("null"),
            Datum::String(id) => {
                let _ = write!(out, "string s{}", id.index());
            }
            Datum::Data(id) => {
                let _ = write!(out, "data d{}", id.index());
            }
            Datum::Code(id) => {
                let name = program
                    .function(*id)
                    .map(|function| function.name.clone())
                    .unwrap_or_else(|| format!("?{}", id.index()));
                let _ = write!(out, "code {name}");
            }
            Datum::Declared(id) => {
                let name = program
                    .declared(*id)
                    .map_or("?", |declared| declared.name.as_str());
                let _ = write!(out, "declared {name}");
            }
            // The base is written first, inside the brackets, as the
            // instruction of the same name writes its operand.
            Datum::Field { base, of, field } => {
                out.push_str("fieldaddr(");
                todo.push(Piece::Owned(format!(
                    ", {}, {field})",
                    layout_text(program, *of)
                )));
                todo.push(Piece::Datum(base));
            }
            Datum::Elem { base, of, index } => {
                out.push_str("elemaddr(");
                todo.push(Piece::Owned(format!(
                    ", {}, {index})",
                    lay_text(program, of)
                )));
                todo.push(Piece::Datum(base));
            }
            Datum::Make {
                variant,
                ctor,
                fields,
            } => {
                let def = program.variant(*variant);
                let variant_name = def
                    .map(|def| def.name.clone())
                    .unwrap_or_else(|| format!("?{}", variant.index()));
                let ctor_name = def
                    .and_then(|def| def.ctor(*ctor))
                    .map(|ctor| ctor.name.clone())
                    .unwrap_or_else(|| format!("?{ctor}"));
                let _ = write!(out, "{variant_name}.{ctor_name}(");
                todo.push(Piece::Text(")"));
                for (number, field) in fields.iter().enumerate().rev() {
                    todo.push(Piece::Datum(field));
                    if number > 0 {
                        todo.push(Piece::Text(", "));
                    }
                }
            }
        }
    }
    out
}

/// The facts of a parameter or of an `assume`, each after a space.
fn facts_text(facts: &ParamFacts, text: &mut String) {
    if facts.noalias {
        text.push_str(" noalias");
    }
    if facts.readonly {
        text.push_str(" readonly");
    }
    if facts.nonnull {
        text.push_str(" nonnull");
    }
    if facts.dereferenceable != 0 {
        let _ = write!(text, " deref {}", facts.dereferenceable);
    }
    if facts.power_of_two {
        text.push_str(" pow2");
    }
}

/// One function, from its head to its closing brace.
fn print_function(program: &Program, function: &Function, out: &mut String) {
    out.push_str("function ");
    out.push_str(&function.name);
    let params: Vec<String> = function
        .params()
        .iter()
        .enumerate()
        .map(|(index, (value, ty))| {
            let mut text = format!("{}: {}", value_text(*value), ty_text(program, *ty));
            if let Some(facts) = function.facts.params.get(index) {
                facts_text(facts, &mut text);
            }
            text
        })
        .collect();
    let mut results: Vec<String> = function
        .results
        .iter()
        .map(|ty| ty_text(program, *ty))
        .collect();
    // The verifier lets `nonnull` stand only on a function with one result.
    if function.facts.nonnull_result
        && let Some(last) = results.last_mut()
    {
        last.push_str(" nonnull");
    }
    let _ = write!(out, "({}) -> ({})", params.join(", "), results.join(", "));
    if function.facts.total {
        out.push_str(" total");
    }
    match function.facts.inline {
        Inlining::Default => {}
        Inlining::Always => out.push_str(" inline"),
        Inlining::Never => out.push_str(" noinline"),
    }
    if function.facts.cold {
        out.push_str(" cold");
    }
    if let Some(cycle) = function.cycle {
        let _ = write!(out, " cycle {cycle}");
    }
    out.push_str(" {\n");
    let types = program.value_types(function);
    for (index, block) in function.blocks.iter().enumerate() {
        print_block(program, &types, index, block, out);
    }
    out.push_str("}\n");
}

/// One block: its label, its instructions, and how it ends.
fn print_block(
    program: &Program,
    types: &BTreeMap<u32, Ty>,
    index: usize,
    block: &Block,
    out: &mut String,
) {
    let params: Vec<String> = block
        .params
        .iter()
        .map(|(value, ty)| format!("{}: {}", value_text(*value), ty_text(program, *ty)))
        .collect();
    let _ = writeln!(out, "b{index}({}):", params.join(", "));
    for inst in &block.insts {
        print_inst(program, inst, out);
    }
    out.push_str("    ");
    print_end(program, types, &block.end, out);
    out.push('\n');
}

/// One instruction, with the values it defines in front of it.
fn print_inst(program: &Program, inst: &Inst, out: &mut String) {
    out.push_str("    ");
    if !inst.results.is_empty() {
        let results: Vec<String> = inst.results.iter().map(|id| value_text(*id)).collect();
        let _ = write!(out, "{} = ", results.join(", "));
    }
    print_op(program, &inst.op, out);
    out.push('\n');
}

/// The lanes of a vector constant, lane 0 first, in brackets.
fn lanes_text(lanes: &[u64]) -> String {
    let lanes: Vec<String> = lanes.iter().map(u64::to_string).collect();
    format!("[{}]", lanes.join(", "))
}

/// The op of an instruction, without its results.
fn print_op(program: &Program, op: &Op, out: &mut String) {
    match op {
        Op::ConstI64(value) => {
            let _ = write!(out, "const {value}");
        }
        Op::Const { ty, bits } => {
            let _ = write!(out, "const {} {bits}", ty_text(program, *ty));
        }
        Op::ConstVector { ty, lanes } => {
            let _ = write!(out, "const {} {}", ty.text(), lanes_text(lanes));
        }
        Op::Int { op, ty, a, b } => {
            let _ = write!(
                out,
                "int {} {} {}, {}",
                op.text(),
                ty_text(program, *ty),
                value_text(*a),
                value_text(*b)
            );
        }
        Op::IntUnary { op, ty, a } => {
            let _ = write!(
                out,
                "unary {} {} {}",
                op.text(),
                ty_text(program, *ty),
                value_text(*a)
            );
        }
        Op::Splat { ty, a } => {
            let _ = write!(out, "splat {} {}", ty.text(), value_text(*a));
        }
        Op::Shuffle {
            ty,
            out: to,
            a,
            b,
            mask,
        } => {
            let indices: Vec<String> = mask.iter().map(u32::to_string).collect();
            let _ = write!(
                out,
                "shuffle {} {}, {} to {} [{}]",
                ty.text(),
                value_text(*a),
                value_text(*b),
                to.text(),
                indices.join(", ")
            );
        }
        Op::Extract { ty, v, index } => {
            let _ = write!(
                out,
                "extract {} {}, {}",
                ty.text(),
                value_text(*v),
                value_text(*index)
            );
        }
        Op::Insert { ty, v, index, a } => {
            let _ = write!(
                out,
                "insert {} {}, {}, {}",
                ty.text(),
                value_text(*v),
                value_text(*index),
                value_text(*a)
            );
        }
        Op::VectorInt { op, ty, a, b } => {
            let _ = write!(
                out,
                "int {} {} {}, {}",
                op.text(),
                ty.text(),
                value_text(*a),
                value_text(*b)
            );
        }
        Op::VectorUnary { op, ty, a } => {
            let _ = write!(out, "unary {} {} {}", op.text(), ty.text(), value_text(*a));
        }
        Op::VectorCompare { op, ty, a, b } => {
            let _ = write!(
                out,
                "compare {} {} {}, {}",
                op.text(),
                ty.text(),
                value_text(*a),
                value_text(*b)
            );
        }
        Op::VectorSelect { ty, mask, a, b } => {
            let _ = write!(
                out,
                "select {} {}, {}, {}",
                ty.text(),
                value_text(*mask),
                value_text(*a),
                value_text(*b)
            );
        }
        Op::VectorReduce { op, ty, a } => {
            let _ = write!(out, "reduce {} {} {}", op.text(), ty.text(), value_text(*a));
        }
        Op::IntWide {
            op,
            ty,
            a,
            b,
            carry,
        } => {
            let _ = write!(
                out,
                "wide {} {} {}, {}",
                op.text(),
                ty_text(program, *ty),
                value_text(*a),
                value_text(*b)
            );
            if let Some(carry) = carry {
                let _ = write!(out, ", {}", value_text(*carry));
            }
        }
        Op::IntChecked {
            op,
            signed,
            ty,
            a,
            b,
            option,
        } => {
            let _ = write!(
                out,
                "checked {}{} {} {}, {} : {}",
                op.text(),
                signed_text(*signed),
                ty_text(program, *ty),
                value_text(*a),
                value_text(*b),
                ty_text(program, Ty::Variant(*option))
            );
        }
        Op::IntCompare { op, ty, a, b, dec } => {
            let _ = write!(
                out,
                "compare {} {} {}, {} : {}",
                op.text(),
                ty_text(program, *ty),
                value_text(*a),
                value_text(*b),
                ty_text(program, Ty::Variant(*dec))
            );
        }
        Op::Convert {
            from,
            signed,
            to,
            a,
        } => {
            let _ = write!(
                out,
                "convert{} {} to {} {}",
                signed_text(*signed),
                ty_text(program, *from),
                ty_text(program, *to),
                value_text(*a)
            );
        }
        Op::ConvertChecked {
            from,
            from_signed,
            to,
            to_signed,
            a,
            option,
        } => {
            let _ = write!(
                out,
                "convert checked{} {} to{} {} {} : {}",
                signed_text(*from_signed),
                ty_text(program, *from),
                signed_text(*to_signed),
                ty_text(program, *to),
                value_text(*a),
                ty_text(program, Ty::Variant(*option))
            );
        }
        Op::Bitcast { from, to, a } => {
            let _ = write!(
                out,
                "bitcast {} to {} {}",
                ty_text(program, *from),
                ty_text(program, *to),
                value_text(*a)
            );
        }
        Op::FloatSign { op, ty, a, b } => {
            let _ = write!(
                out,
                "sign {} {} {}",
                op.text(),
                ty_text(program, *ty),
                value_text(*a)
            );
            if let Some(b) = b {
                let _ = write!(out, ", {}", value_text(*b));
            }
        }
        Op::FloatArith { op, ty, a, b, c } => {
            let _ = write!(
                out,
                "farith {} {} {}",
                op.text(),
                ty_text(program, *ty),
                value_text(*a)
            );
            for more in [b, c].into_iter().flatten() {
                let _ = write!(out, ", {}", value_text(*more));
            }
        }
        Op::FloatTest { test, ty, a, dec } => {
            let _ = write!(
                out,
                "ftest {} {} {} : {}",
                test.text(),
                ty_text(program, *ty),
                value_text(*a),
                ty_text(program, Ty::Variant(*dec))
            );
        }
        Op::FloatCompare { op, ty, a, b, dec } => {
            let _ = write!(
                out,
                "fcompare {} {} {}, {} : {}",
                op.text(),
                ty_text(program, *ty),
                value_text(*a),
                value_text(*b),
                ty_text(program, Ty::Variant(*dec))
            );
        }
        Op::FloatToInt {
            from,
            to,
            signed,
            a,
        } => {
            let _ = write!(
                out,
                "fptoint{} {} to {} {}",
                signed_text(*signed),
                ty_text(program, *from),
                ty_text(program, *to),
                value_text(*a)
            );
        }
        Op::FloatConvert { from, to, a } => {
            let _ = write!(
                out,
                "fpconvert {} to {} {}",
                ty_text(program, *from),
                ty_text(program, *to),
                value_text(*a)
            );
        }
        Op::IntToFloat {
            from,
            signed,
            to,
            a,
        } => {
            let _ = write!(
                out,
                "inttofp{} {} to {} {}",
                signed_text(*signed),
                ty_text(program, *from),
                ty_text(program, *to),
                value_text(*a)
            );
        }
        Op::ConstNull => out.push_str("null"),
        Op::ConstString(id) => {
            let _ = write!(out, "string s{}", id.index());
        }
        Op::ConstData(id) => {
            let _ = write!(out, "data d{}", id.index());
        }
        Op::ConstDeclared(id) => {
            let name = program
                .declared(*id)
                .map_or("?", |declared| declared.name.as_str());
            let _ = write!(out, "declared {name}");
        }
        Op::ConstCode(id) => {
            let name = program
                .function(*id)
                .map(|function| function.name.clone())
                .unwrap_or_else(|| format!("?{}", id.index()));
            let _ = write!(out, "code {name}");
        }
        Op::SizeOf(lay) => {
            let _ = write!(out, "sizeof {}", lay_text(program, lay));
        }
        Op::Equal { a, b, dec } => print_named("equal", *a, *b, *dec, program, out),
        Op::Unequal { a, b, dec } => print_named("unequal", *a, *b, *dec, program, out),
        Op::Make {
            variant,
            ctor,
            fields,
        } => {
            let def = program.variant(*variant);
            let variant_name = def
                .map(|def| def.name.clone())
                .unwrap_or_else(|| format!("?{}", variant.index()));
            let ctor_name = def
                .and_then(|def| def.ctor(*ctor))
                .map(|ctor| ctor.name.clone())
                .unwrap_or_else(|| format!("?{ctor}"));
            let _ = write!(out, "make {variant_name}.{ctor_name}({})", values(fields));
        }
        Op::FieldAddr { base, of, field } => {
            let _ = write!(
                out,
                "fieldaddr {}, {}, {field}",
                value_text(*base),
                layout_text(program, *of)
            );
        }
        Op::ElemAddr {
            base,
            of,
            index,
            in_bounds,
        } => {
            out.push_str("elemaddr");
            if *in_bounds {
                out.push_str(" inbounds");
            }
            let _ = write!(
                out,
                " {}, {}, {}",
                value_text(*base),
                lay_text(program, of),
                value_text(*index)
            );
        }
        Op::Load {
            from,
            ty,
            volatile,
            unaligned,
        } => {
            let _ = write!(
                out,
                "load{}{} {} : {}",
                volatile_text(*volatile),
                unaligned_text(*unaligned),
                value_text(*from),
                ty_text(program, *ty)
            );
        }
        Op::Store {
            to,
            value,
            volatile,
            unaligned,
        } => {
            let _ = write!(
                out,
                "store{}{} {}, {}",
                volatile_text(*volatile),
                unaligned_text(*unaligned),
                value_text(*to),
                value_text(*value)
            );
        }
        Op::AtomicLoad { from, order } => {
            let _ = write!(out, "atomicload {} {}", order.text(), value_text(*from));
        }
        Op::AtomicStore { to, value, order } => {
            let _ = write!(
                out,
                "atomicstore {} {}, {}",
                order.text(),
                value_text(*to),
                value_text(*value)
            );
        }
        Op::AtomicExchange {
            at,
            expected,
            desired,
            success,
            failure,
            dec,
        } => {
            let _ = write!(
                out,
                "atomicexchange {} {} {}, {}, {} : {}",
                success.text(),
                failure.text(),
                value_text(*at),
                value_text(*expected),
                value_text(*desired),
                ty_text(program, Ty::Variant(*dec))
            );
        }
        Op::AtomicRmw { op, at, by, order } => {
            let _ = write!(
                out,
                "atomic{} {} {}, {}",
                op.text(),
                order.text(),
                value_text(*at),
                value_text(*by)
            );
        }
        Op::Fence { order } => {
            let _ = write!(out, "fence {}", order.text());
        }
        Op::Assume { value, facts } => {
            let _ = write!(out, "assume {}", value_text(*value));
            facts_text(facts, out);
        }
        Op::ByteOf { number } => {
            let _ = write!(out, "byteof {}", value_text(*number));
        }
        Op::NumberOf { byte } => {
            let _ = write!(out, "numberof {}", value_text(*byte));
        }
        Op::Freeze { byte } => {
            let _ = write!(out, "freeze {}", value_text(*byte));
        }
        Op::Address { of } => {
            let _ = write!(out, "address {}", value_text(*of));
        }
        Op::Offset { base, by } => {
            let _ = write!(out, "offset {}, {}", value_text(*base), value_text(*by));
        }
        Op::Expose { of } => {
            let _ = write!(out, "expose {}", value_text(*of));
        }
        Op::FromExposed { number } => {
            let _ = write!(out, "fromexposed {}", value_text(*number));
        }
        Op::ThreadCreate { handle, entry, arg } => {
            let name = program
                .function(*entry)
                .map(|function| function.name.clone())
                .unwrap_or_else(|| format!("?{}", entry.index()));
            let _ = write!(
                out,
                "threadcreate {}, {name}, {}",
                value_text(*handle),
                value_text(*arg)
            );
        }
        Op::ThreadJoin { thread } => {
            let _ = write!(out, "threadjoin {}", value_text(*thread));
        }
        Op::Slot(lay) => {
            let _ = write!(out, "slot {}", lay_text(program, lay));
        }
        Op::Alloca { of, count } => {
            let _ = write!(
                out,
                "alloca {}, {}",
                lay_text(program, of),
                value_text(*count)
            );
        }
        Op::Call { func, args } => {
            let name = program
                .function(*func)
                .map(|function| function.name.clone())
                .unwrap_or_else(|| format!("?{}", func.index()));
            let _ = write!(out, "call {name}({})", values(args));
        }
        Op::CallCode {
            code,
            params,
            results,
            args,
        } => {
            let params: Vec<String> = params.iter().map(|ty| ty_text(program, *ty)).collect();
            let results: Vec<String> = results.iter().map(|ty| ty_text(program, *ty)).collect();
            let _ = write!(
                out,
                "callcode {}({}) : ({}) -> ({})",
                value_text(*code),
                values(args),
                params.join(", "),
                results.join(", ")
            );
        }
        Op::CallSymbol { symbol, args } => {
            let _ = write!(out, "callsymbol {}", symbol_call(program, *symbol, args));
        }
        Op::CallSymbolInto { symbol, args, into } => {
            let _ = write!(
                out,
                "callsymbol {} into {}",
                symbol_call(program, *symbol, args),
                value_text(*into)
            );
        }
    }
}

/// The symbol a `callsymbol` names and its arguments: `name(v1, at v2)`.
fn symbol_call(program: &Program, symbol: SymbolId, args: &[CArg]) -> String {
    let name = program
        .symbol(symbol)
        .map(|symbol| symbol.name.clone())
        .unwrap_or_else(|| format!("?{}", symbol.index()));
    let args: Vec<String> = args
        .iter()
        .map(|arg| match arg {
            CArg::Leaf(value) => value_text(*value),
            CArg::Struct(layout, leaves) => {
                format!("{}{{{}}}", layout_text(program, *layout), values(leaves))
            }
            CArg::Block(at) => format!("at {}", value_text(*at)),
        })
        .collect();
    format!("{name}({})", args.join(", "))
}

/// The ops that give back a variant and name it after a colon.
fn print_named(
    name: &str,
    a: ValueId,
    b: ValueId,
    variant: VariantId,
    program: &Program,
    out: &mut String,
) {
    let _ = write!(
        out,
        "{name} {}, {} : {}",
        value_text(a),
        value_text(b),
        ty_text(program, Ty::Variant(variant))
    );
}

/// How a block ends.
fn print_end(program: &Program, types: &BTreeMap<u32, Ty>, end: &End, out: &mut String) {
    match end {
        End::Jump { to, args } => {
            let _ = write!(out, "jump b{}({})", to.index(), values(args));
        }
        End::Switch { on, arms } => {
            // The arm of a constructor is written by its name, which needs the
            // variant of the value being taken apart.
            let def = match types.get(&on.index()) {
                Some(Ty::Variant(id)) => program.variant(*id),
                _ => None,
            };
            let arms: Vec<String> = arms
                .iter()
                .map(|(number, block)| {
                    // An arm that names no constructor prints as `?` and its
                    // number, like every other id that names nothing, so that a
                    // program that is broken never prints as one that is not.
                    let name = def
                        .and_then(|def| def.ctor(*number))
                        .map(|ctor| ctor.name.clone())
                        .unwrap_or_else(|| format!("?{number}"));
                    format!("{name} => b{}", block.index())
                })
                .collect();
            let _ = write!(out, "switch {} {}", value_text(*on), braces(&arms));
        }
        End::Return(results) => {
            out.push_str("return");
            if !results.is_empty() {
                let _ = write!(out, " {}", values(results));
            }
        }
        End::TailCall { func, args } => {
            let name = program
                .function(*func)
                .map(|function| function.name.clone())
                .unwrap_or_else(|| format!("?{}", func.index()));
            let _ = write!(out, "tailcall {name}({})", values(args));
        }
        End::Unreachable => out.push_str("unreachable"),
    }
}

/// A list between braces. An empty one is `{ }`.
fn braces(items: &[String]) -> String {
    if items.is_empty() {
        return "{ }".to_string();
    }
    format!("{{ {} }}", items.join(", "))
}

/// A list of values, separated by commas.
fn values(list: &[ValueId]) -> String {
    let texts: Vec<String> = list.iter().map(|id| value_text(*id)).collect();
    texts.join(", ")
}

/// How a value is written: `v` and its number.
fn value_text(value: ValueId) -> String {
    format!("v{}", value.index())
}

/// How a type is written. A variant is written by its name.
fn ty_text(program: &Program, ty: Ty) -> String {
    match ty {
        Ty::I64 => "i64".to_string(),
        Ty::I32 => "i32".to_string(),
        Ty::I16 => "i16".to_string(),
        Ty::I8 => "i8".to_string(),
        Ty::F32 => "f32".to_string(),
        Ty::F64 => "f64".to_string(),
        Ty::Vector(vector) => vector.text(),
        Ty::Byte => "byte".to_string(),
        Ty::Ptr => "ptr".to_string(),
        Ty::Code => "code".to_string(),
        Ty::Variant(id) => program
            .variant(id)
            .map(|def| def.name.clone())
            .unwrap_or_else(|| format!("?{}", id.index())),
    }
}

/// How a struct layout is named.
fn layout_text(program: &Program, id: LayoutId) -> String {
    match program.layout(id) {
        Some(def) => def.name.clone(),
        None => format!("?{}", id.index()),
    }
}

/// How a place in memory is written: a struct by its name, a leaf by its type,
/// a bounded integer as `ty in lo..=hi`, an array as `[lay; n]`, and what is
/// at alignment 1 as `unaligned lay`.
fn lay_text(program: &Program, lay: &Lay) -> String {
    // Arrays of arrays are written from the inside out, with no recursion.
    // A count is `None` for a mark of alignment 1.
    let mut around: Vec<Option<u64>> = Vec::new();
    let mut inner = lay;
    let mut text = loop {
        match inner {
            Lay::Array { of, count } => {
                around.push(Some(*count));
                inner = of;
            }
            Lay::Unaligned(of) => {
                around.push(None);
                inner = of;
            }
            Lay::Leaf(ty) => break ty_text(program, *ty),
            Lay::Bounded { of, lo, hi } => {
                break format!("{} in {lo}..={hi}", ty_text(program, *of));
            }
            Lay::Struct(id) => break layout_text(program, *id),
        }
    };
    for mark in around.iter().rev() {
        text = match mark {
            Some(count) => format!("[{text}; {count}]"),
            None => format!("unaligned {text}"),
        };
    }
    text
}

/// The word an instruction carries when its numbers are signed.
fn signed_text(signed: bool) -> &'static str {
    if signed { " signed" } else { "" }
}

/// The word a `load` or a `store` carries when its address may be any.
fn unaligned_text(unaligned: bool) -> &'static str {
    if unaligned { " unaligned" } else { "" }
}

/// The word a `load` or a `store` carries when it is volatile.
fn volatile_text(volatile: bool) -> &'static str {
    if volatile { " volatile" } else { "" }
}

/// How a C type is written. A struct is named by its layout.
fn ctype_text(program: &Program, ctype: CType) -> String {
    match ctype {
        CType::Leaf(ty) => ty_text(program, ty),
        CType::Signed(ty) => format!("signed {}", ty_text(program, ty)),
        CType::ConstPtr => "const ptr".to_string(),
        CType::Int => "int".to_string(),
        CType::Struct(id) => layout_text(program, id),
    }
}

/// The bytes of a string constant, between the quotes. The six escapes of
/// `lang.md` 2.1 are the only ones, and every other byte outside printable
/// ASCII is written `\xHH`.
fn escape(bytes: &[u8]) -> String {
    let mut out = String::new();
    for &byte in bytes {
        match byte {
            b'\n' => out.push_str("\\n"),
            b'\t' => out.push_str("\\t"),
            b'\\' => out.push_str("\\\\"),
            b'"' => out.push_str("\\\""),
            0 => out.push_str("\\0"),
            0x20..=0x7e => out.push(char::from(byte)),
            _ => {
                let _ = write!(out, "\\x{byte:02x}");
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rir::{BlockId, CtorDef, FuncId, StringId, StructDef, VariantDef};

    #[test]
    fn an_empty_program_is_an_empty_text() {
        assert_eq!(print_program(&Program::new()), "");
    }

    #[test]
    fn a_variant_prints_its_constructors() {
        let mut program = Program::new();
        program.variants.push(VariantDef {
            name: "OptionI64".to_string(),
            ctors: vec![
                CtorDef {
                    name: "some".to_string(),
                    fields: vec![Ty::I64],
                    memory: None,
                },
                CtorDef {
                    name: "none".to_string(),
                    fields: Vec::new(),
                    memory: None,
                },
            ],
            untagged: false,
            tagged: None,
        });
        assert_eq!(
            print_program(&program),
            "variant OptionI64 { some(i64); none; }\n"
        );
    }

    #[test]
    fn a_leaf_field_is_written_as_its_type() {
        let mut program = Program::new();
        program.layouts.push(StructDef {
            name: "Node".to_string(),
            fields: vec![Lay::Leaf(Ty::I64), Lay::Leaf(Ty::Ptr)],
        });
        program.layouts.push(StructDef {
            name: "Pair".to_string(),
            fields: vec![Lay::Struct(LayoutId::new(0)), Lay::Leaf(Ty::Code)],
        });
        assert_eq!(
            print_program(&program),
            "layout Node = struct { i64, ptr }\nlayout Pair = struct { Node, code }\n"
        );
    }

    #[test]
    fn an_empty_struct_prints_empty_braces() {
        let mut program = Program::new();
        program.layouts.push(StructDef {
            name: "Unit".to_string(),
            fields: Vec::new(),
        });
        assert_eq!(print_program(&program), "layout Unit = struct { }\n");
    }

    #[test]
    fn a_symbol_with_no_result_has_no_arrow() {
        let mut program = Program::new();
        program.symbols.push(crate::rir::Symbol {
            name: "exit".to_string(),
            params: vec![CType::Int],
            variadic: false,
            result: None,
        });
        assert_eq!(print_program(&program), "symbol exit(int)\n");
    }

    #[test]
    fn c_int_is_written_int() {
        let mut program = Program::new();
        program.symbols.push(crate::rir::Symbol {
            name: "puts".to_string(),
            params: vec![CType::Leaf(Ty::Ptr)],
            variadic: false,
            result: Some(CType::Int),
        });
        assert_eq!(print_program(&program), "symbol puts(ptr) -> int\n");
    }

    #[test]
    fn the_escapes_of_a_string_are_the_six_of_the_language() {
        assert_eq!(escape(b"a\n\t\\\"\0b"), "a\\n\\t\\\\\\\"\\0b");
        assert_eq!(escape(&[0xff, 0x01, b'z']), "\\xff\\x01z");
    }

    #[test]
    fn an_unknown_id_prints_a_question_mark() {
        let mut program = Program::new();
        program.main = Some(FuncId::new(4));
        assert_eq!(print_program(&program), "main = ?4\n");
        assert_eq!(ty_text(&program, Ty::Variant(VariantId::new(1))), "?1");
        assert_eq!(layout_text(&program, LayoutId::new(0)), "?0");
        let mut out = String::new();
        print_op(&program, &Op::ConstString(StringId::new(2)), &mut out);
        assert_eq!(out, "string s2");
    }

    #[test]
    fn an_arm_that_names_no_constructor_prints_a_question_mark() {
        let program = Program::new();
        let end = End::Switch {
            on: ValueId::new(0),
            arms: vec![(0, BlockId::new(1)), (3, BlockId::new(2))],
        };
        let mut out = String::new();
        // Nothing says what the value is, so no arm has a name.
        print_end(&program, &BTreeMap::new(), &end, &mut out);
        assert_eq!(out, "switch v0 { ?0 => b1, ?3 => b2 }");
    }
}
