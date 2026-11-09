//! The C ABI of `CallSymbol`.
//!
//! `clang` is the specification, as it is for `layout.rs`. The first test
//! writes a C file that declares and calls a list of prototypes, runs
//! `clang -S -emit-llvm -O0 -target TRIPLE` on it for both first targets,
//! reads the `declare` line of each prototype, and compares its result and
//! parameter types, its `byval`, its `sret` and its `align` with what
//! `crate::abi` and the emitter write for the same symbol of the RIR.
//!
//! `clang` names the struct in `byval(%struct.S)` where the emitter writes
//! `byval([N x i64])`, so the size of the named struct is read from the
//! `%struct.S = type { .. }` line of the same module. Attributes `clang` adds
//! beyond these (`dead_on_unwind`, `writable`, `noundef`) are not compared.
//!
//! `clang` is never skipped: a machine without one fails these tests.

use crate::rir_lib;
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use lus_backend::abi::{AbiError, Pass, classify, crossing};
use lus_backend::layout::{Layouts, Target};
use lus_backend::llvm::ty::symbol_declaration;
use lus_backend::llvm::{EmitError, EmitOptions, emit};
use lus_backend::lower::{Entries, lower_entries};
use lus_backend::rir::verify::verify;
use lus_backend::rir::{
    CArg, CType, Lay, LayoutId, MOST_LEAVES, Program, StructDef, Symbol, SymbolId, Ty, ValueId,
    VariantId,
};
use lus_elab::files::{DiskFiles, Files, ReadError};
use lus_elab::{collect, load, passes, top};
use lus_term::ids::{GlobalId, Name};
use lus_testkit::with_big_stack;

/// The C declarations every prototype below is written over.
const C_TYPES: &str = r#"#include <stdint.h>

typedef uint16_t __attribute__((aligned(1))) u16u;
typedef uint32_t __attribute__((aligned(1))) u32u;
typedef uint64_t __attribute__((aligned(1))) u64u;

struct w1 { uint64_t a; };
struct w2 { uint64_t a; uint64_t b; };
struct w3 { uint64_t a; uint64_t b; uint64_t c; };
struct w4 { uint64_t a; uint64_t b; uint64_t c; uint64_t d; };
struct p1 { void *a; };
struct pw { void *a; uint64_t b; };
struct wp { uint64_t a; void *b; };
struct pp { void *a; void *b; };
struct inner { uint64_t a; void *b; };
struct nest { struct inner in; };
struct nest3 { uint64_t a; struct inner in; };
struct v1 { uint8_t tag; };
struct v3 { uint8_t tag; };
struct OptionI64 { uint8_t tag; union { uint64_t some; } payload; };
struct Either { uint8_t tag; union { uint64_t word; void *address; } payload; };
struct Swapped { uint8_t tag; union { void *address; uint64_t word; } payload; };
struct Wide { uint8_t tag; union { struct { uint64_t a; uint64_t b; } big; } payload; };
struct a2 { uint64_t a[2]; };
struct pa2 { void *a[2]; };
struct pa1 { void *a[1]; };
struct wa3 { uint64_t n; void *p[1]; uint64_t a[2]; };
struct aa { uint64_t a[1][2]; };
struct b1 { uint8_t a; };
struct b2 { uint8_t a; uint8_t b; };
struct b3 { uint8_t a[3]; };
struct s1 { uint16_t a; };
struct m4 { uint8_t a; uint16_t b; };
struct h1 { uint32_t a; };
struct m8 { uint32_t a; uint8_t b; };
struct m5 { uint8_t a[5]; };
struct m12 { uint8_t a; uint32_t b; uint16_t c; };
struct t12 { uint32_t a; uint32_t b; uint32_t c; };
struct w9 { uint64_t a; uint8_t b; };
struct b9 { uint8_t a; uint64_t b; };
struct a9 { uint8_t a[9]; };
struct a16 { uint8_t a[16]; };
struct wh { uint64_t a; uint32_t b; };
struct hw { uint32_t a; uint64_t b; };
struct ph { void *a; uint32_t b; };
struct hp { uint16_t a; void *b; };
struct big { uint8_t a; uint16_t b; uint32_t c; uint64_t d; uint8_t e; };
struct t20 { uint32_t a[5]; };
struct s20 { uint16_t a[10]; };
struct c20 { uint8_t a[20]; };
struct yb { unsigned char a; int8_t b; int16_t c; };
struct OptB { uint8_t tag; union { uint8_t some; } payload; };
struct OptH { uint8_t tag; union { uint32_t some; } payload; };
struct BH { uint8_t tag; union { uint8_t a; uint32_t b; } payload; };
struct HB { uint8_t tag; union { uint32_t a; uint8_t b; } payload; };
struct BS { uint8_t tag; union { struct { uint8_t a; uint32_t b; } x; uint16_t y; } payload; };
struct SP { uint8_t tag; union { uint16_t a; void *b; } payload; };
struct PS { uint8_t tag; union { void *a; uint16_t b; } payload; };
struct HH { uint8_t tag; union { struct { uint32_t a; uint32_t b; } x; uint64_t y; } payload; };
struct BB { uint8_t tag; union { struct { uint8_t a; uint8_t b; } x; uint8_t y; } payload; };
struct TH { uint8_t tag; union { struct { uint16_t a; uint16_t b; uint16_t c; } x; uint32_t y; } payload; };
struct p5 { uint8_t a; u32u b; };
struct p8 { uint8_t a; u32u b; uint16_t c; };
struct p9 { uint8_t a; u64u b; };
struct pa { u32u a; u32u b; };
struct UPick { union { struct { uint64_t a; uint64_t b; } wide; uint32_t narrow; } u; };
struct UBS { union { struct { uint8_t a; uint32_t b; } x; uint16_t y; } u; };
struct UHP { union { uint32_t a; void *b; } u; };
struct UBig { union { struct { uint64_t a; uint64_t b; uint64_t c; } x; uint8_t y; } u; };
struct p12 { u32u a; uint8_t b; u32u c; uint8_t d; u16u e; };
struct p17 { uint8_t a; u64u b; u64u c; };
struct al { uint8_t a; uint8_t pad[3]; u32u b; };
struct f1 { float a; };
struct f2 { float a; float b; };
struct f3 { float a; float b; float c; };
struct f4 { float a; float b; float c; float d; };
struct f5 { float a[5]; };
struct d1 { double a; };
struct d2 { double a; double b; };
struct d3 { double a; double b; double c; };
struct d4 { double a[4]; };
struct fd { float a; double b; };
struct df { double a; float b; };
struct fh { float a; uint32_t b; };
struct hf { uint32_t a; float b; };
struct dw { double a; uint64_t b; };
struct wd { uint64_t a; double b; };
struct ffw { float a; float b; uint64_t c; };
struct fb { float a; uint8_t b; };
struct fn3 { struct f2 in; float c; };
struct OptD { uint8_t tag; union { double some; } payload; };
struct UDW { union { double a; uint64_t b; } u; };
struct UFF { union { float a; struct { float x; float y; } b; } u; };
"#;

/// The same types in the text form of the RIR. A variant crosses as the tag
/// and the payload (lang.md 5), which is the struct with a union above it:
/// each tag here is one byte, which holds the number of the last
/// constructor.
const RIR_TYPES: &str = r#"variant Dec { yes; no; }
variant Colour { red; green; blue; }
variant OptionI64 { some(i64); none; }
variant Either { word(i64); address(ptr); }
variant Swapped { address(ptr); word(i64); }
variant Wide { big(i64, i64); none; }
variant niche OptPtr { some(ptr); none; }
layout w1 = struct { i64 }
layout w2 = struct { i64, i64 }
layout w3 = struct { i64, i64, i64 }
layout w4 = struct { i64, i64, i64, i64 }
layout p1 = struct { ptr }
layout pw = struct { ptr, i64 }
layout wp = struct { i64, ptr }
layout pp = struct { ptr, ptr }
layout inner = struct { i64, ptr }
layout nest = struct { inner }
layout nest3 = struct { i64, inner }
layout v1 = struct { Dec }
layout v3 = struct { Colour }
layout a2 = struct { [i64; 2] }
layout pa2 = struct { [ptr; 2] }
layout pa1 = struct { [ptr; 1] }
layout wa3 = struct { i64, [ptr; 1], [i64; 2] }
layout aa = struct { [[i64; 2]; 1] }
variant OptB { some(i8); none; }
variant OptH { some(i32); none; }
variant BH { a(i8); b(i32); }
variant HB { a(i32); b(i8); }
variant BS { x(i8, i32); y(i16); }
variant SP { a(i16); b(ptr); }
variant PS { a(ptr); b(i16); }
variant HH { x(i32, i32); y(i64); }
variant BB { x(i8, i8); y(i8); }
variant TH { x(i16, i16, i16); y(i32); }
variant untagged UPick { wide(i64, i64); narrow(i32); }
variant untagged UBS { x(i8, i32); y(i16); }
variant untagged UHP { a(i32); b(ptr); }
variant untagged UBig { x(i64, i64, i64); y(i8); }
layout b1 = struct { i8 }
layout b2 = struct { i8, i8 }
layout b3 = struct { [i8; 3] }
layout s1 = struct { i16 }
layout m4 = struct { i8, i16 }
layout h1 = struct { i32 }
layout m8 = struct { i32, i8 }
layout m5 = struct { [i8; 5] }
layout m12 = struct { i8, i32, i16 }
layout t12 = struct { i32, i32, i32 }
layout w9 = struct { i64, i8 }
layout b9 = struct { i8, i64 }
layout a9 = struct { [i8; 9] }
layout a16 = struct { [i8; 16] }
layout wh = struct { i64, i32 }
layout hw = struct { i32, i64 }
layout ph = struct { ptr, i32 }
layout hp = struct { i16, ptr }
layout big = struct { i8, i16, i32, i64, i8 }
layout t20 = struct { [i32; 5] }
layout s20 = struct { [i16; 10] }
layout c20 = struct { [i8; 20] }
layout yb = struct { byte, i8, i16 }
layout p5 = struct { i8, unaligned i32 }
layout p8 = struct { i8, unaligned i32, i16 }
layout p9 = struct { i8, unaligned i64 }
layout pa = struct { unaligned i32, unaligned i32 }
layout p12 = struct { unaligned i32, i8, unaligned i32, i8, unaligned i16 }
layout p17 = struct { i8, unaligned i64, unaligned i64 }
layout al = struct { i8, [i8; 3], unaligned i32 }
layout f1 = struct { f32 }
layout f2 = struct { f32, f32 }
layout f3 = struct { f32, f32, f32 }
layout f4 = struct { f32, f32, f32, f32 }
layout f5 = struct { [f32; 5] }
layout d1 = struct { f64 }
layout d2 = struct { f64, f64 }
layout d3 = struct { f64, f64, f64 }
layout d4 = struct { [f64; 4] }
layout fd = struct { f32, f64 }
layout df = struct { f64, f32 }
layout fh = struct { f32, i32 }
layout hf = struct { i32, f32 }
layout dw = struct { f64, i64 }
layout wd = struct { i64, f64 }
layout ffw = struct { f32, f32, i64 }
layout fb = struct { f32, i8 }
layout fn3 = struct { f2, f32 }
variant OptD { some(f64); none; }
variant untagged UDW { a(f64); b(i64); }
variant untagged UFF { a(f32); b(f32, f32); }
"#;

/// One prototype the C compiler and this crate have to agree on.
struct Case {
    /// The name of the C function, which is the name of the symbol too.
    name: &'static str,
    /// The C type of the result, `void` when there is none.
    result: &'static str,
    /// The C type of each parameter, in order.
    params: &'static [&'static str],
    /// The same prototype as a symbol of the RIR, in the text form.
    symbol: &'static str,
}

/// Every prototype, in the order the C file declares them.
const CASES: &[Case] = &[
    // Structs of one, two, three and four words.
    Case {
        name: "f_w1",
        result: "void",
        params: &["struct w1"],
        symbol: "symbol f_w1(w1)",
    },
    Case {
        name: "f_w2",
        result: "void",
        params: &["struct w2"],
        symbol: "symbol f_w2(w2)",
    },
    Case {
        name: "f_w3",
        result: "void",
        params: &["struct w3"],
        symbol: "symbol f_w3(w3)",
    },
    Case {
        name: "f_w4",
        result: "void",
        params: &["struct w4"],
        symbol: "symbol f_w4(w4)",
    },
    // A pointer word first, second and both.
    Case {
        name: "f_p1",
        result: "void",
        params: &["struct p1"],
        symbol: "symbol f_p1(p1)",
    },
    Case {
        name: "f_pw",
        result: "void",
        params: &["struct pw"],
        symbol: "symbol f_pw(pw)",
    },
    Case {
        name: "f_wp",
        result: "void",
        params: &["struct wp"],
        symbol: "symbol f_wp(wp)",
    },
    Case {
        name: "f_pp",
        result: "void",
        params: &["struct pp"],
        symbol: "symbol f_pp(pp)",
    },
    // Nested structs.
    Case {
        name: "f_nest",
        result: "void",
        params: &["struct nest"],
        symbol: "symbol f_nest(nest)",
    },
    Case {
        name: "f_nest3",
        result: "void",
        params: &["struct nest3"],
        symbol: "symbol f_nest3(nest3)",
    },
    // A struct after five and after six word arguments.
    Case {
        name: "f_after5",
        result: "void",
        params: &[
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "struct w2",
        ],
        symbol: "symbol f_after5(i64, i64, i64, i64, i64, w2)",
    },
    Case {
        name: "f_after6",
        result: "void",
        params: &[
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "struct w2",
        ],
        symbol: "symbol f_after6(i64, i64, i64, i64, i64, i64, w2)",
    },
    Case {
        name: "f_after4",
        result: "void",
        params: &[
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "struct w2",
            "uint64_t",
        ],
        symbol: "symbol f_after4(i64, i64, i64, i64, w2, i64)",
    },
    // Two structs that compete for the last registers, and a word after them.
    Case {
        name: "f_compete",
        result: "void",
        params: &[
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "struct w2",
            "struct w2",
            "uint64_t",
        ],
        symbol: "symbol f_compete(i64, i64, i64, i64, w2, w2, i64)",
    },
    Case {
        name: "f_compete2",
        result: "void",
        params: &[
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "struct w2",
            "struct w2",
            "uint64_t",
        ],
        symbol: "symbol f_compete2(i64, i64, i64, w2, w2, i64)",
    },
    // A struct result of each size, with and without struct parameters.
    Case {
        name: "g_w1",
        result: "struct w1",
        params: &[],
        symbol: "symbol g_w1() -> w1",
    },
    Case {
        name: "g_w2",
        result: "struct w2",
        params: &[],
        symbol: "symbol g_w2() -> w2",
    },
    Case {
        name: "g_w3",
        result: "struct w3",
        params: &[],
        symbol: "symbol g_w3() -> w3",
    },
    Case {
        name: "g_w4",
        result: "struct w4",
        params: &[],
        symbol: "symbol g_w4() -> w4",
    },
    Case {
        name: "g_p1",
        result: "struct p1",
        params: &[],
        symbol: "symbol g_p1() -> p1",
    },
    Case {
        name: "g_wp",
        result: "struct wp",
        params: &[],
        symbol: "symbol g_wp() -> wp",
    },
    Case {
        name: "g_pp",
        result: "struct pp",
        params: &[],
        symbol: "symbol g_pp() -> pp",
    },
    // `sret` takes the first register on x86-64, so what follows it shifts.
    Case {
        name: "g_w3_of",
        result: "struct w3",
        params: &["struct w3", "uint64_t"],
        symbol: "symbol g_w3_of(w3, i64) -> w3",
    },
    Case {
        name: "g_w4_of",
        result: "struct w4",
        params: &[
            "struct w2",
            "struct w2",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
        ],
        symbol: "symbol g_w4_of(w2, w2, i64, i64, i64, i64) -> w4",
    },
    // The same parameters with and without a result through memory: the
    // address of that result takes a register, so the second struct fits in
    // the one and not in the other.
    Case {
        name: "f_w2_two",
        result: "void",
        params: &["uint64_t", "uint64_t", "struct w2", "struct w2"],
        symbol: "symbol f_w2_two(i64, i64, w2, w2)",
    },
    Case {
        name: "g_w3_two",
        result: "struct w3",
        params: &["uint64_t", "uint64_t", "struct w2", "struct w2"],
        symbol: "symbol g_w3_two(i64, i64, w2, w2) -> w3",
    },
    Case {
        name: "g_w2_after5",
        result: "struct w2",
        params: &[
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "struct w2",
        ],
        symbol: "symbol g_w2_after5(i64, i64, i64, i64, i64, w2) -> w2",
    },
    // C's `int`, mixed in with a struct.
    Case {
        name: "f_int",
        result: "int",
        params: &["int", "struct w2", "int"],
        symbol: "symbol f_int(int, w2, int) -> int",
    },
    Case {
        name: "g_int",
        result: "int",
        params: &[],
        symbol: "symbol g_int() -> int",
    },
    // A variant with fields: the tag and then a union of the payloads.
    Case {
        name: "f_option",
        result: "void",
        params: &["struct OptionI64"],
        symbol: "symbol f_option(OptionI64)",
    },
    Case {
        name: "g_option",
        result: "struct OptionI64",
        params: &[],
        symbol: "symbol g_option() -> OptionI64",
    },
    Case {
        name: "f_either",
        result: "void",
        params: &["struct Either"],
        symbol: "symbol f_either(Either)",
    },
    Case {
        name: "g_either",
        result: "struct Either",
        params: &[],
        symbol: "symbol g_either() -> Either",
    },
    Case {
        name: "f_swapped",
        result: "void",
        params: &["struct Swapped"],
        symbol: "symbol f_swapped(Swapped)",
    },
    Case {
        name: "g_swapped",
        result: "struct Swapped",
        params: &[],
        symbol: "symbol g_swapped() -> Swapped",
    },
    Case {
        name: "f_wide",
        result: "void",
        params: &["struct Wide"],
        symbol: "symbol f_wide(Wide)",
    },
    Case {
        name: "g_wide",
        result: "struct Wide",
        params: &[],
        symbol: "symbol g_wide() -> Wide",
    },
    // A variant with no tag is its union alone (lang.md 5), which C reads
    // as a struct of one union.
    Case {
        name: "f_upick",
        result: "void",
        params: &["struct UPick"],
        symbol: "symbol f_upick(UPick)",
    },
    Case {
        name: "g_upick",
        result: "struct UPick",
        params: &[],
        symbol: "symbol g_upick() -> UPick",
    },
    Case {
        name: "f_ubs",
        result: "void",
        params: &["struct UBS"],
        symbol: "symbol f_ubs(UBS)",
    },
    Case {
        name: "g_ubs",
        result: "struct UBS",
        params: &[],
        symbol: "symbol g_ubs() -> UBS",
    },
    Case {
        name: "f_uhp",
        result: "void",
        params: &["struct UHP"],
        symbol: "symbol f_uhp(UHP)",
    },
    Case {
        name: "g_uhp",
        result: "struct UHP",
        params: &[],
        symbol: "symbol g_uhp() -> UHP",
    },
    Case {
        name: "f_ubig",
        result: "void",
        params: &["struct UBig"],
        symbol: "symbol f_ubig(UBig)",
    },
    Case {
        name: "g_ubig",
        result: "struct UBig",
        params: &[],
        symbol: "symbol g_ubig() -> UBig",
    },
    // A one word struct that finds no register. `clang` lets the one eightbyte
    // land on the stack as a plain `i64` and does not go through `byval`, and
    // it writes `i64` there whatever the word holds: an address as well, and a
    // struct that stands for a variant with no field as well.
    Case {
        name: "f_w1_after6",
        result: "void",
        params: &[
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "struct w1",
        ],
        symbol: "symbol f_w1_after6(i64, i64, i64, i64, i64, i64, w1)",
    },
    Case {
        name: "f_p1_after6",
        result: "void",
        params: &[
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "struct p1",
        ],
        symbol: "symbol f_p1_after6(i64, i64, i64, i64, i64, i64, p1)",
    },
    Case {
        name: "f_v1_after6",
        result: "void",
        params: &[
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "struct v1",
        ],
        symbol: "symbol f_v1_after6(i64, i64, i64, i64, i64, i64, v1)",
    },
    Case {
        name: "f_v3_after6",
        result: "void",
        params: &[
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "struct v3",
        ],
        symbol: "symbol f_v3_after6(i64, i64, i64, i64, i64, i64, v3)",
    },
    Case {
        name: "f_w1_after7",
        result: "void",
        params: &[
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "struct w1",
        ],
        symbol: "symbol f_w1_after7(i64, i64, i64, i64, i64, i64, i64, w1)",
    },
    Case {
        name: "f_p1_after7",
        result: "void",
        params: &[
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "struct p1",
        ],
        symbol: "symbol f_p1_after7(i64, i64, i64, i64, i64, i64, i64, p1)",
    },
    // The same struct with one register free: it keeps the type of its word.
    Case {
        name: "f_p1_after5",
        result: "void",
        params: &[
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "struct p1",
        ],
        symbol: "symbol f_p1_after5(i64, i64, i64, i64, i64, p1)",
    },
    // With a result through memory the fifth word fills the registers, so the
    // very same parameter list ends on the stack.
    Case {
        name: "g_w3_p1_after5",
        result: "struct w3",
        params: &[
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "struct p1",
        ],
        symbol: "symbol g_w3_p1_after5(i64, i64, i64, i64, i64, p1) -> w3",
    },
    Case {
        name: "f_option_after5",
        result: "void",
        params: &[
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "struct OptionI64",
        ],
        symbol: "symbol f_option_after5(i64, i64, i64, i64, i64, OptionI64)",
    },
    // An array in a struct: two words, two addresses, one address, three
    // words through memory behind a word and an address, and an array of
    // arrays.
    Case {
        name: "f_a2",
        result: "struct a2",
        params: &["struct a2"],
        symbol: "symbol f_a2(a2) -> a2",
    },
    Case {
        name: "f_pa2",
        result: "struct pa2",
        params: &["struct pa2"],
        symbol: "symbol f_pa2(pa2) -> pa2",
    },
    Case {
        name: "f_pa1",
        result: "struct pa1",
        params: &["struct pa1"],
        symbol: "symbol f_pa1(pa1) -> pa1",
    },
    Case {
        name: "f_wa3",
        result: "struct wa3",
        params: &["struct wa3"],
        symbol: "symbol f_wa3(wa3) -> wa3",
    },
    Case {
        name: "f_aa",
        result: "struct aa",
        params: &["uint64_t", "struct aa"],
        symbol: "symbol f_aa(i64, aa) -> aa",
    },
    // An integer of each width and sign on its own, and a byte: one of 8 or
    // of 16 bits is extended by its sign.
    Case {
        name: "f_u8",
        result: "uint8_t",
        params: &["uint8_t"],
        symbol: "symbol f_u8(i8) -> i8",
    },
    Case {
        name: "f_i8",
        result: "int8_t",
        params: &["int8_t"],
        symbol: "symbol f_i8(signed i8) -> signed i8",
    },
    Case {
        name: "f_u16",
        result: "uint16_t",
        params: &["uint16_t"],
        symbol: "symbol f_u16(i16) -> i16",
    },
    Case {
        name: "f_i16",
        result: "int16_t",
        params: &["int16_t"],
        symbol: "symbol f_i16(signed i16) -> signed i16",
    },
    Case {
        name: "f_u32",
        result: "uint32_t",
        params: &["uint32_t"],
        symbol: "symbol f_u32(i32) -> i32",
    },
    Case {
        name: "f_i32",
        result: "int32_t",
        params: &["int32_t"],
        symbol: "symbol f_i32(signed i32) -> signed i32",
    },
    Case {
        name: "f_u64",
        result: "uint64_t",
        params: &["uint64_t"],
        symbol: "symbol f_u64(i64) -> i64",
    },
    Case {
        name: "f_i64",
        result: "int64_t",
        params: &["int64_t"],
        symbol: "symbol f_i64(signed i64) -> signed i64",
    },
    Case {
        name: "f_uc",
        result: "unsigned char",
        params: &["unsigned char"],
        symbol: "symbol f_uc(byte) -> byte",
    },
    // A struct of each size up to two words, of leaves of every width, as an
    // argument and as a result; four that go through memory, each with the
    // alignment of its widest leaf; and variants whose constructors hold
    // narrow leaves.
    Case {
        name: "g_b1",
        result: "struct b1",
        params: &["struct b1"],
        symbol: "symbol g_b1(b1) -> b1",
    },
    Case {
        name: "g_b2",
        result: "struct b2",
        params: &["struct b2"],
        symbol: "symbol g_b2(b2) -> b2",
    },
    Case {
        name: "g_b3",
        result: "struct b3",
        params: &["struct b3"],
        symbol: "symbol g_b3(b3) -> b3",
    },
    Case {
        name: "g_s1",
        result: "struct s1",
        params: &["struct s1"],
        symbol: "symbol g_s1(s1) -> s1",
    },
    Case {
        name: "g_m4",
        result: "struct m4",
        params: &["struct m4"],
        symbol: "symbol g_m4(m4) -> m4",
    },
    Case {
        name: "g_h1",
        result: "struct h1",
        params: &["struct h1"],
        symbol: "symbol g_h1(h1) -> h1",
    },
    Case {
        name: "g_m8",
        result: "struct m8",
        params: &["struct m8"],
        symbol: "symbol g_m8(m8) -> m8",
    },
    Case {
        name: "g_m5",
        result: "struct m5",
        params: &["struct m5"],
        symbol: "symbol g_m5(m5) -> m5",
    },
    Case {
        name: "g_m12",
        result: "struct m12",
        params: &["struct m12"],
        symbol: "symbol g_m12(m12) -> m12",
    },
    Case {
        name: "g_t12",
        result: "struct t12",
        params: &["struct t12"],
        symbol: "symbol g_t12(t12) -> t12",
    },
    Case {
        name: "g_w9",
        result: "struct w9",
        params: &["struct w9"],
        symbol: "symbol g_w9(w9) -> w9",
    },
    Case {
        name: "g_b9",
        result: "struct b9",
        params: &["struct b9"],
        symbol: "symbol g_b9(b9) -> b9",
    },
    Case {
        name: "g_a9",
        result: "struct a9",
        params: &["struct a9"],
        symbol: "symbol g_a9(a9) -> a9",
    },
    Case {
        name: "g_a16",
        result: "struct a16",
        params: &["struct a16"],
        symbol: "symbol g_a16(a16) -> a16",
    },
    Case {
        name: "g_wh",
        result: "struct wh",
        params: &["struct wh"],
        symbol: "symbol g_wh(wh) -> wh",
    },
    Case {
        name: "g_hw",
        result: "struct hw",
        params: &["struct hw"],
        symbol: "symbol g_hw(hw) -> hw",
    },
    Case {
        name: "g_ph",
        result: "struct ph",
        params: &["struct ph"],
        symbol: "symbol g_ph(ph) -> ph",
    },
    Case {
        name: "g_hp",
        result: "struct hp",
        params: &["struct hp"],
        symbol: "symbol g_hp(hp) -> hp",
    },
    Case {
        name: "g_big",
        result: "struct big",
        params: &["struct big"],
        symbol: "symbol g_big(big) -> big",
    },
    Case {
        name: "g_t20",
        result: "struct t20",
        params: &["struct t20"],
        symbol: "symbol g_t20(t20) -> t20",
    },
    Case {
        name: "g_s20",
        result: "struct s20",
        params: &["struct s20"],
        symbol: "symbol g_s20(s20) -> s20",
    },
    Case {
        name: "g_c20",
        result: "struct c20",
        params: &["struct c20"],
        symbol: "symbol g_c20(c20) -> c20",
    },
    Case {
        name: "g_yb",
        result: "struct yb",
        params: &["struct yb"],
        symbol: "symbol g_yb(yb) -> yb",
    },
    Case {
        name: "g_OptB",
        result: "struct OptB",
        params: &["struct OptB"],
        symbol: "symbol g_OptB(OptB) -> OptB",
    },
    Case {
        name: "g_OptH",
        result: "struct OptH",
        params: &["struct OptH"],
        symbol: "symbol g_OptH(OptH) -> OptH",
    },
    Case {
        name: "g_BH",
        result: "struct BH",
        params: &["struct BH"],
        symbol: "symbol g_BH(BH) -> BH",
    },
    Case {
        name: "g_HB",
        result: "struct HB",
        params: &["struct HB"],
        symbol: "symbol g_HB(HB) -> HB",
    },
    Case {
        name: "g_BS",
        result: "struct BS",
        params: &["struct BS"],
        symbol: "symbol g_BS(BS) -> BS",
    },
    Case {
        name: "g_SP",
        result: "struct SP",
        params: &["struct SP"],
        symbol: "symbol g_SP(SP) -> SP",
    },
    Case {
        name: "g_PS",
        result: "struct PS",
        params: &["struct PS"],
        symbol: "symbol g_PS(PS) -> PS",
    },
    Case {
        name: "g_HH",
        result: "struct HH",
        params: &["struct HH"],
        symbol: "symbol g_HH(HH) -> HH",
    },
    Case {
        name: "g_BB",
        result: "struct BB",
        params: &["struct BB"],
        symbol: "symbol g_BB(BB) -> BB",
    },
    Case {
        name: "g_TH",
        result: "struct TH",
        params: &["struct TH"],
        symbol: "symbol g_TH(TH) -> TH",
    },
    // Small structs that find no register: each lands on the stack as an
    // integer of its own size, and the narrow integers after them are
    // extended as ever.
    Case {
        name: "k6",
        result: "void",
        params: &[
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "struct m4",
            "struct b3",
            "struct h1",
            "uint8_t",
            "int16_t",
        ],
        symbol: "symbol k6(i64, i64, i64, i64, i64, i64, m4, b3, h1, i8, signed i16)",
    },
    // Nine bytes with one register free go through memory.
    Case {
        name: "k5",
        result: "void",
        params: &[
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "struct w9",
            "uint8_t",
        ],
        symbol: "symbol k5(i64, i64, i64, i64, i64, w9, i8)",
    },
    // More narrow integers than there are registers.
    Case {
        name: "k9",
        result: "void",
        params: &[
            "uint8_t", "uint8_t", "uint8_t", "uint8_t", "uint8_t", "uint8_t", "uint8_t", "uint8_t",
            "uint8_t", "int8_t", "uint16_t", "uint32_t",
        ],
        symbol: "symbol k9(i8, i8, i8, i8, i8, i8, i8, i8, i8, signed i8, i16, i32)",
    },
    // Structs with a field at alignment 1. On x86-64 one that holds a
    // scalar off its alignment goes through memory whatever its size, and
    // one whose fields all sit where they would anyway crosses as ever; on
    // arm64 the size alone decides.
    Case {
        name: "g_p5",
        result: "struct p5",
        params: &["struct p5"],
        symbol: "symbol g_p5(p5) -> p5",
    },
    Case {
        name: "g_p8",
        result: "struct p8",
        params: &["struct p8"],
        symbol: "symbol g_p8(p8) -> p8",
    },
    Case {
        name: "g_p9",
        result: "struct p9",
        params: &["struct p9"],
        symbol: "symbol g_p9(p9) -> p9",
    },
    Case {
        name: "g_pa",
        result: "struct pa",
        params: &["struct pa"],
        symbol: "symbol g_pa(pa) -> pa",
    },
    Case {
        name: "g_p12",
        result: "struct p12",
        params: &["struct p12"],
        symbol: "symbol g_p12(p12) -> p12",
    },
    Case {
        name: "g_p17",
        result: "struct p17",
        params: &["struct p17"],
        symbol: "symbol g_p17(p17) -> p17",
    },
    Case {
        name: "g_al",
        result: "struct al",
        params: &["struct al"],
        symbol: "symbol g_al(al) -> al",
    },
    // Floats: a vector register of their own, the SSE class of a word of
    // x86-64, and a homogeneous aggregate of arm64.
    Case {
        name: "f_f1",
        result: "void",
        params: &["struct f1"],
        symbol: "symbol f_f1(f1)",
    },
    Case {
        name: "g_f1",
        result: "struct f1",
        params: &[],
        symbol: "symbol g_f1() -> f1",
    },
    Case {
        name: "f_f2",
        result: "void",
        params: &["struct f2"],
        symbol: "symbol f_f2(f2)",
    },
    Case {
        name: "g_f2",
        result: "struct f2",
        params: &[],
        symbol: "symbol g_f2() -> f2",
    },
    Case {
        name: "f_f3",
        result: "void",
        params: &["struct f3"],
        symbol: "symbol f_f3(f3)",
    },
    Case {
        name: "g_f3",
        result: "struct f3",
        params: &[],
        symbol: "symbol g_f3() -> f3",
    },
    Case {
        name: "f_f4",
        result: "void",
        params: &["struct f4"],
        symbol: "symbol f_f4(f4)",
    },
    Case {
        name: "g_f4",
        result: "struct f4",
        params: &[],
        symbol: "symbol g_f4() -> f4",
    },
    Case {
        name: "f_f5",
        result: "void",
        params: &["struct f5"],
        symbol: "symbol f_f5(f5)",
    },
    Case {
        name: "g_f5",
        result: "struct f5",
        params: &[],
        symbol: "symbol g_f5() -> f5",
    },
    Case {
        name: "f_d1",
        result: "void",
        params: &["struct d1"],
        symbol: "symbol f_d1(d1)",
    },
    Case {
        name: "g_d1",
        result: "struct d1",
        params: &[],
        symbol: "symbol g_d1() -> d1",
    },
    Case {
        name: "f_d2",
        result: "void",
        params: &["struct d2"],
        symbol: "symbol f_d2(d2)",
    },
    Case {
        name: "g_d2",
        result: "struct d2",
        params: &[],
        symbol: "symbol g_d2() -> d2",
    },
    Case {
        name: "f_d3",
        result: "void",
        params: &["struct d3"],
        symbol: "symbol f_d3(d3)",
    },
    Case {
        name: "g_d3",
        result: "struct d3",
        params: &[],
        symbol: "symbol g_d3() -> d3",
    },
    Case {
        name: "f_d4",
        result: "void",
        params: &["struct d4"],
        symbol: "symbol f_d4(d4)",
    },
    Case {
        name: "g_d4",
        result: "struct d4",
        params: &[],
        symbol: "symbol g_d4() -> d4",
    },
    Case {
        name: "f_fd",
        result: "void",
        params: &["struct fd"],
        symbol: "symbol f_fd(fd)",
    },
    Case {
        name: "g_fd",
        result: "struct fd",
        params: &[],
        symbol: "symbol g_fd() -> fd",
    },
    Case {
        name: "f_df",
        result: "void",
        params: &["struct df"],
        symbol: "symbol f_df(df)",
    },
    Case {
        name: "g_df",
        result: "struct df",
        params: &[],
        symbol: "symbol g_df() -> df",
    },
    Case {
        name: "f_fh",
        result: "void",
        params: &["struct fh"],
        symbol: "symbol f_fh(fh)",
    },
    Case {
        name: "g_fh",
        result: "struct fh",
        params: &[],
        symbol: "symbol g_fh() -> fh",
    },
    Case {
        name: "f_hf",
        result: "void",
        params: &["struct hf"],
        symbol: "symbol f_hf(hf)",
    },
    Case {
        name: "g_hf",
        result: "struct hf",
        params: &[],
        symbol: "symbol g_hf() -> hf",
    },
    Case {
        name: "f_dw",
        result: "void",
        params: &["struct dw"],
        symbol: "symbol f_dw(dw)",
    },
    Case {
        name: "g_dw",
        result: "struct dw",
        params: &[],
        symbol: "symbol g_dw() -> dw",
    },
    Case {
        name: "f_wd",
        result: "void",
        params: &["struct wd"],
        symbol: "symbol f_wd(wd)",
    },
    Case {
        name: "g_wd",
        result: "struct wd",
        params: &[],
        symbol: "symbol g_wd() -> wd",
    },
    Case {
        name: "f_ffw",
        result: "void",
        params: &["struct ffw"],
        symbol: "symbol f_ffw(ffw)",
    },
    Case {
        name: "g_ffw",
        result: "struct ffw",
        params: &[],
        symbol: "symbol g_ffw() -> ffw",
    },
    Case {
        name: "f_fb",
        result: "void",
        params: &["struct fb"],
        symbol: "symbol f_fb(fb)",
    },
    Case {
        name: "g_fb",
        result: "struct fb",
        params: &[],
        symbol: "symbol g_fb() -> fb",
    },
    Case {
        name: "f_fn3",
        result: "void",
        params: &["struct fn3"],
        symbol: "symbol f_fn3(fn3)",
    },
    Case {
        name: "g_fn3",
        result: "struct fn3",
        params: &[],
        symbol: "symbol g_fn3() -> fn3",
    },
    Case {
        name: "f_OptD",
        result: "void",
        params: &["struct OptD"],
        symbol: "symbol f_OptD(OptD)",
    },
    Case {
        name: "g_OptD",
        result: "struct OptD",
        params: &[],
        symbol: "symbol g_OptD() -> OptD",
    },
    Case {
        name: "f_UDW",
        result: "void",
        params: &["struct UDW"],
        symbol: "symbol f_UDW(UDW)",
    },
    Case {
        name: "g_UDW",
        result: "struct UDW",
        params: &[],
        symbol: "symbol g_UDW() -> UDW",
    },
    Case {
        name: "f_UFF",
        result: "void",
        params: &["struct UFF"],
        symbol: "symbol f_UFF(UFF)",
    },
    Case {
        name: "g_UFF",
        result: "struct UFF",
        params: &[],
        symbol: "symbol g_UFF() -> UFF",
    },
    Case {
        name: "h_fd",
        result: "float",
        params: &["float", "double"],
        symbol: "symbol h_fd(f32, f64) -> f32",
    },
    Case {
        name: "h_d",
        result: "double",
        params: &[],
        symbol: "symbol h_d() -> f64",
    },
    // No vector register is left, and integer ones are: through memory on x86-64.
    Case {
        name: "many_d1",
        result: "void",
        params: &[
            "double",
            "double",
            "double",
            "double",
            "double",
            "double",
            "double",
            "double",
            "struct d1",
        ],
        symbol: "symbol many_d1(f64, f64, f64, f64, f64, f64, f64, f64, d1)",
    },
    // One vector register is left, and the struct wants two.
    Case {
        name: "many_d2",
        result: "void",
        params: &[
            "double",
            "double",
            "double",
            "double",
            "double",
            "double",
            "double",
            "struct d2",
        ],
        symbol: "symbol many_d2(f64, f64, f64, f64, f64, f64, f64, d2)",
    },
    // The struct wants one of each, and no vector register is left.
    Case {
        name: "many_dw",
        result: "void",
        params: &[
            "double",
            "double",
            "double",
            "double",
            "double",
            "double",
            "double",
            "double",
            "struct dw",
        ],
        symbol: "symbol many_dw(f64, f64, f64, f64, f64, f64, f64, f64, dw)",
    },
    // No register of either kind is left: one word lands on the stack.
    Case {
        name: "ints_d1",
        result: "void",
        params: &[
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "double",
            "double",
            "double",
            "double",
            "double",
            "double",
            "double",
            "double",
            "struct d1",
        ],
        symbol: "symbol ints_d1(i64, i64, i64, i64, i64, i64, f64, f64, f64, f64, f64, f64, f64, f64, d1)",
    },
    // No integer register is left, and the struct wants none.
    Case {
        name: "ints_fd",
        result: "void",
        params: &[
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "struct fd",
        ],
        symbol: "symbol ints_fd(i64, i64, i64, i64, i64, i64, fd)",
    },
    // No integer register is left, and the struct wants one.
    Case {
        name: "ints_dw",
        result: "void",
        params: &[
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "uint64_t",
            "struct dw",
        ],
        symbol: "symbol ints_dw(i64, i64, i64, i64, i64, i64, dw)",
    },
    // A homogeneous aggregate of three doubles after six.
    Case {
        name: "many_d3",
        result: "void",
        params: &[
            "double",
            "double",
            "double",
            "double",
            "double",
            "double",
            "struct d3",
        ],
        symbol: "symbol many_d3(f64, f64, f64, f64, f64, f64, d3)",
    },
    // A niche is a pointer that may be null.
    Case {
        name: "f_niche",
        result: "void *",
        params: &["void *", "struct pa1"],
        symbol: "symbol f_niche(OptPtr, pa1) -> OptPtr",
    },
];

// The C side.

/// The C file that declares every prototype and calls each one, so that
/// `clang` writes a `declare` line for all of them.
fn c_source() -> String {
    let mut out = String::from(C_TYPES);
    out.push('\n');
    for case in CASES {
        let _ = writeln!(out, "{} {}({});", case.result, case.name, c_params(case));
    }
    out.push('\n');
    for case in CASES {
        for (index, ty) in case.params.iter().enumerate() {
            let _ = writeln!(out, "static {ty} {}_a{index};", case.name);
        }
        let mut args = String::new();
        for index in 0..case.params.len() {
            if index > 0 {
                args.push_str(", ");
            }
            let _ = write!(args, "{}_a{index}", case.name);
        }
        let _ = writeln!(
            out,
            "void call_{}(void) {{ {}({args}); }}",
            case.name, case.name
        );
    }
    out
}

/// The parameter list of one prototype in C, `void` when it takes nothing.
fn c_params(case: &Case) -> String {
    if case.params.is_empty() {
        return "void".to_string();
    }
    case.params.join(", ")
}

/// The C compiler: `$LUS_CLANG`, else `clang` on the path.
fn clang() -> String {
    match std::env::var("LUS_CLANG") {
        Ok(found) if !found.is_empty() => found,
        _ => "clang".to_string(),
    }
}

/// A folder of this test's own, under the temporary directory of the build.
fn temporary(name: &str) -> PathBuf {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    if let Err(error) = fs::create_dir_all(&folder) {
        panic!("cannot make {}: {error}", folder.display());
    }
    folder
}

/// The LLVM IR `clang` writes for the C file, for one triple.
fn clang_ir(target: Target) -> String {
    let folder = temporary("abi");
    let source = folder.join("prototypes.c");
    if let Err(error) = fs::write(&source, c_source()) {
        panic!("cannot write {}: {error}", source.display());
    }
    let out = folder.join(format!("prototypes.{}.ll", target.triple()));
    let compiler = clang();
    // The prototypes need no C library: freestanding, `stdint.h` is clang's
    // own, so no system headers of the foreign target are needed.
    let found = Command::new(&compiler)
        .args([
            "-S",
            "-emit-llvm",
            "-O0",
            "-std=c17",
            "-ffreestanding",
            "-target",
        ])
        .arg(target.triple())
        .arg("-o")
        .arg(&out)
        .arg(&source)
        .output();
    let found = match found {
        Ok(found) => found,
        Err(error) => panic!(
            "cannot run `{compiler}`: {error}. The test needs clang: name it in \
             $LUS_CLANG or put it on the path."
        ),
    };
    if !found.status.success() {
        panic!(
            "`{compiler}` refused {} for {}:\n{}",
            source.display(),
            target.triple(),
            String::from_utf8_lossy(&found.stderr)
        );
    }
    match fs::read_to_string(&out) {
        Ok(text) => text,
        Err(error) => panic!("cannot read {}: {error}", out.display()),
    }
}

// Reading a module.

/// One `declare` line, taken apart: what it gives back and what it takes.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Signature {
    /// The LLVM result type.
    result: String,
    /// One entry for each LLVM parameter, with its attributes.
    params: Vec<String>,
}

/// Splits a list on the commas that stand outside every bracket.
fn split_top(text: &str) -> Vec<String> {
    let mut found = Vec::new();
    let mut depth = 0i32;
    let mut held = String::new();
    for letter in text.chars() {
        match letter {
            '{' | '[' | '(' | '<' => depth += 1,
            '}' | ']' | ')' | '>' => depth -= 1,
            ',' if depth == 0 => {
                found.push(held.trim().to_string());
                held.clear();
                continue;
            }
            _ => {}
        }
        held.push(letter);
    }
    let last = held.trim();
    if !last.is_empty() {
        found.push(last.to_string());
    }
    found
}

/// Takes one `declare` or `declare`-shaped line apart. The name is everything
/// between `@` and the `(` that opens the parameters.
fn read_signature(line: &str) -> Option<(String, Signature)> {
    let rest = line.trim().strip_prefix("declare ")?;
    let at = rest.find('@')?;
    let result = rest.get(..at)?.trim().to_string();
    let after = rest.get(at + 1..)?;
    let open = after.find('(')?;
    let name = after.get(..open)?.to_string();
    let inside = after.get(open + 1..)?;
    let mut depth = 0i32;
    let mut end = None;
    for (index, letter) in inside.char_indices() {
        match letter {
            '(' | '[' | '{' => depth += 1,
            ')' if depth == 0 => {
                end = Some(index);
                break;
            }
            ')' | ']' | '}' => depth -= 1,
            _ => {}
        }
    }
    let params = split_top(inside.get(..end?)?);
    Some((name, Signature { result, params }))
}

/// Every `declare` line of a module, by the name of the function.
fn signatures(module: &str) -> BTreeMap<String, Signature> {
    let mut found = BTreeMap::new();
    for line in module.lines() {
        if let Some((name, signature)) = read_signature(line) {
            found.insert(name, signature);
        }
    }
    found
}

/// The body of every `%name = type { .. }` line of a module, by name.
fn named_types(module: &str) -> BTreeMap<String, String> {
    let mut found = BTreeMap::new();
    for line in module.lines() {
        let Some(rest) = line.strip_prefix('%') else {
            continue;
        };
        let Some((name, body)) = rest.split_once(" = type ") else {
            continue;
        };
        found.insert(format!("%{name}"), body.trim().to_string());
    }
    found
}

/// The size and the alignment of one LLVM type, laid out as C lays a struct
/// out: each member at the next offset its alignment divides, and the size
/// rounded up to the largest alignment.
fn size_align(text: &str, named: &BTreeMap<String, String>, depth: usize) -> (u64, u64) {
    if depth > 16 {
        panic!("the LLVM type `{text}` is nested deeper than this test goes");
    }
    let text = text.trim();
    // A packed struct is its members one after the other.
    if let Some(body) = text.strip_prefix("<{").and_then(|it| it.strip_suffix("}>")) {
        let size = split_top(body)
            .iter()
            .map(|member| size_align(member, named, depth + 1).0)
            .sum();
        return (size, 1);
    }
    if let Some(body) = text.strip_prefix('{').and_then(|it| it.strip_suffix('}')) {
        let (mut size, mut align) = (0u64, 1u64);
        for member in split_top(body) {
            let (inner, inner_align) = size_align(&member, named, depth + 1);
            size = size.div_ceil(inner_align) * inner_align + inner;
            align = align.max(inner_align);
        }
        return (size.div_ceil(align) * align, align);
    }
    if let Some(body) = text.strip_prefix('[').and_then(|it| it.strip_suffix(']')) {
        let Some((count, inner)) = body.split_once(" x ") else {
            panic!("the array type `{text}` makes no sense");
        };
        let Ok(count) = count.trim().parse::<u64>() else {
            panic!("the array type `{text}` has no count");
        };
        let (inner, align) = size_align(inner, named, depth + 1);
        return (count.saturating_mul(inner), align);
    }
    if text.starts_with('%') {
        let Some(body) = named.get(text) else {
            panic!("the module has no type `{text}`");
        };
        return size_align(&body.clone(), named, depth + 1);
    }
    match text {
        "ptr" | "i64" | "double" => (8, 8),
        "i32" | "float" => (4, 4),
        "i16" => (2, 2),
        "i8" | "i1" => (1, 1),
        other => panic!("this test has no size for the LLVM type `{other}`"),
    }
}

/// How many bytes one LLVM type takes.
fn size_of(text: &str, named: &BTreeMap<String, String>, depth: usize) -> u64 {
    size_align(text, named, depth).0
}

/// The attributes `clang` writes that say nothing about the ABI.
const IGNORED: [&str; 3] = ["noundef", "dead_on_unwind", "writable"];

/// One parameter with what is not compared taken away, and the struct `clang`
/// names in `byval` and `sret` written as the block of words the emitter
/// writes there.
///
/// The comparison is of the calling convention, not of the LLVM spelling: an
/// `i64` and a `ptr` are one word in one general register on both targets.
/// A struct of one pointer is `i64` for clang 18 and `ptr` for clang 21, and
/// one of two is `[2 x i64]` and `[2 x ptr]`.
fn normalise(param: &str, named: &BTreeMap<String, String>) -> String {
    let param = words_for_pointers(param);
    let mut found: Vec<String> = Vec::new();
    for word in param.split_whitespace() {
        if IGNORED.contains(&word) {
            continue;
        }
        let carried = ["byval", "sret"].iter().find_map(|kind| {
            let rest = word.strip_prefix(kind)?;
            let inside = rest.strip_prefix('(')?.strip_suffix(')')?;
            let size = size_of(inside, named, 0);
            Some(format!("{kind}([{} x i64])", size.div_ceil(8)))
        });
        found.push(carried.unwrap_or_else(|| word.to_string()));
    }
    found.join(" ")
}

/// The text with each type `ptr` written `i64`. A name that holds `ptr`
/// inside it, such as `%struct.ptrs`, stays.
fn words_for_pointers(text: &str) -> String {
    let part_of_name = |c: char| c.is_ascii_alphanumeric() || c == '_' || c == '.' || c == '%';
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(at) = rest.find("ptr") {
        let (before, after) = rest.split_at(at);
        let after = after.get(3..).unwrap_or("");
        let alone = !before.ends_with(part_of_name) && !after.starts_with(part_of_name);
        out.push_str(before);
        out.push_str(if alone { "i64" } else { "ptr" });
        rest = after;
    }
    out.push_str(rest);
    out
}

/// The scalars a result type holds, in order, with every named struct, literal
/// struct and array taken apart: one scalar alone, and a list of more in
/// braces. On arm64 `clang` gives a homogeneous aggregate back as its named
/// struct, and the emitter as the literal struct of its floats, and a
/// struct of one float is that float: each is one list of scalars in the
/// registers of the convention.
fn flattened(text: &str, named: &BTreeMap<String, String>) -> String {
    fn walk(text: &str, named: &BTreeMap<String, String>, out: &mut Vec<String>, depth: usize) {
        let text = text.trim();
        if depth > 16 {
            panic!("the LLVM type `{text}` is nested deeper than this test goes");
        }
        if let Some(body) = text.strip_prefix('{').and_then(|it| it.strip_suffix('}')) {
            for member in split_top(body) {
                walk(&member, named, out, depth + 1);
            }
        } else if let Some(body) = text.strip_prefix('[').and_then(|it| it.strip_suffix(']')) {
            let Some((count, inner)) = body.split_once(" x ") else {
                panic!("the array type `{text}` makes no sense");
            };
            let Ok(count) = count.trim().parse::<usize>() else {
                panic!("the array type `{text}` has no count");
            };
            for _ in 0..count {
                walk(inner, named, out, depth + 1);
            }
        } else if let Some(body) = text.starts_with('%').then(|| named.get(text)).flatten() {
            walk(&body.clone(), named, out, depth + 1);
        } else {
            out.push(text.to_string());
        }
    }
    let mut out = Vec::new();
    walk(text, named, &mut out, 0);
    match out.as_slice() {
        [only] => only.clone(),
        many => format!("{{ {} }}", many.join(", ")),
    }
}

/// A whole signature with the same taken away, so that two sides can be
/// compared word for word.
fn compared(signature: &Signature, named: &BTreeMap<String, String>) -> Signature {
    Signature {
        result: flattened(&normalise(&signature.result, named), named),
        params: signature
            .params
            .iter()
            .map(|param| normalise(param, named))
            .collect(),
    }
}

// The side of this crate.

/// The program every case is read out of: the types, then every symbol.
fn rir_program() -> Program {
    let mut text = String::from(RIR_TYPES);
    for case in CASES {
        let _ = writeln!(text, "{}", case.symbol);
    }
    rir_lib::read("the prototypes", &text)
}

/// The layouts of a program on one target, or the test fails.
fn layouts(program: &Program, target: Target) -> Layouts {
    match Layouts::new(program, target) {
        Ok(found) => found,
        Err(error) => panic!("the program has no layout: {error}"),
    }
}

/// The symbol of a name.
fn symbol_named<'a>(program: &'a Program, name: &str) -> &'a Symbol {
    match program.symbols.iter().find(|found| found.name == name) {
        Some(found) => found,
        None => panic!("the program has no symbol `{name}`"),
    }
}

/// The `declare` line this crate writes for one symbol on one target.
fn our_declaration(program: &Program, found: &Layouts, name: &str) -> String {
    match symbol_declaration(program, found, symbol_named(program, name)) {
        Ok(text) => text,
        Err(error) => panic!("`{name}` has no declaration: {error}"),
    }
}

/// The structs whose field off its alignment sends them through memory on
/// x86-64, as the psABI says of a struct with an unaligned field. Clang 18
/// passes them in registers; the LLVM this compiler writes for does not.
const UNALIGNED_ON_X86: [&str; 4] = ["g_p5", "g_p8", "g_p9", "g_p12"];

/// True when the `clang` of the test is one the driver builds with: one older
/// gives some structs with an unaligned field another convention on x86-64.
fn clang_is_supported() -> bool {
    lus_backend::driver::Clang::find_with(Some(std::ffi::OsStr::new(&clang()))).is_ok()
}

#[test]
fn clang_and_this_crate_write_the_same_declaration() {
    let program = rir_program();
    let supported = clang_is_supported();
    let mut differ = Vec::new();
    for target in [Target::Arm64Apple, Target::X8664Linux] {
        let module = clang_ir(target);
        let theirs = signatures(&module);
        let named = named_types(&module);
        let found = layouts(&program, target);
        for case in CASES {
            let Some(want) = theirs.get(case.name) else {
                panic!(
                    "`clang` wrote no declaration of `{}` for {}:\n{module}",
                    case.name,
                    target.triple()
                );
            };
            let line = our_declaration(&program, &found, case.name);
            let Some((_, ours)) = read_signature(&line) else {
                panic!("this crate wrote `{line}`, which is no declaration");
            };
            // An older `clang` is no witness of these: they go through
            // memory, `byval` and `sret`, whatever it says.
            if !supported && target == Target::X8664Linux && UNALIGNED_ON_X86.contains(&case.name) {
                if !(line.contains("byval") && line.contains("sret")) {
                    differ.push(format!(
                        "`{}` on x86-64 is not in memory: {line}",
                        case.name
                    ));
                }
                continue;
            }
            if compared(&ours, &named) != compared(want, &named) {
                differ.push(format!(
                    "`{}` on {}\n  clang: declare {} @{}({})\n   ours: {line}",
                    case.name,
                    target.triple(),
                    want.result,
                    case.name,
                    want.params.join(", ")
                ));
            }
        }
    }
    assert!(differ.is_empty(), "{}", differ.join("\n"));
}

#[test]
fn every_prototype_is_written_once_and_is_called() {
    // The C file has to declare and call each name, or `clang` writes nothing
    // about it and the comparison above would pass on an empty list.
    let source = c_source();
    for case in CASES {
        assert!(
            source.contains(&format!("void call_{}(void)", case.name)),
            "`{}` is not called",
            case.name
        );
    }
    let mut names: Vec<&str> = CASES.iter().map(|case| case.name).collect();
    let before = names.len();
    names.sort_unstable();
    names.dedup();
    assert_eq!(before, names.len(), "a prototype is listed twice");
    assert!(names.len() >= 140, "only {} prototypes", names.len());
}

#[test]
fn a_float_crosses_in_the_registers_of_its_class() {
    let program = rir_program();
    let linux = layouts(&program, Target::X8664Linux);
    let apple = layouts(&program, Target::Arm64Apple);
    let ours = |found: &Layouts, name: &str| our_declaration(&program, found, name);
    // A word of floats is of the SSE class on x86-64, and a struct of one
    // to four floats of one type a homogeneous aggregate on arm64.
    assert_eq!(
        ours(&linux, "f_f3"),
        "declare void @f_f3(<2 x float> noundef, float noundef)"
    );
    assert_eq!(
        ours(&apple, "f_f3"),
        "declare void @f_f3([3 x float] noundef)"
    );
    assert_eq!(
        ours(&apple, "g_d4"),
        "declare { double, double, double, double } @g_d4()"
    );
    assert_eq!(
        ours(&apple, "f_d1"),
        "declare void @f_d1([1 x double] noundef)"
    );
    // A float beside an integer in one word makes the word an integer.
    assert_eq!(ours(&linux, "g_fh"), "declare i64 @g_fh()");
    assert_eq!(ours(&linux, "g_dw"), "declare { double, i64 } @g_dw()");
    assert_eq!(
        ours(&apple, "f_dw"),
        "declare void @f_dw([2 x i64] noundef)"
    );
    // The two register files are counted apart.
    assert!(ours(&linux, "many_d1").contains("byval"));
    assert!(!ours(&linux, "ints_fd").contains("byval"));
    assert!(ours(&linux, "ints_dw").contains("byval"));
    assert!(ours(&linux, "ints_d1").ends_with(", i64 noundef)"));
    assert_eq!(
        ours(&linux, "h_fd"),
        "declare float @h_fd(float noundef, double noundef)"
    );
}

// What the register counting does, read off the passes themselves.

/// How a symbol of the program above crosses on one target.
fn abi_of(program: &Program, target: Target, name: &str) -> Vec<Pass> {
    let found = layouts(program, target);
    match classify(program, &found, target, symbol_named(program, name)) {
        Ok(abi) => abi.params,
        Err(error) => panic!("`{name}` does not cross: {error}"),
    }
}

#[test]
fn the_registers_of_x86_64_are_counted_and_those_of_arm64_are_not() {
    let program = rir_program();
    // Five words leave one register free, and a two word struct wants two.
    assert_eq!(
        abi_of(&program, Target::X8664Linux, "f_after5").last(),
        Some(&Pass::Memory { size: 16 })
    );
    assert_eq!(
        abi_of(&program, Target::Arm64Apple, "f_after5").last(),
        Some(&Pass::Words(2))
    );
    // The first of two structs takes the last two registers and the second
    // does not fit; the word after them still takes a register on arm64 and
    // finds none on x86-64, and is `Direct` either way.
    assert_eq!(
        abi_of(&program, Target::X8664Linux, "f_compete").get(4..),
        Some([Pass::Words(2), Pass::Memory { size: 16 }, Pass::Direct].as_slice())
    );
    assert_eq!(
        abi_of(&program, Target::Arm64Apple, "f_compete").get(4..),
        Some([Pass::Words(2), Pass::Words(2), Pass::Direct].as_slice())
    );
    // The address of a result through memory is the first argument, so one
    // register fewer is free for what follows: the same parameters, and the
    // second struct fits without it and not with it.
    assert_eq!(
        abi_of(&program, Target::X8664Linux, "f_w2_two"),
        vec![Pass::Direct, Pass::Direct, Pass::Words(2), Pass::Words(2)]
    );
    assert_eq!(
        abi_of(&program, Target::X8664Linux, "g_w3_two"),
        vec![
            Pass::Direct,
            Pass::Direct,
            Pass::Words(2),
            Pass::Memory { size: 16 }
        ]
    );
    // Nothing is counted on arm64, so the result changes nothing there.
    assert_eq!(
        abi_of(&program, Target::Arm64Apple, "g_w3_two"),
        vec![Pass::Direct, Pass::Direct, Pass::Words(2), Pass::Words(2)]
    );
}

// The IR of programs that hand a struct over.

/// Where the snapshots of this test live.
fn snapshots() -> PathBuf {
    lus_testkit::repo_root().join("compiler/crates/lus_backend/tests/snapshots/abi")
}

/// The LLVM IR of a program of that folder, for one target.
fn program_ir(name: &str, text: &str, target: Target) -> String {
    let program = rir_lib::read(name, text);
    match emit(&program, target, EmitOptions { facts: true }) {
        Ok(found) => found,
        Err(error) => panic!("{name} has no LLVM IR for {}: {error}", target.triple()),
    }
}

/// Snapshots the IR of one program for both triples and hands each to `clang`.
fn both_triples(name: &str) {
    both_triples_of(name, &lus_testkit::rir::text_of(name));
}

/// The same, of a program read from `text`.
fn both_triples_of(name: &str, text: &str) {
    let folder = temporary("abi_ir");
    for target in [Target::Arm64Apple, Target::X8664Linux] {
        let found = program_ir(name, text, target);
        let file = format!("{name}.{}.ll", target.triple());
        lus_testkit::snapshot(&snapshots().join(&file), &found);
        let path = folder.join(&file);
        if let Err(error) = fs::write(&path, &found) {
            panic!("cannot write {}: {error}", path.display());
        }
        compiles(&path, target, &folder.join(format!("{file}.o")));
    }
}

/// Hands one module to `clang`, which reads it and writes an object file.
fn compiles(path: &Path, target: Target, object: &Path) {
    let compiler = clang();
    let found = Command::new(&compiler)
        .args(["-x", "ir", "-Wno-override-module", "-c", "-o"])
        .arg(object)
        .args(["-target", target.triple()])
        .arg(path)
        .output();
    let found = match found {
        Ok(found) => found,
        Err(error) => panic!(
            "cannot run `{compiler}`: {error}. The test needs clang: name it in \
             $LUS_CLANG or put it on the path."
        ),
    };
    assert!(
        found.status.success(),
        "`{compiler}` does not read {} for {}:\n{}",
        path.display(),
        target.triple(),
        String::from_utf8_lossy(&found.stderr)
    );
}

#[test]
fn floats_across_c_have_their_ir() {
    // The program of `compiler/tests/build/floats_across_c`, which runs on
    // the machine of the build: here it is lowered and its IR written for
    // both triples and compiled, so arm64 reads it too.
    let name = "floats_across_c";
    let path = lus_testkit::repo_root().join(format!("compiler/tests/build/{name}/main.lus"));
    let source = lus_testkit::read_text(&path);
    let folder = temporary("abi_ir");
    for target in [Target::Arm64Apple, Target::X8664Linux] {
        let program = lowered_program(&source, target);
        let found = match emit(&program, target, EmitOptions { facts: true }) {
            Ok(found) => found,
            Err(error) => panic!("{name} has no LLVM IR for {}: {error}", target.triple()),
        };
        let file = format!("{name}.{}.ll", target.triple());
        lus_testkit::snapshot(&snapshots().join(&file), &found);
        let path = folder.join(&file);
        if let Err(error) = fs::write(&path, &found) {
            panic!("cannot write {}: {error}", path.display());
        }
        compiles(&path, target, &folder.join(format!("{file}.o")));
    }
}

/// The disk, and the file of a program in memory beside the library, where
/// its module is `main`.
struct WithMain {
    main: (String, String),
}

impl Files for WithMain {
    fn read(&self, path: &str) -> Result<String, ReadError> {
        if self.main.0 == path {
            Ok(self.main.1.clone())
        } else {
            DiskFiles.read(path)
        }
    }

    fn identity(&self, path: &str) -> Option<String> {
        if self.main.0 == path {
            Some(path.to_string())
        } else {
            DiskFiles.identity(path)
        }
    }

    fn list(&self, dir: &str) -> Option<Vec<String>> {
        DiskFiles.list(dir)
    }
}

/// The program whose `main` is in `source`, elaborated and checked over the
/// library as `lus check` does, and lowered for `target` as `lus build` does.
fn lowered_program(source: &str, target: Target) -> Program {
    with_big_stack(move || {
        let root = lus_testkit::repo_root();
        let std = root.join("std").to_string_lossy().into_owned();
        let at = root.join("main.lus").to_string_lossy().into_owned();
        let files = WithMain {
            main: (at.clone(), source.to_string()),
        };
        let mut session = load(&files, &[("std".to_string(), std)], &[at]);
        collect(&mut session);
        assert!(
            session.diagnostics().is_empty(),
            "{:?}",
            session.diagnostics()
        );
        let mut run = top::elaborate(&session);
        let errors = passes::run(&mut run);
        assert!(run.diagnostics().is_empty(), "{:?}", run.diagnostics());
        assert!(errors.is_empty(), "{errors:?}");
        let Some(main) = run
            .definitions()
            .iter()
            .find(|defined| {
                session.name_of(defined.module) == "main"
                    && run.ctx().text_of(defined.name) == "main"
            })
            .map(|defined| defined.global)
        else {
            panic!("the program defines no `main`");
        };
        // Each global by its module and its name, as `lus build` names them.
        let signature = run.ctx().cx().signature();
        let mut qualified = vec![String::new(); signature.global_count() as usize];
        for declared in run.declared() {
            let module = session.name_of(declared.module);
            for index in declared.globals.0..declared.globals.1 {
                let bare = signature
                    .global(GlobalId::new(index))
                    .map_or_else(String::new, |decl| run.ctx().text_of(decl.name));
                if let Some(slot) = qualified.get_mut(index as usize) {
                    *slot = format!("{module}.{bare}");
                }
            }
        }
        let global_name = move |id: GlobalId| {
            qualified
                .get(id.index() as usize)
                .cloned()
                .unwrap_or_default()
        };
        let texts = run.ctx().name_texts().to_vec();
        let names = move |name: Name| {
            texts
                .get(name.0 as usize)
                .cloned()
                .unwrap_or_else(|| "_".to_string())
        };
        let info = run.check_info().clone();
        let checked = match lus_elab::kernel::check(&run) {
            Ok(checked) => checked,
            Err(refusals) => panic!("the kernel refused: {refusals:?}"),
        };
        let entries = Entries {
            main: Some(main),
            ..Entries::default()
        };
        let (cx, levels) = run.ctx_mut().core_mut();
        match lower_entries(
            cx,
            levels,
            &checked,
            &info,
            &names,
            &global_name,
            entries,
            target,
        ) {
            Ok((program, _)) => program,
            Err(errors) => panic!("the lowering refused: {errors:?}"),
        }
    })
}

#[test]
fn a_struct_of_every_size_has_its_ir() {
    both_triples("struct_words");
}

#[test]
fn a_struct_after_six_words_has_its_ir() {
    both_triples("struct_after_six");
}

#[test]
fn a_struct_from_a_block_has_its_ir() {
    both_triples("struct_from_block");
}

#[test]
fn a_variant_with_fields_across_c_has_its_ir() {
    both_triples("variant_across_c");
}

#[test]
fn a_nested_struct_has_its_ir() {
    both_triples("struct_nested");
}

// What cannot cross.

/// A program with one layout, one symbol that names it, and a `start` that
/// calls that symbol with `leaves`.
fn calling(layout: StructDef, symbol: Symbol, leaves: Vec<CArg>) -> Program {
    use lus_backend::rir::{Block, End, FuncId, Function, FunctionFacts, Inst, Op, ValueId};
    let mut program = Program::new();
    program.layouts.push(layout);
    program.symbols.push(symbol);
    let mut insts = vec![Inst {
        results: vec![ValueId::new(0)],
        op: Op::ConstI64(1),
    }];
    insts.push(Inst {
        results: Vec::new(),
        op: Op::CallSymbol {
            symbol: SymbolId::new(0),
            args: leaves,
        },
    });
    program.functions.push(Function {
        name: "start".to_string(),
        results: Vec::new(),
        blocks: vec![Block {
            params: Vec::new(),
            insts,
            end: End::Return(Vec::new()),
        }],
        cycle: None,
        facts: FunctionFacts::default(),
    });
    program.main = Some(FuncId::new(0));
    program
}

/// What the emitter says about a program that cannot come out.
fn broken_place(program: &Program) -> String {
    let found = emit(program, Target::Arm64Apple, EmitOptions { facts: true });
    match found {
        Err(EmitError::Broken(where_)) => where_,
        other => panic!("this program is not broken: {other:?}"),
    }
}

#[test]
fn a_struct_with_no_field_cannot_cross() {
    let unit = StructDef {
        name: "Unit".to_string(),
        fields: Vec::new(),
    };
    let symbol = Symbol {
        name: "take".to_string(),
        params: vec![CType::Struct(LayoutId::new(0))],
        variadic: false,
        result: None,
    };
    let program = calling(
        unit,
        symbol,
        vec![CArg::Struct(LayoutId::new(0), Vec::new())],
    );
    let where_ = broken_place(&program);
    assert!(
        where_.contains("Unit") && where_.contains("empty struct"),
        "{where_}"
    );
    // The error says the same on its own.
    let error = AbiError::EmptyStruct("Unit".to_string());
    assert!(error.to_string().contains("no field"), "{error}");
}

#[test]
fn a_c_type_that_names_nothing_is_answered_and_never_a_panic() {
    let mut program = Program::new();
    program.layouts.push(StructDef {
        name: "Pair".to_string(),
        fields: vec![Lay::Leaf(Ty::I64), Lay::Leaf(Ty::I64)],
    });
    let found = layouts(&program, Target::Arm64Apple);
    // A struct id and a variant id no definition has.
    for ctype in [
        CType::Struct(LayoutId::new(7)),
        CType::Leaf(Ty::Variant(VariantId::new(3))),
    ] {
        let answer = crossing(&program, &found, ctype);
        assert!(
            matches!(&answer, Err(AbiError::Broken(what)) if !what.is_empty()),
            "{answer:?}"
        );
    }
}

#[test]
fn an_argument_of_the_wrong_kind_is_broken() {
    use lus_backend::rir::ValueId;
    let pair = StructDef {
        name: "Pair".to_string(),
        fields: vec![Lay::Leaf(Ty::I64), Lay::Leaf(Ty::I64)],
    };
    let symbol = Symbol {
        name: "take".to_string(),
        params: vec![CType::Struct(LayoutId::new(0))],
        variadic: false,
        result: None,
    };
    // A leaf where a struct of two leaves crosses.
    let program = calling(
        pair.clone(),
        symbol.clone(),
        vec![CArg::Leaf(ValueId::new(0))],
    );
    let where_ = broken_place(&program);
    assert!(where_.contains("leaves"), "{where_}");
    // A struct of one leaf where two cross.
    let program = calling(
        pair,
        symbol,
        vec![CArg::Struct(LayoutId::new(0), vec![ValueId::new(0)])],
    );
    let where_ = broken_place(&program);
    assert!(where_.contains("leaves"), "{where_}");
}

#[test]
fn a_struct_where_a_leaf_crosses_is_broken() {
    use lus_backend::rir::ValueId;
    let pair = StructDef {
        name: "Pair".to_string(),
        fields: vec![Lay::Leaf(Ty::I64), Lay::Leaf(Ty::I64)],
    };
    let symbol = Symbol {
        name: "take".to_string(),
        params: vec![CType::Leaf(Ty::I64)],
        variadic: false,
        result: None,
    };
    let program = calling(
        pair,
        symbol,
        vec![CArg::Struct(
            LayoutId::new(0),
            vec![ValueId::new(0), ValueId::new(0)],
        )],
    );
    let where_ = broken_place(&program);
    assert!(where_.contains("struct"), "{where_}");
}

#[test]
fn a_struct_result_whose_leaves_are_not_named_is_broken() {
    use lus_backend::rir::{Block, End, FuncId, Function, FunctionFacts, Inst, Op, ValueId};
    let mut program = Program::new();
    program.layouts.push(StructDef {
        name: "Pair".to_string(),
        fields: vec![Lay::Leaf(Ty::I64), Lay::Leaf(Ty::I64)],
    });
    program.symbols.push(Symbol {
        name: "give".to_string(),
        params: Vec::new(),
        variadic: false,
        result: Some(CType::Struct(LayoutId::new(0))),
    });
    program.functions.push(Function {
        name: "start".to_string(),
        results: Vec::new(),
        blocks: vec![Block {
            params: Vec::new(),
            // The struct has two leaves and one value is named.
            insts: vec![Inst {
                results: vec![ValueId::new(0)],
                op: Op::CallSymbol {
                    symbol: SymbolId::new(0),
                    args: Vec::new(),
                },
            }],
            end: End::Return(Vec::new()),
        }],
        cycle: None,
        facts: FunctionFacts::default(),
    });
    program.main = Some(FuncId::new(0));
    let where_ = broken_place(&program);
    assert!(where_.contains("leaves"), "{where_}");
}

#[test]
fn a_code_address_inside_a_struct_still_cannot_cross() {
    use lus_backend::rir::ValueId;
    let held = StructDef {
        name: "Held".to_string(),
        fields: vec![Lay::Leaf(Ty::I64), Lay::Leaf(Ty::Code)],
    };
    let symbol = Symbol {
        name: "take".to_string(),
        params: vec![CType::Struct(LayoutId::new(0))],
        variadic: false,
        result: None,
    };
    let program = calling(
        held,
        symbol,
        vec![CArg::Struct(
            LayoutId::new(0),
            vec![ValueId::new(0), ValueId::new(0)],
        )],
    );
    let where_ = broken_place(&program);
    assert!(where_.contains("code address"), "{where_}");
}

#[test]
fn a_c_type_of_more_leaves_than_the_verifier_takes_is_answered() {
    // Level 13 of `struct { A, A }` is 8192 leaves. The answer comes in
    // time, and not as a walk that never ends: it crosses through memory,
    // from a block and into one, with no leaf listed.
    let mut program = Program::new();
    program.layouts.push(StructDef {
        name: "L0".to_string(),
        fields: vec![Lay::Leaf(Ty::I64)],
    });
    for level in 1..14u32 {
        let below = Lay::Struct(LayoutId::new(level - 1));
        program.layouts.push(StructDef {
            name: format!("L{level}"),
            fields: vec![below.clone(), below],
        });
    }
    let found = layouts(&program, Target::Arm64Apple);
    let answer = crossing(&program, &found, CType::Struct(LayoutId::new(13)));
    let crossed = answer.map(|found| (found.pass, found.leaves.len()));
    assert_eq!(crossed, Ok((Pass::Memory { size: 65536 }, 0)));
    // Level 12 is 4096 leaves under 4095 structs, as many leaves as the
    // verifier takes: it crosses, through memory, however many structs the
    // walk goes through on the way.
    assert_eq!(
        program
            .layout_leaves(LayoutId::new(12))
            .map(|leaves| leaves.len()),
        Ok(MOST_LEAVES as usize)
    );
    let largest = crossing(&program, &found, CType::Struct(LayoutId::new(12)));
    let pass = match &largest {
        Ok(found) => Some(found.pass),
        Err(_) => None,
    };
    assert_eq!(pass, Some(Pass::Memory { size: 32768 }));
    assert!(program.layout_leaves(LayoutId::new(13)).is_err());
}

#[test]
fn an_array_of_as_many_leaves_as_the_verifier_takes_crosses() {
    // One struct of 4096 leaves, each in a struct of its own inside an array:
    // the walk visits more parts than leaves, and the struct still crosses.
    let mut program = Program::new();
    program.layouts.push(StructDef {
        name: "One".to_string(),
        fields: vec![Lay::Leaf(Ty::I64)],
    });
    program.layouts.push(StructDef {
        name: "Row".to_string(),
        fields: vec![Lay::array(
            Lay::array(Lay::Struct(LayoutId::new(0)), 64),
            MOST_LEAVES / 64,
        )],
    });
    program.layouts.push(StructDef {
        name: "Over".to_string(),
        fields: vec![
            Lay::array(Lay::Struct(LayoutId::new(0)), MOST_LEAVES),
            Lay::Leaf(Ty::Ptr),
        ],
    });
    let found = layouts(&program, Target::X8664Linux);
    let row = crossing(&program, &found, CType::Struct(LayoutId::new(1)));
    let pass = match &row {
        Ok(found) => Some(found.pass),
        Err(_) => None,
    };
    assert_eq!(
        pass,
        Some(Pass::Memory {
            size: 8 * MOST_LEAVES
        })
    );
    // One leaf more is past the bound of both: the struct still crosses
    // through memory, and lists no leaf.
    assert!(program.layout_leaves(LayoutId::new(2)).is_err());
    let over = crossing(&program, &found, CType::Struct(LayoutId::new(2)));
    let crossed = over.map(|found| (found.pass, found.leaves.len()));
    assert_eq!(
        crossed,
        Ok((
            Pass::Memory {
                size: 8 * MOST_LEAVES + 8
            },
            0
        ))
    );
}

/// A tower of `depth` levels of `struct { A, A }` over a struct with no field,
/// with `top` as one more layout above it when it is given.
///
/// The tower has twice as many nodes at every level and not one leaf, so a
/// walk bounded by what it FINDS never comes back from it. The verifier takes
/// such a program, so `abi/` has to answer it.
fn empty_tower(depth: u32, top: Option<Vec<Lay>>) -> Program {
    let mut program = Program::new();
    program.layouts.push(StructDef {
        name: "E0".to_string(),
        fields: Vec::new(),
    });
    for level in 1..=depth {
        let below = Lay::Struct(LayoutId::new(level - 1));
        program.layouts.push(StructDef {
            name: format!("E{level}"),
            fields: vec![below.clone(), below],
        });
    }
    if let Some(fields) = top {
        program.layouts.push(StructDef {
            name: "Top".to_string(),
            fields,
        });
    }
    program
}

/// Adds `symbol lus_take(LAYOUT) -> i64` and a `start` that calls it with
/// `leaves`, and says `start` is the main.
fn takes_a_struct(program: &mut Program, layout: LayoutId, leaves: Vec<ValueId>) {
    use lus_backend::rir::{Block, End, FuncId, Function, FunctionFacts, Inst, Op};
    program.symbols.push(Symbol {
        name: "lus_take".to_string(),
        params: vec![CType::Struct(layout)],
        variadic: false,
        result: Some(CType::Leaf(Ty::I64)),
    });
    let mut insts = vec![Inst {
        results: vec![ValueId::new(0)],
        op: Op::ConstI64(7),
    }];
    insts.push(Inst {
        results: vec![ValueId::new(1)],
        op: Op::CallSymbol {
            symbol: SymbolId::new(0),
            args: vec![CArg::Struct(layout, leaves)],
        },
    });
    program.functions.push(Function {
        name: "start".to_string(),
        results: Vec::new(),
        blocks: vec![Block {
            params: Vec::new(),
            insts,
            end: End::Return(Vec::new()),
        }],
        cycle: None,
        facts: FunctionFacts::default(),
    });
    program.main = Some(FuncId::new(0));
}

/// The program is one the verifier takes, or the test fails: what `abi/`
/// answers only matters for a program it was promised.
fn verified(program: &Program) {
    if let Err(found) = verify(program) {
        let lines: Vec<String> = found.iter().map(ToString::to_string).collect();
        panic!("the program does not verify:\n{}", lines.join("\n"));
    }
}

/// How long a walk over layouts may take. Everything here is microseconds; the
/// bound is only there so that a walk that went back to two steps for every
/// level fails instead of hanging the suite.
const SOON: std::time::Duration = std::time::Duration::from_secs(2);

#[test]
fn a_tower_of_empty_structs_does_not_cross_and_says_so_at_once() {
    // A worst case for exponential blowup: 40 levels of `struct { A, A }`
    // over an empty struct. Its size is 0, so it is refused from its size
    // before anything walks over it.
    let started = std::time::Instant::now();
    let mut program = empty_tower(40, None);
    takes_a_struct(&mut program, LayoutId::new(40), Vec::new());
    verified(&program);
    for target in [Target::Arm64Apple, Target::X8664Linux] {
        let found = emit(&program, target, EmitOptions { facts: true });
        assert!(
            matches!(&found, Err(EmitError::Broken(what)) if what.contains("empty struct")),
            "{found:?}"
        );
    }
    let took = started.elapsed();
    assert!(took < SOON, "it took {took:?}");
}

#[test]
fn a_word_beside_a_tower_of_empty_structs_crosses_as_that_one_word() {
    // The same tower under a word. The struct is eight bytes and holds one
    // leaf, so it crosses in one register; the tower beside it holds no scalar
    // and the walk steps over it instead of going into it.
    let started = std::time::Instant::now();
    let mut program = empty_tower(
        40,
        Some(vec![Lay::Leaf(Ty::I64), Lay::Struct(LayoutId::new(40))]),
    );
    let top = LayoutId::new(41);
    takes_a_struct(&mut program, top, vec![ValueId::new(0)]);
    verified(&program);
    let found = layouts(&program, Target::X8664Linux);
    let crossed = crossing(&program, &found, CType::Struct(top));
    let pass = match &crossed {
        Ok(found) => Some(found.pass),
        Err(_) => None,
    };
    assert_eq!(pass, Some(Pass::Words(1)), "{crossed:?}");
    for target in [Target::Arm64Apple, Target::X8664Linux] {
        let text = emit(&program, target, EmitOptions { facts: true });
        let text = match text {
            Ok(text) => text,
            Err(error) => panic!("it has no LLVM IR for {}: {error}", target.triple()),
        };
        assert!(
            text.contains("declare i64 @lus_take(i64 noundef)"),
            "{text}"
        );
    }
    let took = started.elapsed();
    assert!(took < SOON, "it took {took:?}");
}
