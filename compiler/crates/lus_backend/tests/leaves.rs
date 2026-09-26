//! The leaves and the layout of closed types of the real library (`lang.md`
//! 5): what a value of each type is made of at runtime, and how it sits in
//! memory.
//!
//! Each test elaborates `std/` with a source of its own beside it, which
//! names the types it asks about, and asks the table of leaves about the
//! values of those names.

use std::collections::BTreeSet;

use lus_backend::lower::NoLayout;
use lus_backend::lower::leaves::{LeafError, Leaves};
use lus_backend::rir::verify::verify;
use lus_backend::rir::{Lay, Ty, VariantDef};
use lus_core::eval::{Cx, close_body, eval, force};
use lus_core::ids::{GlobalId, Lvl, Mark, Name, TypeConId};
use lus_core::level::LevelGraph;
use lus_core::quote::{QuoteMode, quote};
use lus_core::signature::{GlobalDecl, GlobalKind};
use lus_core::term::Unfold;
use lus_core::value::{Args, Elim, Env, Head, Value};
use lus_elab::files::{DiskFiles, Files, ReadError};
use lus_elab::{collect, load, top};

/// The modules of the library, every one of them.
const LIBRARY: [&str; 8] = [
    "prelude.lus",
    "machine.lus",
    "effects.lus",
    "memory.lus",
    "pool.lus",
    "chain.lus",
    "vec.lus",
    "rc.lus",
];

/// The types the tests ask about, named. `Slot` is a type stuck on the `Nat`
/// it matches on, and `Holder` holds a field of that type; `Any` binds a
/// `Type` in a field that a runtime field mentions, and so do `AnyPtr` and
/// `AnyFn`, while `Tagged` binds one that nothing mentions; `Segment` holds
/// two records; the type of the second field of `Checked` mentions the
/// first, and so does the option inside `Rec`; `Nest` holds itself at a
/// larger type, and `Down(k)` holds `k` boxes that end, `Deep(k)` `k`
/// tuples; `Handle` is an
/// `extern` type the backend does not know.
const TYPES: &str = "\
import memory (Ptr);
import effects (World, Str);
import vec (Vec);

pub Words = Vec(u64, nil);
pub OptionU64 = Option(u64);
pub OptionU64Again = Option(u64);
pub OptionWorld = Option(World);
pub OptionOption = Option(Option(u64));
pub DecU64 = Dec(u64);
pub ListU64 = List(u64);
pub Pair = tuple (* a: u64, * b: Ptr(u64));

pub Point = type Point {
    point(* x: u64, * y: u64);
};

pub Segment = type Segment {
    segment(* from: Point, * to: Point, * tag: u64);
};

pub Slot = function (n: Nat) -> Type {
    match n {
        zero => u64,
        succ(k) => Ptr(u64),
    };
};

pub Holder = type Holder {
    holder(n: Nat, * value: Slot(n));
};

pub Any = type Any {
    any(T: Type, 1 value: T);
};

pub Checked = type Checked {
    checked(* n: u64, * zero: Dec(Eq(u64, n, 0)));
};

pub Box = type Box(T: Type) {
    box(* value: T);
};

pub BoxBox = Box(Box(u64));

pub WithFamily = type WithFamily {
    with_family(* F: function (* x: u64) -> Type, * n: u64);
};

pub Rec = type Rec {
    rec(* n: u64, * inner: Option(Dec(Eq(u64, n, 0))));
};

pub OptionRec = Option(Rec);

pub DecOne = Dec(Eq(u64, 1, 2));
pub DecTwo = Dec(Eq(u64, 3, 4));

pub Tagged = type Tagged {
    tagged(T: Type, * n: u64);
};

pub AnyPtr = type AnyPtr {
    anyptr(T: Type, * p: Ptr(T));
};

pub AnyFn = type AnyFn {
    anyfn(T: Type, * f: function (* x: T) -> T);
};

pub Twice = type Twice(T: Type) {
    twice(* first: T, * second: T);
};

pub Nest = type Nest(T: Type) {
    nest(* value: T, * next: Option(Nest(Twice(T))));
};

pub NestU64 = Nest(u64);

pub Down = function Down(k: Nat) -> Type {
    match k {
        zero => u64,
        succ(j) => Box(Down(j)),
    };
};

pub Down70 = Down(70);

pub Deep = function Deep(k: Nat) -> Type {
    match k {
        zero => u64,
        succ(j) => tuple (* inner: Deep(j)),
    };
};

pub Deep300 = Deep(300);

pub extern Handle: Type;
";

/// The disk with one file that is not on it, beside the library, so the
/// silent `import prelude` finds `std/prelude.lus`.
struct WithSource {
    path: String,
    text: String,
}

impl Files for WithSource {
    fn read(&self, path: &str) -> Result<String, ReadError> {
        if path == self.path {
            return Ok(self.text.clone());
        }
        DiskFiles.read(path)
    }

    fn identity(&self, path: &str) -> Option<String> {
        if path == self.path {
            return Some(self.path.clone());
        }
        DiskFiles.identity(path)
    }

    fn list(&self, dir: &str) -> Option<Vec<String>> {
        let mut found = DiskFiles.list(dir)?;
        if let Some(name) = self.path.strip_prefix(&format!("{dir}/")) {
            found.push(name.to_string());
            found.sort();
        }
        Some(found)
    }
}

/// What a test reads: the core of the run, its graph of levels, and the
/// text of every name.
struct Lib<'a> {
    cx: &'a mut Cx,
    levels: &'a mut LevelGraph,
    texts: Vec<String>,
}

impl Lib<'_> {
    fn name(&self, name: Name) -> String {
        self.texts
            .get(name.0 as usize)
            .cloned()
            .unwrap_or_else(|| "_".to_string())
    }

    /// The one type former of that name.
    fn former(&self, text: &str) -> TypeConId {
        let signature = self.cx.signature();
        let found: Vec<TypeConId> = (0..signature.type_con_count())
            .map(TypeConId::new)
            .filter(|id| {
                signature
                    .type_con(*id)
                    .is_some_and(|decl| self.name(decl.name) == text)
            })
            .collect();
        assert_eq!(found.len(), 1, "type formers named {text}");
        found[0]
    }

    /// The one global of that name.
    fn global(&self, text: &str) -> GlobalId {
        let signature = self.cx.signature();
        let found: Vec<GlobalId> = (0..signature.global_count())
            .map(GlobalId::new)
            .filter(|id| {
                signature
                    .global(*id)
                    .is_some_and(|decl| self.name(decl.name) == text)
            })
            .collect();
        assert_eq!(found.len(), 1, "globals named {text}");
        found[0]
    }

    /// The value of a definition of the source: the type it names.
    fn alias(&self, text: &str) -> Value {
        let id = self.global(text);
        let body = self
            .cx
            .signature()
            .global(id)
            .and_then(|decl| decl.body)
            .expect("a definition with a body");
        eval(self.cx, &Env::empty(), body).expect("the body evaluates")
    }

    /// The type of a global, as a value.
    fn type_of(&self, text: &str) -> Value {
        let id = self.global(text);
        let ty = self.cx.signature().global(id).expect("a global").ty;
        eval(self.cx, &Env::empty(), ty).expect("the type evaluates")
    }

    /// A type former with no argument, or a stuck global of no argument.
    fn plain(&self, text: &str) -> Value {
        Value::TypeCon(self.former(text), Args::from(Vec::new()))
    }

    fn rigid(&self, text: &str) -> Value {
        Value::Rigid(Head::Global(self.global(text)), Vec::new())
    }

    fn leaves_at(
        &mut self,
        table: &mut Leaves,
        depth: Lvl,
        ty: &Value,
    ) -> Result<Vec<Ty>, LeafError> {
        let texts = self.texts.clone();
        let names = move |name: Name| {
            texts
                .get(name.0 as usize)
                .cloned()
                .unwrap_or_else(|| "_".to_string())
        };
        table.leaves_of(self.cx, self.levels, &names, depth, ty)
    }

    fn leaves(&mut self, table: &mut Leaves, ty: &Value) -> Result<Vec<Ty>, LeafError> {
        let texts = self.texts.clone();
        let names = move |name: Name| {
            texts
                .get(name.0 as usize)
                .cloned()
                .unwrap_or_else(|| "_".to_string())
        };
        table.leaves_of(self.cx, self.levels, &names, Lvl(0), ty)
    }

    fn lay(&mut self, table: &mut Leaves, ty: &Value) -> Result<Lay, LeafError> {
        let texts = self.texts.clone();
        let names = move |name: Name| {
            texts
                .get(name.0 as usize)
                .cloned()
                .unwrap_or_else(|| "_".to_string())
        };
        table.lay_of(self.cx, self.levels, &names, Lvl(0), ty)
    }

    fn index(&mut self, table: &mut Leaves, ty: &Value, field: u32) -> Option<u32> {
        let texts = self.texts.clone();
        let names = move |name: Name| {
            texts
                .get(name.0 as usize)
                .cloned()
                .unwrap_or_else(|| "_".to_string())
        };
        table
            .field_index(self.cx, self.levels, &names, Lvl(0), ty, field)
            .expect("the record has a layout")
    }

    /// A closed value of a type: `u64` for a `Type`, and for anything else a
    /// new `axiom` of that type, which stands for a value nothing is known
    /// of. So a type former or a signature can be opened at closed types.
    fn stand_in(&mut self, ty: &Value, name: Name) -> Value {
        let forced = force(self.cx, ty.clone()).expect("the type forces");
        if let Value::Sort(..) = forced {
            return self.rigid("u64");
        }
        let term = quote(self.cx, Lvl(0), &forced, QuoteMode::Folded).expect("a closed type");
        let id = self.cx.signature_mut().add_global(GlobalDecl {
            name,
            ty: term,
            body: None,
            unfold: Unfold::Opaque,
            kind: GlobalKind::Extern,
        });
        Value::Rigid(Head::Global(id), Vec::new())
    }
}

/// Runs a test over the library with the source of the test beside it.
fn with_library(source: &str, work: impl FnOnce(&mut Lib) + Send) {
    lus_testkit::with_big_stack(|| {
        let root = lus_testkit::repo_root();
        let library = root.join("std").to_string_lossy().to_string();
        let path = format!("{library}/the_types_of_a_test.lus");
        let files = WithSource {
            path: path.clone(),
            text: source.to_string(),
        };
        let mut inputs: Vec<String> = LIBRARY
            .iter()
            .map(|name| format!("{library}/{name}"))
            .collect();
        inputs.push(path);
        let mut session = load(&files, &[("std".to_string(), library)], &inputs);
        collect(&mut session);
        assert!(
            session.diagnostics().is_empty(),
            "{:?}",
            session.diagnostics()
        );
        let mut run = top::elaborate(&session);
        let shown: Vec<String> = run
            .diagnostics()
            .iter()
            .map(|diag| format!("{} {}", diag.code, diag.message))
            .collect();
        assert!(shown.is_empty(), "{shown:#?}");
        let texts = run.ctx().name_texts().to_vec();
        let (cx, levels) = run.ctx_mut().core_mut();
        let mut lib = Lib { cx, levels, texts };
        work(&mut lib);
    });
}

/// The variant a leaf is, in the program the table builds.
fn variant(table: &Leaves, leaf: Ty) -> VariantDef {
    let Ty::Variant(id) = leaf else {
        panic!("{leaf:?} is no variant");
    };
    table
        .builder()
        .program()
        .variant(id)
        .cloned()
        .expect("the variant is in the program")
}

/// The one leaf of a list of leaves.
fn one(leaves: Result<Vec<Ty>, LeafError>) -> Ty {
    match leaves.as_deref() {
        Ok([leaf]) => *leaf,
        other => panic!("not one leaf: {other:?}"),
    }
}

/// The constructors of a variant as their names and leaves.
fn ctors(def: &VariantDef) -> Vec<(String, Vec<Ty>)> {
    def.ctors
        .iter()
        .map(|ctor| (ctor.name.clone(), ctor.fields.clone()))
        .collect()
}

#[test]
#[ignore = "waits for the layouts of cells"]
fn a_machine_word_a_string_and_an_address_are_one_leaf_each() {
    with_library(TYPES, |lib| {
        let mut table = Leaves::new();
        let word = lib.rigid("u64");
        let text = lib.rigid("Str");
        let node = lib.plain("Node");
        let ptr = lib.global("Ptr");
        let to_node = Value::Rigid(Head::Global(ptr), vec![Elim::App(Args::from(vec![node]))]);
        assert_eq!(lib.leaves(&mut table, &word), Ok(vec![Ty::I64]));
        assert_eq!(lib.leaves(&mut table, &text), Ok(vec![Ty::Ptr]));
        assert_eq!(lib.leaves(&mut table, &to_node), Ok(vec![Ty::Ptr]));
        assert_eq!(lib.lay(&mut table, &word), Ok(Lay::Leaf(Ty::I64)));
        assert_eq!(lib.lay(&mut table, &to_node), Ok(Lay::Leaf(Ty::Ptr)));
        // None of them made a variant or a struct.
        assert!(table.builder().program().variants.is_empty());
        assert!(table.builder().program().layouts.is_empty());
    });
}

#[test]
#[ignore = "waits for the layouts of cells"]
fn a_function_type_is_one_code_address() {
    with_library(TYPES, |lib| {
        let mut table = Leaves::new();
        let half = lib.type_of("half_u64");
        assert_eq!(lib.leaves(&mut table, &half), Ok(vec![Ty::Code]));
    });
}

#[test]
#[ignore = "waits for the layouts of cells"]
fn a_type_with_no_size_has_no_leaf_and_no_layout() {
    with_library(TYPES, |lib| {
        let mut table = Leaves::new();
        for ty in [lib.rigid("World"), lib.plain("Unit"), lib.plain("Empty")] {
            assert_eq!(lib.leaves(&mut table, &ty), Ok(Vec::new()));
            assert_eq!(
                lib.lay(&mut table, &ty),
                Err(LeafError::NoLayout(NoLayout::NoSize))
            );
        }
    });
}

#[test]
#[ignore = "waits for the layouts of cells"]
fn dec_is_a_variant_of_two_constructors_with_no_fields() {
    with_library(TYPES, |lib| {
        let mut table = Leaves::new();
        let dec = lib.alias("DecU64");
        let leaf = one(lib.leaves(&mut table, &dec));
        let def = variant(&table, leaf);
        assert_eq!(def.name, "Dec");
        assert_eq!(
            ctors(&def),
            vec![("yes".to_string(), vec![]), ("no".to_string(), vec![])]
        );
        assert_eq!(lib.lay(&mut table, &dec), Ok(Lay::Leaf(leaf)));
    });
}

#[test]
#[ignore = "waits for the layouts of cells"]
fn an_option_of_a_word_holds_the_word_in_some() {
    with_library(TYPES, |lib| {
        let mut table = Leaves::new();
        let option = lib.alias("OptionU64");
        let leaf = one(lib.leaves(&mut table, &option));
        let def = variant(&table, leaf);
        assert_eq!(def.name, "Option_i64");
        assert_eq!(
            ctors(&def),
            vec![
                ("none".to_string(), vec![]),
                ("some".to_string(), vec![Ty::I64]),
            ]
        );
    });
}

#[test]
#[ignore = "waits for the layouts of cells"]
fn an_option_of_a_type_with_no_size_is_still_a_variant() {
    with_library(TYPES, |lib| {
        let mut table = Leaves::new();
        let option = lib.alias("OptionWorld");
        let leaf = one(lib.leaves(&mut table, &option));
        let def = variant(&table, leaf);
        assert_eq!(
            ctors(&def),
            vec![("none".to_string(), vec![]), ("some".to_string(), vec![])]
        );
    });
}

#[test]
#[ignore = "waits for the layouts of cells"]
fn an_option_of_an_option_holds_the_inner_variant() {
    with_library(TYPES, |lib| {
        let mut table = Leaves::new();
        let outer = lib.alias("OptionOption");
        let inner = lib.alias("OptionU64");
        let outer_leaf = one(lib.leaves(&mut table, &outer));
        let inner_leaf = one(lib.leaves(&mut table, &inner));
        let def = variant(&table, outer_leaf);
        assert_eq!(def.name, "Option_Option_i64");
        assert_eq!(
            ctors(&def),
            vec![
                ("none".to_string(), vec![]),
                ("some".to_string(), vec![inner_leaf]),
            ]
        );
        assert_eq!(table.builder().program().variants.len(), 2);
        assert_eq!(verify(table.builder().program()), Ok(()));
    });
}

#[test]
#[ignore = "waits for the layouts of cells"]
fn one_type_asked_twice_is_one_variant() {
    with_library(TYPES, |lib| {
        let mut table = Leaves::new();
        let first = lib.alias("OptionU64");
        let second = lib.alias("OptionU64Again");
        let word = lib.rigid("u64");
        let by_hand = Value::TypeCon(lib.former("Option"), Args::from(vec![word]));
        let a = one(lib.leaves(&mut table, &first));
        let b = one(lib.leaves(&mut table, &second));
        let c = one(lib.leaves(&mut table, &by_hand));
        assert_eq!((a, b), (c, c));
        assert_eq!(table.builder().program().variants.len(), 1);
    });
}

#[test]
#[ignore = "waits for the layouts of cells"]
fn a_vec_is_its_address_its_length_and_its_capacity() {
    with_library(TYPES, |lib| {
        let mut table = Leaves::new();
        let words = lib.alias("Words");
        // base, len and cap exist; len_ok and cap_ok are erased; block and
        // perm are marked `1` but are of axiom types, with no size.
        assert_eq!(
            lib.leaves(&mut table, &words),
            Ok(vec![Ty::Ptr, Ty::I64, Ty::I64])
        );
        let found: Vec<Option<u32>> = (0..8)
            .map(|field| lib.index(&mut table, &words, field))
            .collect();
        assert_eq!(
            found,
            vec![Some(0), Some(1), Some(2), None, None, None, None, None]
        );
        let Ok(Lay::Struct(id)) = lib.lay(&mut table, &words) else {
            panic!("a Vec is a struct in memory");
        };
        let layout = table
            .builder()
            .program()
            .layout(id)
            .cloned()
            .expect("the struct");
        assert_eq!(layout.name, "Vec");
        assert_eq!(
            layout.fields,
            vec![Lay::Leaf(Ty::Ptr), Lay::Leaf(Ty::I64), Lay::Leaf(Ty::I64)]
        );
    });
}

#[test]
#[ignore = "waits for the layouts of cells"]
fn a_tuple_is_its_fields_in_order() {
    with_library(TYPES, |lib| {
        let mut table = Leaves::new();
        let pair = lib.alias("Pair");
        assert_eq!(lib.leaves(&mut table, &pair), Ok(vec![Ty::I64, Ty::Ptr]));
        assert_eq!(lib.index(&mut table, &pair, 1), Some(1));
        let Ok(Lay::Struct(id)) = lib.lay(&mut table, &pair) else {
            panic!("a tuple of two words is a struct in memory");
        };
        let layout = table
            .builder()
            .program()
            .layout(id)
            .cloned()
            .expect("the struct");
        assert_eq!(layout.fields, vec![Lay::Leaf(Ty::I64), Lay::Leaf(Ty::Ptr)]);
    });
}

#[test]
#[ignore = "waits for the layouts of cells"]
fn a_node_holds_the_address_of_a_node() {
    with_library(TYPES, |lib| {
        let mut table = Leaves::new();
        let node = lib.plain("Node");
        assert_eq!(lib.leaves(&mut table, &node), Ok(vec![Ty::I64, Ty::Ptr]));
        let Ok(Lay::Struct(id)) = lib.lay(&mut table, &node) else {
            panic!("a node is a struct in memory");
        };
        let layout = table
            .builder()
            .program()
            .layout(id)
            .cloned()
            .expect("the struct");
        assert_eq!(layout.name, "Node");
        assert_eq!(layout.fields, vec![Lay::Leaf(Ty::I64), Lay::Leaf(Ty::Ptr)]);
        // The same question again makes no second struct.
        assert_eq!(lib.lay(&mut table, &node), Ok(Lay::Struct(id)));
        assert_eq!(table.builder().program().layouts.len(), 1);
    });
}

#[test]
#[ignore = "waits for the layouts of cells"]
fn a_record_of_records_is_laid_out_nested() {
    with_library(TYPES, |lib| {
        let mut table = Leaves::new();
        let segment = lib.plain("Segment");
        assert_eq!(lib.leaves(&mut table, &segment), Ok(vec![Ty::I64; 5]));
        let Ok(Lay::Struct(id)) = lib.lay(&mut table, &segment) else {
            panic!("a segment is a struct in memory");
        };
        let program = table.builder().program();
        let layout = program.layout(id).cloned().expect("the struct");
        let [Lay::Struct(from), Lay::Struct(to), Lay::Leaf(Ty::I64)] = layout.fields[..] else {
            panic!("not two points and a word: {:?}", layout.fields);
        };
        assert_eq!(from, to);
        let point = program.layout(from).cloned().expect("the point");
        assert_eq!(point.name, "Point");
        assert_eq!(point.fields, vec![Lay::Leaf(Ty::I64), Lay::Leaf(Ty::I64)]);
        assert_eq!(verify(program), Ok(()));
    });
}

#[test]
#[ignore = "waits for the layouts of cells"]
fn a_field_whose_type_mentions_an_earlier_field_has_its_leaves() {
    with_library(TYPES, |lib| {
        let mut table = Leaves::new();
        let checked = lib.plain("Checked");
        let leaves = lib.leaves(&mut table, &checked).expect("a layout");
        let [Ty::I64, decision] = leaves[..] else {
            panic!("not a word and a decision: {leaves:?}");
        };
        let def = variant(&table, decision);
        assert_eq!(def.name, "Dec");
        assert_eq!(
            ctors(&def),
            vec![("yes".to_string(), vec![]), ("no".to_string(), vec![])]
        );
        // Asked again, the answer is the same and no second variant is made.
        assert_eq!(lib.leaves(&mut table, &checked), Ok(leaves));
        assert_eq!(table.builder().program().variants.len(), 1);
        assert_eq!(lib.index(&mut table, &checked, 1), Some(1));
    });
}

#[test]
#[ignore = "waits for the layouts of cells"]
fn a_number_and_a_list_hold_themselves() {
    with_library(TYPES, |lib| {
        let mut table = Leaves::new();
        let nat = lib.plain("Nat");
        let list = lib.alias("ListU64");
        assert_eq!(
            lib.leaves(&mut table, &nat),
            Err(LeafError::NoLayout(NoLayout::HoldsItself(
                lib.former("Nat")
            )))
        );
        assert_eq!(
            lib.leaves(&mut table, &list),
            Err(LeafError::NoLayout(NoLayout::HoldsItself(
                lib.former("List")
            )))
        );
        // Asked again, the answer is the same, and nothing was built.
        assert_eq!(
            lib.lay(&mut table, &nat),
            Err(LeafError::NoLayout(NoLayout::HoldsItself(
                lib.former("Nat")
            )))
        );
        assert!(table.builder().program().variants.is_empty());
    });
}

#[test]
#[ignore = "waits for the layouts of cells"]
fn a_type_stuck_on_an_erased_value_has_no_layout() {
    with_library(TYPES, |lib| {
        let mut table = Leaves::new();
        // In a field: `Slot(n)` waits on the erased field `n`.
        let holder = lib.plain("Holder");
        let found = lib.leaves(&mut table, &holder);
        assert!(
            matches!(found, Err(LeafError::NoLayout(NoLayout::StuckOnErased(_)))),
            "{found:?}"
        );
        // Closed: `Slot` of a `Nat` nothing is known of.
        let nat = lib.plain("Nat");
        let some_n = lib.stand_in(&nat, Name(0));
        let applied = lus_core::eval::apply(lib.cx, lib.alias("Slot"), Args::from(vec![some_n]))
            .expect("the call evaluates");
        let found = lib.leaves(&mut table, &applied);
        assert!(
            matches!(found, Err(LeafError::NoLayout(NoLayout::StuckOnErased(_)))),
            "{found:?}"
        );
    });
}

#[test]
#[ignore = "waits for the layouts of cells"]
fn a_type_that_a_field_binds_has_no_layout() {
    with_library(TYPES, |lib| {
        let mut table = Leaves::new();
        let any = lib.plain("Any");
        assert_eq!(
            lib.leaves(&mut table, &any),
            Err(LeafError::NoLayout(NoLayout::TypeInAField))
        );
    });
}

/// Every type former of the library at closed arguments, and every runtime
/// binder and result of every `extern`: none gives an internal error, and
/// the ones with no layout are `Nat` and `List`, which hold themselves.
#[test]
#[ignore = "waits for the layouts of cells"]
fn every_type_and_every_extern_of_the_library_is_laid_out() {
    with_library("", |lib| {
        let mut table = Leaves::new();
        let mut refused: Vec<String> = Vec::new();
        let mut internal: Vec<String> = Vec::new();
        let mut asked = 0usize;
        let mut note = |what: String, found: Result<(), LeafError>| match found {
            Ok(()) | Err(LeafError::NoLayout(NoLayout::NoSize)) => {}
            Err(LeafError::NoLayout(why)) => refused.push(format!("{what}: {why:?}")),
            Err(other) => internal.push(format!("{what}: {other:?}")),
        };

        let formers = lib.cx.signature().type_con_count();
        for number in 0..formers {
            let id = TypeConId::new(number);
            let decl = lib
                .cx
                .signature()
                .type_con(id)
                .cloned()
                .expect("the former");
            let name = lib.name(decl.name);
            let mut env = Env::empty();
            let mut args = Vec::new();
            for telescope in [decl.params, decl.indices] {
                let binders = lib
                    .cx
                    .store()
                    .telescope(telescope)
                    .expect("binders")
                    .to_vec();
                for binder in binders {
                    let ty = eval(lib.cx, &env, binder.ty).expect("the binder's type");
                    let value = lib.stand_in(&ty, binder.name);
                    env = env.push(value.clone());
                    args.push(value);
                }
            }
            let ty = Value::TypeCon(id, Args::from(args));
            asked += 1;
            note(name.clone(), lib.leaves(&mut table, &ty).map(|_| ()));
            note(name, lib.lay(&mut table, &ty).map(|_| ()));
        }

        let globals = lib.cx.signature().global_count();
        for number in 0..globals {
            let id = GlobalId::new(number);
            let decl = *lib.cx.signature().global(id).expect("the global");
            if decl.kind != GlobalKind::Extern {
                continue;
            }
            let name = lib.name(decl.name);
            let ty = eval(lib.cx, &Env::empty(), decl.ty).expect("the type");
            let Value::Pi(closure, _) = force(lib.cx, ty).expect("forced") else {
                continue;
            };
            let binders = lib
                .cx
                .store()
                .telescope(closure.telescope)
                .expect("binders")
                .to_vec();
            let mut env = closure.env.clone();
            let mut values = Vec::new();
            for binder in binders {
                let ty = eval(lib.cx, &env, binder.ty).expect("the binder's type");
                if binder.mark_shim() != Mark::Erased {
                    asked += 1;
                    let what = format!("{name}, {}", lib.name(binder.name));
                    note(what, lib.leaves(&mut table, &ty).map(|_| ()));
                }
                let value = lib.stand_in(&ty, binder.name);
                env = env.push(value.clone());
                values.push(value);
            }
            let result = close_body(lib.cx, &closure, &values, 0).expect("the result");
            asked += 1;
            note(
                format!("{name}, result"),
                lib.leaves(&mut table, &result).map(|_| ()),
            );
        }

        assert!(asked > 60, "only {asked} types were asked");
        assert!(internal.is_empty(), "{internal:#?}");
        let names: BTreeSet<String> = refused
            .iter()
            .filter_map(|line| line.split(':').next().map(str::to_string))
            .collect();
        let expected: BTreeSet<String> = ["Nat", "List"].iter().map(|s| s.to_string()).collect();
        assert_eq!(names, expected, "{refused:#?}");
        assert_eq!(verify(table.builder().program()), Ok(()));
    });
}

#[test]
#[ignore = "waits for the layouts of cells"]
fn a_box_of_a_box_of_a_word_is_one_word() {
    with_library(TYPES, |lib| {
        let mut table = Leaves::new();
        let boxed = lib.alias("BoxBox");
        assert_eq!(lib.leaves(&mut table, &boxed), Ok(vec![Ty::I64]));
        assert_eq!(lib.lay(&mut table, &boxed), Ok(Lay::Leaf(Ty::I64)));
    });
}

#[test]
#[ignore = "waits for the layouts of cells"]
fn a_field_of_a_family_type_is_erased() {
    with_library(TYPES, |lib| {
        let mut table = Leaves::new();
        let with_family = lib.plain("WithFamily");
        // `F` is a family, nothing at runtime, and no field mentions it.
        assert_eq!(lib.leaves(&mut table, &with_family), Ok(vec![Ty::I64]));
        assert_eq!(lib.index(&mut table, &with_family, 1), Some(0));
        assert_eq!(lib.index(&mut table, &with_family, 0), None);
    });
}

#[test]
#[ignore = "waits for the layouts of cells"]
fn a_type_field_no_runtime_field_mentions_changes_nothing() {
    with_library(TYPES, |lib| {
        let mut table = Leaves::new();
        let tagged = lib.plain("Tagged");
        assert_eq!(lib.leaves(&mut table, &tagged), Ok(vec![Ty::I64]));
        for refused in ["AnyPtr", "AnyFn", "Any"] {
            let ty = lib.plain(refused);
            assert_eq!(
                lib.leaves(&mut table, &ty),
                Err(LeafError::NoLayout(NoLayout::TypeInAField)),
                "{refused}"
            );
        }
    });
}

#[test]
#[ignore = "waits for the layouts of cells"]
fn an_option_of_a_record_that_holds_an_open_option_is_laid_out() {
    with_library(TYPES, |lib| {
        let mut table = Leaves::new();
        let outer = lib.alias("OptionRec");
        let leaf = one(lib.leaves(&mut table, &outer));
        let def = variant(&table, leaf);
        assert_eq!(def.name, "Option_i64_Option_Dec");
        let [(none, no_leaves), (some, held)] = &ctors(&def)[..] else {
            panic!("not two constructors: {def:?}");
        };
        assert_eq!((none.as_str(), some.as_str()), ("none", "some"));
        assert!(no_leaves.is_empty());
        let [Ty::I64, inner] = held[..] else {
            panic!("not a word and a variant: {held:?}");
        };
        let inner = variant(&table, inner);
        assert_eq!(inner.name, "Option_Dec");
        // The record alone is the same two leaves, and its open field was
        // kept once: the same question gives the same variants.
        let rec = lib.plain("Rec");
        assert_eq!(lib.leaves(&mut table, &rec), Ok(held.clone()));
        assert_eq!(table.builder().program().variants.len(), 3);
        assert_eq!(verify(table.builder().program()), Ok(()));
    });
}

#[test]
#[ignore = "waits for the layouts of cells"]
fn two_decisions_of_different_propositions_are_one_variant() {
    with_library(TYPES, |lib| {
        let mut table = Leaves::new();
        let first = lib.alias("DecOne");
        let second = lib.alias("DecTwo");
        let a = one(lib.leaves(&mut table, &first));
        let b = one(lib.leaves(&mut table, &second));
        assert_eq!(a, b);
        assert_eq!(variant(&table, a).name, "Dec");
        assert_eq!(table.builder().program().variants.len(), 1);
    });
}

#[test]
#[ignore = "waits for the layouts of cells"]
fn the_result_of_half_u64_is_keyed_and_laid_out() {
    with_library(TYPES, |lib| {
        let mut table = Leaves::new();
        let half = lib.type_of("half_u64");
        let Value::Pi(closure, _) = force(lib.cx, half).expect("forced") else {
            panic!("half_u64 is no function");
        };
        // The result under its one parameter, a variable at level 0: its
        // equation names `half(nat(x))`, a call that is stuck on `x`.
        let result = close_body(lib.cx, &closure, &[Value::var(Lvl(0))], 0).expect("the result");
        assert_eq!(
            lib.leaves_at(&mut table, Lvl(1), &result),
            Ok(vec![Ty::I64])
        );
        let first = table
            .keys_mut()
            .key(lib.cx, lib.levels, Lvl(1), &result)
            .expect("a key");
        let second = table
            .keys_mut()
            .key(lib.cx, lib.levels, Lvl(1), &result)
            .expect("a key");
        assert_eq!(first, second);
    });
}

#[test]
#[ignore = "waits for the layouts of cells"]
fn a_type_that_holds_itself_at_a_larger_type_has_no_layout() {
    with_library(TYPES, |lib| {
        let mut table = Leaves::new();
        let nest = lib.alias("NestU64");
        assert_eq!(
            lib.leaves(&mut table, &nest),
            Err(LeafError::NoLayout(NoLayout::HoldsItself(
                lib.former("Nest")
            )))
        );
    });
}

#[test]
#[ignore = "waits for the layouts of cells"]
fn a_type_that_shrinks_to_an_end_is_laid_out() {
    with_library(TYPES, |lib| {
        let mut table = Leaves::new();
        // Seventy boxes, one inside the other, around one word.
        let down = lib.alias("Down70");
        assert_eq!(lib.leaves(&mut table, &down), Ok(vec![Ty::I64]));
        // Three hundred tuples, one inside the other, are deeper than the
        // walk goes.
        let deep = lib.alias("Deep300");
        assert_eq!(lib.leaves(&mut table, &deep), Err(LeafError::TooDeep));
    });
}

#[test]
#[ignore = "waits for the layouts of cells"]
fn an_extern_type_the_backend_does_not_know_has_no_layout() {
    with_library(TYPES, |lib| {
        let mut table = Leaves::new();
        let handle = lib.rigid("Handle");
        assert_eq!(
            lib.leaves(&mut table, &handle),
            Err(LeafError::NoLayout(NoLayout::UnknownExtern(
                lib.global("Handle")
            )))
        );
    });
}
