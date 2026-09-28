//! The leaves and the layout of closed types of the real library (`lang.md`
//! 5): what a value of each type is made of at runtime, and how it sits in
//! memory.
//!
//! Each test of the first part elaborates `std/` with a source of its own
//! beside it, which names the types it asks about, and asks the table of
//! leaves about the values of those names. The tests of the second part ask
//! about pointers, lends and arrays built by hand as core terms.

use std::collections::BTreeSet;

use lus_backend::layout::{Layouts, Target};
use lus_backend::lower::leaves::{LeafError, Leaves};
use lus_backend::lower::{NoLayout, TypeKey};
use lus_backend::rir::verify::verify;
use lus_backend::rir::{Lay, Ty, VariantDef, VariantId};
use lus_core::eval::{Cx, close_body, eval, force};
use lus_core::ids::{GlobalId, Lvl, Mark, Name, TermId, TypeConId};
use lus_core::level::LevelGraph;
use lus_core::quote::{QuoteMode, quote};
use lus_core::signature::{GlobalDecl, GlobalKind};
use lus_core::term::Unfold;
use lus_core::testing::Memory;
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
#[ignore = "waits for places, lends and arrays in the elaborator (lang.md 2.10), and for its program respelled"]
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
#[ignore = "waits for places, lends and arrays in the elaborator (lang.md 2.10), and for its program respelled"]
fn a_function_type_is_one_code_address() {
    with_library(TYPES, |lib| {
        let mut table = Leaves::new();
        let half = lib.type_of("half_u64");
        assert_eq!(lib.leaves(&mut table, &half), Ok(vec![Ty::Code]));
    });
}

#[test]
#[ignore = "waits for places, lends and arrays in the elaborator (lang.md 2.10), and for its program respelled"]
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
#[ignore = "waits for places, lends and arrays in the elaborator (lang.md 2.10), and for its program respelled"]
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
#[ignore = "waits for places, lends and arrays in the elaborator (lang.md 2.10), and for its program respelled"]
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
#[ignore = "waits for places, lends and arrays in the elaborator (lang.md 2.10), and for its program respelled"]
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
#[ignore = "waits for places, lends and arrays in the elaborator (lang.md 2.10), and for its program respelled"]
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
#[ignore = "waits for places, lends and arrays in the elaborator (lang.md 2.10), and for its program respelled"]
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
#[ignore = "waits for places, lends and arrays in the elaborator (lang.md 2.10), and for its program respelled"]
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
#[ignore = "waits for places, lends and arrays in the elaborator (lang.md 2.10), and for its program respelled"]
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
#[ignore = "waits for places, lends and arrays in the elaborator (lang.md 2.10), and for its program respelled"]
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
#[ignore = "waits for places, lends and arrays in the elaborator (lang.md 2.10), and for its program respelled"]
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
#[ignore = "waits for places, lends and arrays in the elaborator (lang.md 2.10), and for its program respelled"]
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
#[ignore = "waits for places, lends and arrays in the elaborator (lang.md 2.10), and for its program respelled"]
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
#[ignore = "waits for places, lends and arrays in the elaborator (lang.md 2.10), and for its program respelled"]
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
#[ignore = "waits for places, lends and arrays in the elaborator (lang.md 2.10), and for its program respelled"]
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
#[ignore = "waits for places, lends and arrays in the elaborator (lang.md 2.10), and for its program respelled"]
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
#[ignore = "waits for places, lends and arrays in the elaborator (lang.md 2.10), and for its program respelled"]
fn a_box_of_a_box_of_a_word_is_one_word() {
    with_library(TYPES, |lib| {
        let mut table = Leaves::new();
        let boxed = lib.alias("BoxBox");
        assert_eq!(lib.leaves(&mut table, &boxed), Ok(vec![Ty::I64]));
        assert_eq!(lib.lay(&mut table, &boxed), Ok(Lay::Leaf(Ty::I64)));
    });
}

#[test]
#[ignore = "waits for places, lends and arrays in the elaborator (lang.md 2.10), and for its program respelled"]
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
#[ignore = "waits for places, lends and arrays in the elaborator (lang.md 2.10), and for its program respelled"]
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
#[ignore = "waits for places, lends and arrays in the elaborator (lang.md 2.10), and for its program respelled"]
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
#[ignore = "waits for places, lends and arrays in the elaborator (lang.md 2.10), and for its program respelled"]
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
#[ignore = "waits for places, lends and arrays in the elaborator (lang.md 2.10), and for its program respelled"]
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
#[ignore = "waits for places, lends and arrays in the elaborator (lang.md 2.10), and for its program respelled"]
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
#[ignore = "waits for places, lends and arrays in the elaborator (lang.md 2.10), and for its program respelled"]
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
#[ignore = "waits for places, lends and arrays in the elaborator (lang.md 2.10), and for its program respelled"]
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

// ---- memory types on terms built by hand ------------------------------------
//
// The library above needs the elaborator to know places, lends and arrays.
// These tests build the core terms of `lang.md` 2.10 and 4.6 by hand, on the
// fixture of `lus_core::testing::Memory`, and ask the same table about them.

/// How many variables the scope of every memory test has. By level: `a` and
/// `b` of type `Place`, the cell `x: u64`, `p: Ptr(u64, heap, .Whole, a)`,
/// `n: Nat` and `count: u64`.
const SCOPE: u32 = 6;

/// The index, at the depth of the scope, of the variable at this level.
fn at(level: u32) -> u32 {
    SCOPE - 1 - level
}

/// The memory fixture with what the tests add to it: `Option`, two closed
/// identities, and `nat`, which reads a `u64` as a `Nat`.
struct Cells {
    m: Memory,
    option: TypeConId,
    first: GlobalId,
    second: GlobalId,
    nat: GlobalId,
}

impl Cells {
    fn new() -> Cells {
        let mut m = Memory::new();
        // Option = type (T: Type) { None; Some(value: T); };
        let sort = m.b.sort();
        let t = m.b.erased("T", sort);
        let option = m.b.declare_type("Option", &[t], &[]);
        m.b.declare_ctor(option, "None", &[], &[]);
        let value_ty = m.b.var(0);
        let value = m.b.binder(Mark::Many, "value", value_ty);
        m.b.declare_ctor(option, "Some", &[value], &[]);
        let place = m.place_ty;
        let first = m.b.declare("first", place);
        let place = m.place_ty;
        let second = m.b.declare("second", place);
        // nat: function (x: u64) -> Nat, which reduces on a literal.
        let u64_ty = m.u64_ty;
        let x = m.b.binder(Mark::Many, "x", u64_ty);
        let nat_ty = m.nat_ty;
        let nat_fn_ty = m.b.pi(&[x], nat_ty);
        let nat = m.b.declare("nat", nat_fn_ty);
        m.b.signature.builtins_mut().nat_of_u64 = Some(nat);
        Cells {
            m,
            option,
            first,
            second,
            nat,
        }
    }

    /// The variable at this level of the scope.
    fn var(&mut self, level: u32) -> TermId {
        self.m.b.var(at(level))
    }

    /// `Ptr(elem, heap, .Whole, alloc)`.
    fn ptr_to(&mut self, elem: TermId, alloc: TermId) -> TermId {
        let heap = self.m.heap;
        self.m.ptr_of(elem, heap, alloc)
    }

    /// `Option(elem)`.
    fn option_of(&mut self, elem: TermId) -> TermId {
        let head = self.m.b.type_con(self.option);
        self.m.b.app(head, &[elem])
    }

    /// `nat(word)`.
    fn nat_of(&mut self, word: TermId) -> TermId {
        let head = self.m.b.global(self.nat);
        self.m.b.app(head, &[word])
    }

    /// The core of the fixture, ready to be asked, and the values of these
    /// terms in the scope.
    fn run(mut self, terms: &[TermId]) -> (Asked, Vec<Value>) {
        let levels = self.m.b.level_graph();
        let cx = self.m.b.take_cx();
        let scope = Env::empty().extend((0..SCOPE).map(|level| Value::var(Lvl(level))));
        let values = terms
            .iter()
            .map(|term| eval(&cx, &scope, *term).expect("the term evaluates"))
            .collect();
        let asked = Asked {
            cells: self,
            cx,
            levels,
            table: Leaves::new(),
        };
        (asked, values)
    }
}

/// The core of a memory test and the table it asks.
struct Asked {
    cells: Cells,
    cx: Cx,
    levels: LevelGraph,
    table: Leaves,
}

impl Asked {
    fn leaves(&mut self, ty: &Value) -> Result<Vec<Ty>, LeafError> {
        let Asked {
            cells,
            cx,
            levels,
            table,
        } = self;
        table.leaves_of(cx, levels, &|name| cells.m.b.text(name), Lvl(SCOPE), ty)
    }

    fn lay(&mut self, ty: &Value) -> Result<Lay, LeafError> {
        let Asked {
            cells,
            cx,
            levels,
            table,
        } = self;
        table.lay_of(cx, levels, &|name| cells.m.b.text(name), Lvl(SCOPE), ty)
    }

    fn index(&mut self, ty: &Value, field: u32) -> Option<u32> {
        let Asked {
            cells,
            cx,
            levels,
            table,
        } = self;
        let names = |name| cells.m.b.text(name);
        table
            .field_index(cx, levels, &names, Lvl(SCOPE), ty, field)
            .expect("the record has a layout")
    }

    fn key(&mut self, ty: &Value) -> TypeKey {
        self.table
            .keys_mut()
            .key(&mut self.cx, &mut self.levels, Lvl(SCOPE), ty)
            .expect("a key")
    }

    /// The variant of a type of one leaf.
    fn variant(&mut self, ty: &Value) -> VariantDef {
        let leaf = one(self.leaves(ty));
        variant(&self.table, leaf)
    }
}

#[test]
fn a_pointer_is_one_address_whatever_its_allocation_and_its_pointee() {
    let mut c = Cells::new();
    let u64_ty = c.m.u64_ty;
    let a = c.var(0);
    let to_word = c.ptr_to(u64_ty, a);
    let n = c.var(4);
    let open = c.m.b.array(u64_ty, n);
    let a = c.var(0);
    let to_open = c.ptr_to(open, a);
    let str_ty = c.m.b.global(c.m.str_type);
    let first = c.m.b.global(c.first);
    let to_text = c.ptr_to(str_ty, first);
    let (mut run, values) = c.run(&[to_word, to_open, to_text]);
    for value in &values {
        assert_eq!(run.leaves(value), Ok(vec![Ty::Ptr]));
        assert_eq!(run.lay(value), Ok(Lay::Leaf(Ty::Ptr)));
    }
    assert!(run.table.builder().program().layouts.is_empty());
}

#[test]
fn two_pointers_of_two_allocations_are_one_key() {
    let mut c = Cells::new();
    let u64_ty = c.m.u64_ty;
    let (a, b) = (c.var(0), c.var(1));
    let by_a = c.ptr_to(u64_ty, a);
    let by_b = c.ptr_to(u64_ty, b);
    // Two closed identities are folded as well: no layout reads one.
    let (first, second) = (c.m.b.global(c.first), c.m.b.global(c.second));
    let by_first = c.ptr_to(u64_ty, first);
    let by_second = c.ptr_to(u64_ty, second);
    let first = c.m.b.global(c.first);
    let inner = c.ptr_to(u64_ty, first);
    let maybe_first = c.option_of(inner);
    let second = c.m.b.global(c.second);
    let inner = c.ptr_to(u64_ty, second);
    let maybe_second = c.option_of(inner);
    let terms = [by_a, by_b, by_first, by_second, maybe_first, maybe_second];
    let (mut run, v) = c.run(&terms);
    let keys: Vec<TypeKey> = v[..4].iter().map(|value| run.key(value)).collect();
    assert!(keys.iter().all(|key| *key == keys[0]), "{keys:?}");
    // So an instance at either is one instance, and an option of either is
    // one variant.
    assert_eq!(run.key(&v[4]), run.key(&v[5]));
    assert_eq!(one(run.leaves(&v[4])), one(run.leaves(&v[5])));
    assert_eq!(run.table.builder().program().variants.len(), 1);
}

#[test]
fn two_lends_of_two_cells_are_one_key() {
    let mut c = Cells::new();
    let u64_ty = c.m.u64_ty;
    let x = c.m.b.cell(at(2));
    let of_x = c.m.b.ref_ty(u64_ty, x);
    let p = c.m.b.cell(at(3));
    let pointee = c.m.b.val_place(p);
    let of_pointee = c.m.b.ref_ty(u64_ty, pointee);
    let a = c.m.b.abstract_place(at(0));
    let mut_a = c.m.b.mut_ty(u64_ty, a);
    let x = c.m.b.cell(at(2));
    let mut_x = c.m.b.mut_ty(u64_ty, x);
    let (mut run, v) = c.run(&[of_x, of_pointee, mut_a, mut_x]);
    assert_eq!(run.key(&v[0]), run.key(&v[1]));
    assert_eq!(run.key(&v[2]), run.key(&v[3]));
    assert_ne!(run.key(&v[0]), run.key(&v[2]));
}

#[test]
fn a_lend_is_one_address_and_nothing_for_a_token() {
    let mut c = Cells::new();
    let u64_ty = c.m.u64_ty;
    let heap_ty = c.m.heap_ty;
    let x = c.m.b.cell(at(2));
    let reader = c.m.b.ref_ty(u64_ty, x);
    let x = c.m.b.cell(at(2));
    let writer = c.m.b.mut_ty(u64_ty, x);
    let a = c.m.b.abstract_place(at(0));
    let token_reader = c.m.b.ref_ty(heap_ty, a);
    let a = c.m.b.abstract_place(at(0));
    let token_writer = c.m.b.mut_ty(heap_ty, a);
    // A lend of an array reads nothing of its length.
    let n = c.var(4);
    let open = c.m.b.array(u64_ty, n);
    let a = c.m.b.abstract_place(at(0));
    let open_reader = c.m.b.ref_ty(open, a);
    let terms = [reader, writer, token_reader, token_writer, open_reader];
    let (mut run, v) = c.run(&terms);
    for value in [&v[0], &v[1], &v[4]] {
        assert_eq!(run.leaves(value), Ok(vec![Ty::Ptr]));
        assert_eq!(run.lay(value), Ok(Lay::Leaf(Ty::Ptr)));
    }
    for token in [&v[2], &v[3]] {
        assert_eq!(run.leaves(token), Ok(Vec::new()));
        assert_eq!(run.lay(token), Err(LeafError::NoLayout(NoLayout::NoSize)));
    }
}

#[test]
fn a_string_is_held_behind_a_lend_and_has_no_layout_bare() {
    let mut c = Cells::new();
    let str_ty = c.m.b.global(c.m.str_type);
    let a = c.m.b.abstract_place(at(0));
    let text = c.m.b.ref_ty(str_ty, a);
    let bare = c.m.b.global(c.m.str_type);
    let (mut run, v) = c.run(&[text, bare]);
    assert_eq!(run.leaves(&v[0]), Ok(vec![Ty::Ptr]));
    assert_eq!(run.lay(&v[0]), Ok(Lay::Leaf(Ty::Ptr)));
    assert_eq!(
        run.leaves(&v[1]),
        Err(LeafError::NoLayout(NoLayout::NoSize))
    );
    assert_eq!(run.lay(&v[1]), Err(LeafError::NoLayout(NoLayout::NoSize)));
}

#[test]
fn an_array_is_its_element_once_per_element() {
    let mut c = Cells::new();
    let u64_ty = c.m.u64_ty;
    let heap_ty = c.m.heap_ty;
    let three = c.m.b.nat_lit(3);
    let words = c.m.b.array(u64_ty, three);
    let two = c.m.b.nat_lit(2);
    let pair = c.m.b.array(u64_ty, two);
    let two = c.m.b.nat_lit(2);
    let square = c.m.b.array(pair, two);
    // `nat(4)` of a literal is closed.
    let four_word = c.m.b.u64_lit(4);
    let four = c.nat_of(four_word);
    let a = c.var(0);
    let to_word = c.ptr_to(u64_ty, a);
    let pointers = c.m.b.array(to_word, four);
    let zero = c.m.b.nat_lit(0);
    let empty = c.m.b.array(u64_ty, zero);
    let four = c.m.b.nat_lit(4);
    let tokens = c.m.b.array(heap_ty, four);
    let (mut run, v) = c.run(&[words, square, pointers, empty, tokens]);
    assert_eq!(run.leaves(&v[0]), Ok(vec![Ty::I64; 3]));
    assert_eq!(run.lay(&v[0]), Ok(Lay::array(Lay::Leaf(Ty::I64), 3)));
    assert_eq!(run.leaves(&v[1]), Ok(vec![Ty::I64; 4]));
    assert_eq!(
        run.lay(&v[1]),
        Ok(Lay::array(Lay::array(Lay::Leaf(Ty::I64), 2), 2))
    );
    assert_eq!(run.leaves(&v[2]), Ok(vec![Ty::Ptr; 4]));
    assert_eq!(run.lay(&v[2]), Ok(Lay::array(Lay::Leaf(Ty::Ptr), 4)));
    // `[u64; 0]` holds no leaf and still has a layout: zero words.
    assert_eq!(run.leaves(&v[3]), Ok(Vec::new()));
    assert_eq!(run.lay(&v[3]), Ok(Lay::array(Lay::Leaf(Ty::I64), 0)));
    // An array of a type with no size has none (`lang.md` 3.3).
    assert_eq!(run.leaves(&v[4]), Ok(Vec::new()));
    assert_eq!(run.lay(&v[4]), Err(LeafError::NoLayout(NoLayout::NoSize)));
    assert!(run.table.builder().program().layouts.is_empty());
}

#[test]
fn an_array_whose_length_runs_has_no_layout_at_a_local_or_in_a_record() {
    let mut c = Cells::new();
    let u64_ty = c.m.u64_ty;
    let count = c.var(5);
    let length = c.nat_of(count);
    let running = c.m.b.array(u64_ty, length);
    let n = c.var(4);
    let open = c.m.b.array(u64_ty, n);
    // (len: u64, buf: [u64; n]), an entry of a tuple.
    let len = c.m.b.binder(Mark::Many, "len", u64_ty);
    let n = c.m.b.var(at(4) + 1);
    let field = c.m.b.array(u64_ty, n);
    let buf = c.m.b.binder(Mark::Many, "buf", field);
    let record = c.m.b.tuple_ty(&[len, buf]);
    let (mut run, v) = c.run(&[running, open, record]);
    for value in &v {
        let leaves = run.leaves(value);
        assert!(
            matches!(leaves, Err(LeafError::NoLayout(NoLayout::StuckOnErased(_)))),
            "{leaves:?}"
        );
        let lay = run.lay(value);
        assert!(
            matches!(lay, Err(LeafError::NoLayout(NoLayout::StuckOnErased(_)))),
            "{lay:?}"
        );
    }
    // The answer names the length as it was written.
    let Err(LeafError::NoLayout(NoLayout::StuckOnErased(length))) = run.leaves(&v[0]) else {
        panic!("the array has a layout");
    };
    let written = run.cells.m.b.print_in(&run.cx, length);
    assert!(written.starts_with("nat("), "{written}");
}

#[test]
fn a_record_holds_an_array_in_place() {
    let mut c = Cells::new();
    let u64_ty = c.m.u64_ty;
    let len = c.m.b.binder(Mark::Many, "len", u64_ty);
    let four = c.m.b.nat_lit(4);
    let field = c.m.b.array(u64_ty, four);
    let buf = c.m.b.binder(Mark::Many, "buf", field);
    let record = c.m.b.tuple_ty(&[len, buf]);
    // An array far longer than a list of values still has a layout.
    let million = c.m.b.nat_lit(1_000_000);
    let big = c.m.b.array(u64_ty, million);
    let len = c.m.b.binder(Mark::Many, "len", u64_ty);
    let million = c.m.b.nat_lit(1_000_000);
    let field = c.m.b.array(u64_ty, million);
    let buf = c.m.b.binder(Mark::Many, "buf", field);
    let big_record = c.m.b.tuple_ty(&[len, buf]);
    let (mut run, v) = c.run(&[record, big, big_record]);
    assert_eq!(run.leaves(&v[0]), Ok(vec![Ty::I64; 5]));
    let Ok(Lay::Struct(id)) = run.lay(&v[0]) else {
        panic!("a word and an array are a struct in memory");
    };
    let layout = run
        .table
        .builder()
        .program()
        .layout(id)
        .cloned()
        .expect("the struct");
    assert_eq!(
        layout.fields,
        vec![Lay::Leaf(Ty::I64), Lay::array(Lay::Leaf(Ty::I64), 4)]
    );
    assert_eq!(run.index(&v[0], 1), Some(1));
    assert_eq!(run.leaves(&v[1]), Err(LeafError::TooDeep));
    assert_eq!(
        run.lay(&v[1]),
        Ok(Lay::array(Lay::Leaf(Ty::I64), 1_000_000))
    );
    assert_eq!(run.leaves(&v[2]), Err(LeafError::TooDeep));
    assert!(matches!(run.lay(&v[2]), Ok(Lay::Struct(_))));
    assert_eq!(run.index(&v[2], 1), Some(1));
    assert_eq!(verify(run.table.builder().program()), Ok(()));
}

#[test]
fn an_option_of_one_address_is_a_niche() {
    let mut c = Cells::new();
    let u64_ty = c.m.u64_ty;
    let a = c.var(0);
    let to_word = c.ptr_to(u64_ty, a);
    let of_pointer = c.option_of(to_word);
    // Option((p: Ptr(u64, heap, .Whole, a), empty: 0 Cell(u64))): the fact
    // is erased, and the one runtime leaf is the address.
    let a = c.var(0);
    let to_word = c.ptr_to(u64_ty, a);
    let p = c.m.b.binder(Mark::Many, "p", to_word);
    let content = c.m.cell_of(u64_ty);
    let empty = c.m.b.erased("empty", content);
    let with_fact = c.m.b.tuple_ty(&[p, empty]);
    let of_pair = c.option_of(with_fact);
    let x = c.m.b.cell(at(2));
    let reader = c.m.b.ref_ty(u64_ty, x);
    let of_reader = c.option_of(reader);
    let of_word = c.option_of(u64_ty);
    let (mut run, v) = c.run(&[of_pointer, of_pair, of_reader, of_word]);
    for value in &v[..3] {
        let def = run.variant(value);
        assert_eq!(
            ctors(&def),
            vec![
                ("None".to_string(), vec![]),
                ("Some".to_string(), vec![Ty::Ptr]),
            ]
        );
        assert_eq!(def.niche(), Some(1));
    }
    // The three are one variant: it is made of the same leaves.
    assert_eq!(run.table.builder().program().variants.len(), 1);
    assert_eq!(run.variant(&v[3]).niche(), None);
    let program = run.table.builder().program().clone();
    assert_eq!(verify(&program), Ok(()));
    let layouts = Layouts::new(&program, Target::X8664Linux).expect("the program is laid out");
    let niche = layouts
        .of_variant(VariantId::new(0))
        .expect("the niche is laid out");
    assert_eq!((niche.size, niche.niche), (8, Some(1)));
}

#[test]
fn a_runtime_field_that_lends_a_type_of_its_record_has_no_layout() {
    let mut c = Cells::new();
    // (T: Type, r: ref T): the address is there, but what `T` is, is not.
    let sort = c.m.b.sort();
    let t = c.m.b.erased("T", sort);
    let t_var = c.m.b.var(0);
    let a = c.m.b.abstract_place(at(0) + 1);
    let lent = c.m.b.ref_ty(t_var, a);
    let r = c.m.b.binder(Mark::Many, "r", lent);
    let record = c.m.b.tuple_ty(&[t, r]);
    let (mut run, v) = c.run(&[record]);
    assert_eq!(
        run.leaves(&v[0]),
        Err(LeafError::NoLayout(NoLayout::TypeInAField))
    );
}

#[test]
fn a_type_that_waits_on_the_content_of_a_cell_has_no_layout() {
    let mut c = Cells::new();
    // match p.val { .Uninit => u64, .Init(v) => u64 }: `p` has no twin here,
    // so its content is an erased value nothing is known of.
    let p = c.m.b.cell(at(3));
    let content = c.m.b.val(p);
    let motive = c.m.b.sort();
    let (uninit, init, cell) = (c.m.uninit, c.m.init, c.m.cell);
    let u64_ty = c.m.u64_ty;
    let arms = [(uninit, u64_ty), (init, u64_ty)];
    let chosen = c.m.b.match_on(content, cell, motive, &arms);
    let (mut run, v) = c.run(&[chosen]);
    let found = run.leaves(&v[0]);
    assert!(
        matches!(found, Err(LeafError::NoLayout(NoLayout::StuckOnErased(_)))),
        "{found:?}"
    );
}
