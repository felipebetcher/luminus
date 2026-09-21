//! The printed form of every node, on trees made by hand with the builder.
//!
//! Each test builds the tree of the program in its comment and snapshots what
//! `print_ast` gives. Write `LUS_BLESS=1` in the environment to record a
//! snapshot again.

use std::path::Path;

use lus_diag::span::{FileId, Span};
use lus_syntax::ast::{
    Arg, AstBuilder, BinOp, Binder, Branch, CtorDecl, Ends, Expr, ExprId, FieldPat, FunctionData,
    Ident, LoopData, LoopState, Mark, MatchData, Pat, PatId, Stmt, StmtId, TupleTypeData,
    TypeDefData,
};
use lus_syntax::intern::Interner;
use lus_syntax::print::print_ast;

/// A builder, its interner and the source the string literals are read from.
struct Tree {
    builder: AstBuilder,
    interner: Interner,
    text: String,
}

impl Tree {
    /// A tree of the first file, holding nothing yet.
    fn new() -> Self {
        Tree {
            builder: AstBuilder::new(FileId::new(0)),
            interner: Interner::new(),
            text: String::new(),
        }
    }

    /// A name. The printer does not read spans, so every node gets the same.
    fn ident(&mut self, text: &str) -> Ident {
        Ident::new(self.interner.intern(text), Span::empty(0))
    }

    /// An expression node.
    fn expr(&mut self, expr: Expr) -> ExprId {
        self.builder.add_expr(expr, Span::empty(0))
    }

    /// A pattern node.
    fn pat(&mut self, pat: Pat) -> PatId {
        self.builder.add_pat(pat, Span::empty(0))
    }

    /// A statement node.
    fn stmt(&mut self, stmt: Stmt) -> StmtId {
        self.builder.add_stmt(stmt, Span::empty(0))
    }

    /// `name` as an expression.
    fn name(&mut self, text: &str) -> ExprId {
        let ident = self.ident(text);
        self.expr(Expr::Name(ident))
    }

    /// A number, as its digits.
    fn number(&mut self, digits: &str) -> ExprId {
        let sym = self.interner.intern(digits);
        self.expr(Expr::Number(sym))
    }

    /// A string. Its literal goes into the source, and the node keeps the span.
    fn string(&mut self, literal: &str) -> ExprId {
        let start = u32::try_from(self.text.len()).unwrap_or(0);
        self.text.push_str(literal);
        let end = u32::try_from(self.text.len()).unwrap_or(0);
        self.expr(Expr::Str(Span::new(start, end)))
    }

    /// `name` as a pattern.
    fn pat_name(&mut self, text: &str) -> PatId {
        let ident = self.ident(text);
        self.pat(Pat::Name(ident))
    }

    /// A field of a pattern, bound by position.
    fn field(&mut self, pat: PatId) -> FieldPat {
        FieldPat { name: None, pat }
    }

    /// A block of statements.
    fn block(&mut self, stmts: &[StmtId]) -> ExprId {
        let stmts = self.builder.add_stmt_list(stmts);
        self.expr(Expr::Block { stmts })
    }

    /// A block with one expression statement in it.
    fn body(&mut self, value: ExprId) -> ExprId {
        let stmt = self.stmt(Stmt::Expr(value));
        self.block(&[stmt])
    }

    /// `name = value;` at the top level.
    fn def(&mut self, text: &str, value: ExprId) -> StmtId {
        let name = self.ident(text);
        self.stmt(Stmt::Def {
            is_pub: false,
            name,
            ty: None,
            value: Some(value),
        })
    }

    /// The whole file, printed.
    fn print(self, top: &[StmtId]) -> String {
        let Tree {
            mut builder,
            interner,
            text,
        } = self;
        let top = builder.add_stmt_list(top);
        let ast = builder.finish(top);
        print_ast(&ast, &text, &interner)
    }
}

/// Compares what came out with the snapshot of that name.
fn snap(name: &str, actual: &str) {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/snapshots/print")
        .join(format!("{name}.ast"));
    lus_testkit::snapshot(&path, actual);
}

// ---- statements ------------------------------------------------------------

/// `x = 1;`
#[test]
fn def_with_a_value() {
    let mut tree = Tree::new();
    let one = tree.number("1");
    let stmt = tree.def("x", one);
    snap("def", &tree.print(&[stmt]));
}

/// `pub x: Nat = 1;`
#[test]
fn def_that_is_public_and_declares_its_type() {
    let mut tree = Tree::new();
    let ty = tree.name("Nat");
    let one = tree.number("1");
    let name = tree.ident("x");
    let stmt = tree.stmt(Stmt::Def {
        is_pub: true,
        name,
        ty: Some(ty),
        value: Some(one),
    });
    snap("def_pub_typed", &tree.print(&[stmt]));
}

/// `g: T;`, a forward declaration, which has a type and no value.
#[test]
fn def_without_a_value() {
    let mut tree = Tree::new();
    let ty = tree.name("T");
    let name = tree.ident("g");
    let stmt = tree.stmt(Stmt::Def {
        is_pub: false,
        name,
        ty: Some(ty),
        value: None,
    });
    snap("def_forward", &tree.print(&[stmt]));
}

/// `import memory;`
#[test]
fn import_without_names() {
    let mut tree = Tree::new();
    let memory = tree.ident("memory");
    let module = tree.builder.add_idents(&[memory]);
    let stmt = tree.stmt(Stmt::Import {
        module,
        names: None,
    });
    snap("import", &tree.print(&[stmt]));
}

/// `import std.vec (Vec, new);`
#[test]
fn import_with_names() {
    let mut tree = Tree::new();
    let std = tree.ident("std");
    let vec = tree.ident("vec");
    let module = tree.builder.add_idents(&[std, vec]);
    let first = tree.ident("Vec");
    let second = tree.ident("new");
    let names = tree.builder.add_idents(&[first, second]);
    let stmt = tree.stmt(Stmt::Import {
        module,
        names: Some(names),
    });
    snap("import_names", &tree.print(&[stmt]));
}

/// `import vec ();`, whose empty list is not the same as no list at all.
#[test]
fn import_with_an_empty_list_of_names() {
    let mut tree = Tree::new();
    let vec = tree.ident("vec");
    let module = tree.builder.add_idents(&[vec]);
    let names = tree.builder.add_idents(&[]);
    let stmt = tree.stmt(Stmt::Import {
        module,
        names: Some(names),
    });
    snap("import_no_names", &tree.print(&[stmt]));
}

/// `pub extern add_u64: T;` and `extern puts: T;`
#[test]
fn extern_with_and_without_pub() {
    let mut tree = Tree::new();
    let first_ty = tree.name("T");
    let first_name = tree.ident("add_u64");
    let first = tree.stmt(Stmt::Extern {
        is_pub: true,
        name: first_name,
        ty: first_ty,
    });
    let second_ty = tree.name("T");
    let second_name = tree.ident("puts");
    let second = tree.stmt(Stmt::Extern {
        is_pub: false,
        name: second_name,
        ty: second_ty,
    });
    snap("extern", &tree.print(&[first, second]));
}

/// `pub axiom nat: T;`
#[test]
fn axiom_declares_a_name() {
    let mut tree = Tree::new();
    let ty = tree.name("T");
    let name = tree.ident("nat");
    let stmt = tree.stmt(Stmt::Axiom {
        is_pub: true,
        name,
        ty,
    });
    snap("axiom", &tree.print(&[stmt]));
}

/// `x = { world = puts(world); world; };`
#[test]
fn let_binds_a_name_in_a_block() {
    let mut tree = Tree::new();
    let pat = tree.pat_name("world");
    let callee = tree.name("puts");
    let argument = tree.name("world");
    let args = tree.builder.add_args(&[Arg {
        name: None,
        value: argument,
    }]);
    let call = tree.expr(Expr::Call { callee, args });
    let binding = tree.stmt(Stmt::Let {
        pat,
        ty: None,
        value: call,
        else_branches: None,
    });
    let last = tree.name("world");
    let last = tree.stmt(Stmt::Expr(last));
    let block = tree.block(&[binding, last]);
    let stmt = tree.def("x", block);
    snap("let", &tree.print(&[stmt]));
}

/// `x = { yes(room): Dec = test else { no(_) => grow, }; room; };`
#[test]
fn let_with_a_declared_type_and_exits() {
    let mut tree = Tree::new();
    let room = tree.pat_name("room");
    let room = tree.field(room);
    let fields = tree.builder.add_field_pats(&[room]);
    let yes = tree.ident("yes");
    let pat = tree.pat(Pat::Ctor { name: yes, fields });
    let ty = tree.name("Dec");
    let value = tree.name("test");
    let ignored = tree.pat(Pat::Wildcard);
    let ignored = tree.field(ignored);
    let ignored = tree.builder.add_field_pats(&[ignored]);
    let no = tree.ident("no");
    let no = tree.pat(Pat::Ctor {
        name: no,
        fields: ignored,
    });
    let grow = tree.name("grow");
    let branches = tree.builder.add_branches(&[Branch {
        pat: no,
        body: grow,
    }]);
    let binding = tree.stmt(Stmt::Let {
        pat,
        ty: Some(ty),
        value,
        else_branches: Some(branches),
    });
    let last = tree.name("room");
    let last = tree.stmt(Stmt::Expr(last));
    let block = tree.block(&[binding, last]);
    let stmt = tree.def("x", block);
    snap("let_typed_else", &tree.print(&[stmt]));
}

/// A statement, a pattern and an expression that the parser could not read.
#[test]
fn error_nodes_say_so() {
    let mut tree = Tree::new();
    let bad_stmt = tree.stmt(Stmt::Error);
    let bad_expr = tree.expr(Expr::Error);
    let bad_pat = tree.pat(Pat::Error);
    let binding = tree.stmt(Stmt::Let {
        pat: bad_pat,
        ty: None,
        value: bad_expr,
        else_branches: None,
    });
    let block = tree.block(&[bad_stmt, binding]);
    let stmt = tree.def("x", block);
    snap("error", &tree.print(&[stmt]));
}

// ---- expressions -----------------------------------------------------------

/// `x = Type;` and `y = _;`
#[test]
fn the_word_type_and_the_hole() {
    let mut tree = Tree::new();
    let word = tree.expr(Expr::Type);
    let first = tree.def("x", word);
    let hole = tree.expr(Expr::Hole);
    let second = tree.def("y", hole);
    snap("type_and_hole", &tree.print(&[first, second]));
}

/// `x = "hello\n";`
#[test]
fn a_string_prints_its_literal() {
    let mut tree = Tree::new();
    let literal = tree.string("\"hello\\n\"");
    let stmt = tree.def("x", literal);
    snap("string", &tree.print(&[stmt]));
}

/// `x = vector.perm.base;`
#[test]
fn a_path_reaches_a_field() {
    let mut tree = Tree::new();
    let base = tree.name("vector");
    let perm = tree.ident("perm");
    let inner = tree.expr(Expr::Path { base, field: perm });
    let field = tree.ident("base");
    let path = tree.expr(Expr::Path { base: inner, field });
    let stmt = tree.def("x", path);
    snap("path", &tree.print(&[stmt]));
}

/// `x = walk(next, tail, decreases: shorter);`
#[test]
fn a_call_takes_arguments_by_position_and_by_name() {
    let mut tree = Tree::new();
    let callee = tree.name("walk");
    let next = tree.name("next");
    let tail = tree.name("tail");
    let shorter = tree.name("shorter");
    let by_name = tree.ident("decreases");
    let args = tree.builder.add_args(&[
        Arg {
            name: None,
            value: next,
        },
        Arg {
            name: None,
            value: tail,
        },
        Arg {
            name: Some(by_name),
            value: shorter,
        },
    ]);
    let call = tree.expr(Expr::Call { callee, args });
    let stmt = tree.def("x", call);
    snap("call", &tree.print(&[stmt]));
}

/// `x = (found, same, perm);`
#[test]
fn a_tuple_holds_its_elements() {
    let mut tree = Tree::new();
    let found = tree.name("found");
    let same = tree.name("same");
    let perm = tree.name("perm");
    let elems = tree.builder.add_args(&[
        Arg {
            name: None,
            value: found,
        },
        Arg {
            name: None,
            value: same,
        },
        Arg {
            name: None,
            value: perm,
        },
    ]);
    let tuple = tree.expr(Expr::Tuple { elems });
    let stmt = tree.def("x", tuple);
    snap("tuple", &tree.print(&[stmt]));
}

/// `x = (opened, content, others: others);`, a tuple that passes an implicit
/// field by name.
#[test]
fn a_tuple_passes_a_field_by_name() {
    let mut tree = Tree::new();
    let opened = tree.name("opened");
    let content = tree.name("content");
    let others = tree.name("others");
    let by_name = tree.ident("others");
    let elems = tree.builder.add_args(&[
        Arg {
            name: None,
            value: opened,
        },
        Arg {
            name: None,
            value: content,
        },
        Arg {
            name: Some(by_name),
            value: others,
        },
    ]);
    let tuple = tree.expr(Expr::Tuple { elems });
    let stmt = tree.def("x", tuple);
    snap("tuple_named", &tree.print(&[stmt]));
}

/// `x = lower + (upper - lower) / 2 < count;` and `y = a == b;`
#[test]
fn every_operator_has_its_sign() {
    let mut tree = Tree::new();
    let upper = tree.name("upper");
    let lower = tree.name("lower");
    let difference = tree.expr(Expr::Binary {
        op: BinOp::Sub,
        lhs: upper,
        rhs: lower,
    });
    let two = tree.number("2");
    let half = tree.expr(Expr::Binary {
        op: BinOp::Div,
        lhs: difference,
        rhs: two,
    });
    let lower = tree.name("lower");
    let sum = tree.expr(Expr::Binary {
        op: BinOp::Add,
        lhs: lower,
        rhs: half,
    });
    let count = tree.name("count");
    let test = tree.expr(Expr::Binary {
        op: BinOp::Lt,
        lhs: sum,
        rhs: count,
    });
    let first = tree.def("x", test);
    let a = tree.name("a");
    let b = tree.name("b");
    let same = tree.expr(Expr::Binary {
        op: BinOp::EqEq,
        lhs: a,
        rhs: b,
    });
    let second = tree.def("y", same);
    snap("binary", &tree.print(&[first, second]));
}

/// `x = function ((heap, log), item: pair) { item; };`
#[test]
fn a_lambda_takes_patterns_and_names() {
    let mut tree = Tree::new();
    let heap = tree.pat_name("heap");
    let heap = tree.field(heap);
    let log = tree.pat_name("log");
    let log = tree.field(log);
    let fields = tree.builder.add_field_pats(&[heap, log]);
    let pair = tree.pat(Pat::Tuple { fields });
    let first = tree.field(pair);
    let item = tree.pat_name("item");
    let by_name = tree.ident("pair");
    let second = FieldPat {
        name: Some(by_name),
        pat: item,
    };
    let params = tree.builder.add_field_pats(&[first, second]);
    let item = tree.name("item");
    let body = tree.body(item);
    let lambda = tree.expr(Expr::Lambda { params, body });
    let stmt = tree.def("x", lambda);
    snap("lambda", &tree.print(&[stmt]));
}

/// `x = match items { nil => zero, cons(head, tail) => head, };`
#[test]
fn a_match_lists_its_branches() {
    let mut tree = Tree::new();
    let scrutinee = tree.name("items");
    let nil = tree.pat_name("nil");
    let zero = tree.name("zero");
    let head = tree.pat_name("head");
    let head = tree.field(head);
    let tail = tree.pat_name("tail");
    let tail = tree.field(tail);
    let fields = tree.builder.add_field_pats(&[head, tail]);
    let cons = tree.ident("cons");
    let cons = tree.pat(Pat::Ctor { name: cons, fields });
    let body = tree.name("head");
    let branches = tree.builder.add_branches(&[
        Branch {
            pat: nil,
            body: zero,
        },
        Branch { pat: cons, body },
    ]);
    let data = tree.builder.add_match(MatchData {
        scrutinee,
        motive: None,
        branches,
    });
    let value = tree.expr(Expr::Match(data));
    let stmt = tree.def("x", value);
    snap("match", &tree.print(&[stmt]));
}

/// `x = match e as n return Family(n) { };`
#[test]
fn a_match_may_write_its_motive() {
    let mut tree = Tree::new();
    let scrutinee = tree.name("e");
    let bound = tree.ident("n");
    let callee = tree.name("Family");
    let argument = tree.name("n");
    let args = tree.builder.add_args(&[Arg {
        name: None,
        value: argument,
    }]);
    let motive = tree.expr(Expr::Call { callee, args });
    let branches = tree.builder.add_branches(&[]);
    let data = tree.builder.add_match(MatchData {
        scrutinee,
        motive: Some((bound, motive)),
        branches,
    });
    let value = tree.expr(Expr::Match(data));
    let stmt = tree.def("x", value);
    snap("match_motive", &tree.print(&[stmt]));
}

/// `x = function walk(T: Type, 1 a: T, * b: T) -> T decreases m { a; };`
#[test]
fn a_function_with_every_part() {
    let mut tree = Tree::new();
    let self_name = tree.ident("walk");
    let word = tree.expr(Expr::Type);
    let first = tree.ident("T");
    let erased = Binder {
        mark: Mark::Erased,
        name: first,
        ty: word,
    };
    let owned_ty = tree.name("T");
    let second = tree.ident("a");
    let owned = Binder {
        mark: Mark::One,
        name: second,
        ty: owned_ty,
    };
    let copy_ty = tree.name("T");
    let third = tree.ident("b");
    let copyable = Binder {
        mark: Mark::Many,
        name: third,
        ty: copy_ty,
    };
    let binders = tree.builder.add_binders(&[erased, owned, copyable]);
    let result = tree.name("T");
    let measure = tree.name("m");
    let value = tree.name("a");
    let body = tree.body(value);
    let data = tree.builder.add_function(FunctionData {
        self_name: Some(self_name),
        binders,
        result,
        decreases: Some(measure),
        body: Some(body),
    });
    let value = tree.expr(Expr::Function(data));
    let stmt = tree.def("x", value);
    snap("function", &tree.print(&[stmt]));
}

/// `x = function (proof: P) -> Empty;`, a function type: no self name, no
/// measure and no body.
#[test]
fn a_function_without_a_body_is_a_type() {
    let mut tree = Tree::new();
    let ty = tree.name("P");
    let name = tree.ident("proof");
    let binder = Binder {
        mark: Mark::Erased,
        name,
        ty,
    };
    let binders = tree.builder.add_binders(&[binder]);
    let result = tree.name("Empty");
    let data = tree.builder.add_function(FunctionData {
        self_name: None,
        binders,
        result,
        decreases: None,
        body: None,
    });
    let value = tree.expr(Expr::Function(data));
    let stmt = tree.def("x", value);
    snap("function_type", &tree.print(&[stmt]));
}

/// `x = tuple out (* y: u64, eq: Eq);` and `y = tuple (1 heap: Heap);`
#[test]
fn a_tuple_type_with_and_without_a_self_name() {
    let mut tree = Tree::new();
    let self_name = tree.ident("out");
    let u64_ty = tree.name("u64");
    let y = tree.ident("y");
    let value = Binder {
        mark: Mark::Many,
        name: y,
        ty: u64_ty,
    };
    let eq_ty = tree.name("Eq");
    let eq = tree.ident("eq");
    let proof = Binder {
        mark: Mark::Erased,
        name: eq,
        ty: eq_ty,
    };
    let binders = tree.builder.add_binders(&[value, proof]);
    let data = tree.builder.add_tuple_type(TupleTypeData {
        self_name: Some(self_name),
        binders,
    });
    let value = tree.expr(Expr::TupleType(data));
    let first = tree.def("x", value);
    let heap_ty = tree.name("Heap");
    let heap = tree.ident("heap");
    let binder = Binder {
        mark: Mark::One,
        name: heap,
        ty: heap_ty,
    };
    let binders = tree.builder.add_binders(&[binder]);
    let data = tree.builder.add_tuple_type(TupleTypeData {
        self_name: None,
        binders,
    });
    let value = tree.expr(Expr::TupleType(data));
    let second = tree.def("y", value);
    snap("tuple_type", &tree.print(&[first, second]));
}

/// `x = type Eq(T: Type) { pub refl: Eq(T, left, left); };`
#[test]
fn a_type_with_parameters_and_a_constructor_that_says_its_result() {
    let mut tree = Tree::new();
    let self_name = tree.ident("Eq");
    let word = tree.expr(Expr::Type);
    let name = tree.ident("T");
    let binder = Binder {
        mark: Mark::Erased,
        name,
        ty: word,
    };
    let params = tree.builder.add_binders(&[binder]);
    let callee = tree.name("Eq");
    let first = tree.name("T");
    let second = tree.name("left");
    let third = tree.name("left");
    let args = tree.builder.add_args(&[
        Arg {
            name: None,
            value: first,
        },
        Arg {
            name: None,
            value: second,
        },
        Arg {
            name: None,
            value: third,
        },
    ]);
    let result = tree.expr(Expr::Call { callee, args });
    let refl = tree.ident("refl");
    let ctors = tree.builder.add_ctors(&[CtorDecl {
        is_pub: true,
        name: refl,
        fields: None,
        result: Some(result),
        span: Span::empty(0),
    }]);
    let data = tree.builder.add_type_def(TypeDefData {
        self_name: Some(self_name),
        params: Some(params),
        ctors,
    });
    let value = tree.expr(Expr::TypeDef(data));
    let stmt = tree.def("x", value);
    snap("type_def", &tree.print(&[stmt]));
}

/// `x = type Nat { zero; succ(* pred: Nat); };`, which has no parentheses
/// after its name, and a constructor with no field list at all.
#[test]
fn a_type_without_parameters() {
    let mut tree = Tree::new();
    let self_name = tree.ident("Nat");
    let zero = tree.ident("zero");
    let bare = CtorDecl {
        is_pub: false,
        name: zero,
        fields: None,
        result: None,
        span: Span::empty(0),
    };
    let ty = tree.name("Nat");
    let pred = tree.ident("pred");
    let binder = Binder {
        mark: Mark::Many,
        name: pred,
        ty,
    };
    let fields = tree.builder.add_binders(&[binder]);
    let succ = tree.ident("succ");
    let with_fields = CtorDecl {
        is_pub: false,
        name: succ,
        fields: Some(fields),
        result: None,
        span: Span::empty(0),
    };
    let ctors = tree.builder.add_ctors(&[bare, with_fields]);
    let data = tree.builder.add_type_def(TypeDefData {
        self_name: Some(self_name),
        params: None,
        ctors,
    });
    let value = tree.expr(Expr::TypeDef(data));
    let stmt = tree.def("x", value);
    snap("type_def_no_params", &tree.print(&[stmt]));
}

/// `x = type { unit(); };`, with no self name and a constructor whose field
/// list is written and empty.
#[test]
fn a_type_without_a_self_name() {
    let mut tree = Tree::new();
    let fields = tree.builder.add_binders(&[]);
    let unit = tree.ident("unit");
    let ctors = tree.builder.add_ctors(&[CtorDecl {
        is_pub: false,
        name: unit,
        fields: Some(fields),
        result: None,
        span: Span::empty(0),
    }]);
    let data = tree.builder.add_type_def(TypeDefData {
        self_name: None,
        params: None,
        ctors,
    });
    let value = tree.expr(Expr::TypeDef(data));
    let stmt = tree.def("x", value);
    snap("type_def_no_self", &tree.print(&[stmt]));
}

/// `x = loop search(vector, lower: u64 = 0, upper = count) -> R
///        decreases m { vector; };`
#[test]
fn a_loop_with_a_measure() {
    let mut tree = Tree::new();
    let name = tree.ident("search");
    let vector = tree.ident("vector");
    let kept = LoopState {
        name: vector,
        ty: None,
        init: None,
    };
    let u64_ty = tree.name("u64");
    let zero = tree.number("0");
    let lower = tree.ident("lower");
    let declared = LoopState {
        name: lower,
        ty: Some(u64_ty),
        init: Some(zero),
    };
    let count = tree.name("count");
    let upper = tree.ident("upper");
    let started = LoopState {
        name: upper,
        ty: None,
        init: Some(count),
    };
    let state = tree.builder.add_loop_states(&[kept, declared, started]);
    let result = tree.name("R");
    let measure = tree.name("m");
    let last = tree.name("vector");
    let body = tree.body(last);
    let data = tree.builder.add_loop(LoopData {
        name,
        state,
        result: Some(result),
        ends: Ends::Decreases(measure),
        body,
    });
    let value = tree.expr(Expr::Loop(data));
    let stmt = tree.def("x", value);
    snap("loop", &tree.print(&[stmt]));
}

/// `x = loop spin(world) unbounded { spin(world); };`
#[test]
fn a_loop_that_is_unbounded() {
    let mut tree = Tree::new();
    let name = tree.ident("spin");
    let world = tree.ident("world");
    let state = tree.builder.add_loop_states(&[LoopState {
        name: world,
        ty: None,
        init: None,
    }]);
    let callee = tree.name("spin");
    let argument = tree.name("world");
    let args = tree.builder.add_args(&[Arg {
        name: None,
        value: argument,
    }]);
    let call = tree.expr(Expr::Call { callee, args });
    let body = tree.body(call);
    let data = tree.builder.add_loop(LoopData {
        name,
        state,
        result: None,
        ends: Ends::Unbounded,
        body,
    });
    let value = tree.expr(Expr::Loop(data));
    let stmt = tree.def("x", value);
    snap("loop_unbounded", &tree.print(&[stmt]));
}

// ---- patterns --------------------------------------------------------------

/// `x = { _ = a; name = b; nil() = c; (one, two) = d; v.item.value = e; };`,
/// one binding for each kind of pattern.
#[test]
fn every_pattern_has_its_form() {
    let mut tree = Tree::new();
    let mut stmts = Vec::new();

    let ignored = tree.pat(Pat::Wildcard);
    let value = tree.name("a");
    stmts.push(tree.stmt(Stmt::Let {
        pat: ignored,
        ty: None,
        value,
        else_branches: None,
    }));

    let bound = tree.pat_name("name");
    let value = tree.name("b");
    stmts.push(tree.stmt(Stmt::Let {
        pat: bound,
        ty: None,
        value,
        else_branches: None,
    }));

    let no_fields = tree.builder.add_field_pats(&[]);
    let nil = tree.ident("nil");
    let empty_ctor = tree.pat(Pat::Ctor {
        name: nil,
        fields: no_fields,
    });
    let value = tree.name("c");
    stmts.push(tree.stmt(Stmt::Let {
        pat: empty_ctor,
        ty: None,
        value,
        else_branches: None,
    }));

    let one = tree.pat_name("one");
    let one = tree.field(one);
    let two = tree.pat_name("two");
    let two = tree.field(two);
    let fields = tree.builder.add_field_pats(&[one, two]);
    let tuple = tree.pat(Pat::Tuple { fields });
    let value = tree.name("d");
    stmts.push(tree.stmt(Stmt::Let {
        pat: tuple,
        ty: None,
        value,
        else_branches: None,
    }));

    let base = tree.ident("v");
    let item = tree.ident("item");
    let inner = tree.ident("value");
    let fields = tree.builder.add_idents(&[item, inner]);
    let path = tree.pat(Pat::Path { base, fields });
    let value = tree.name("e");
    stmts.push(tree.stmt(Stmt::Let {
        pat: path,
        ty: None,
        value,
        else_branches: None,
    }));

    let block = tree.block(&stmts);
    let stmt = tree.def("x", block);
    snap("patterns", &tree.print(&[stmt]));
}

/// `x = { ok((_, same, rest, tail: tail)) = popped; rest; };`, a constructor
/// pattern with a nested tuple and a field bound by name.
#[test]
fn a_pattern_nests_and_binds_a_field_by_name() {
    let mut tree = Tree::new();
    let ignored = tree.pat(Pat::Wildcard);
    let ignored = tree.field(ignored);
    let same = tree.pat_name("same");
    let same = tree.field(same);
    let rest = tree.pat_name("rest");
    let rest = tree.field(rest);
    let tail = tree.pat_name("tail");
    let by_name = tree.ident("tail");
    let named = FieldPat {
        name: Some(by_name),
        pat: tail,
    };
    let fields = tree.builder.add_field_pats(&[ignored, same, rest, named]);
    let tuple = tree.pat(Pat::Tuple { fields });
    let tuple = tree.field(tuple);
    let fields = tree.builder.add_field_pats(&[tuple]);
    let ok = tree.ident("ok");
    let pat = tree.pat(Pat::Ctor { name: ok, fields });
    let value = tree.name("popped");
    let binding = tree.stmt(Stmt::Let {
        pat,
        ty: None,
        value,
        else_branches: None,
    });
    let last = tree.name("rest");
    let last = tree.stmt(Stmt::Expr(last));
    let block = tree.block(&[binding, last]);
    let stmt = tree.def("x", block);
    snap("pattern_nested", &tree.print(&[stmt]));
}

// ---- the file --------------------------------------------------------------

/// A file with no statement prints nothing.
#[test]
fn an_empty_file_prints_nothing() {
    let tree = Tree::new();
    assert_eq!(tree.print(&[]), "");
}

/// The example of the header of `print.rs`:
/// `pub double = function (* x: u64) -> u64 { x + x; };`
#[test]
fn the_example_of_the_documentation() {
    let mut tree = Tree::new();
    let ty = tree.name("u64");
    let x = tree.ident("x");
    let binder = Binder {
        mark: Mark::Many,
        name: x,
        ty,
    };
    let binders = tree.builder.add_binders(&[binder]);
    let result = tree.name("u64");
    let lhs = tree.name("x");
    let rhs = tree.name("x");
    let sum = tree.expr(Expr::Binary {
        op: BinOp::Add,
        lhs,
        rhs,
    });
    let body = tree.body(sum);
    let data = tree.builder.add_function(FunctionData {
        self_name: None,
        binders,
        result,
        decreases: None,
        body: Some(body),
    });
    let value = tree.expr(Expr::Function(data));
    let name = tree.ident("double");
    let stmt = tree.stmt(Stmt::Def {
        is_pub: true,
        name,
        ty: None,
        value: Some(value),
    });
    snap("documentation", &tree.print(&[stmt]));
}
