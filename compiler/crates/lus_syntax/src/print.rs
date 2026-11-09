//! Prints a tree as S-expressions, for `lus dump ast` and for the snapshots of
//! the test suite.
//!
//! The form, which the snapshots lock:
//!
//! - One node on each line, indented two spaces for each level.
//! - The head of a node is the name of its variant or of its struct in lower
//!   snake case: `def`, `let`, `call`, `function`, `type_def`, `field_pat`.
//!   An `Error` node of any kind is `(error)`. Some heads are the words of
//!   the language instead: a mark is `(mark ghost ...)`, `constant e` is `(constant
//!   ...)`, a constructor `(ctor Name ...)`, and `self` and `Self` are
//!   `(self_fn)` and `(self_type)`. The step `.dereference` is `(dereference ...)`, the
//!   step `.pointer` is `(address_of ...)` and a write is `(write target
//!   value)`.
//! - Children come in source order.
//! - An atom is a name as it is written, a number as its digits, a string as
//!   its literal with its `-` when it is negative, a mark (`ghost`,
//!   `linear`, `tracked` or `free`), an operator, or one of the two
//!   words `(public)` and `(unbounded)`. An atom is written on the head line of
//!   its node while no child has taken a line of its own, and on a line of its
//!   own after that. So the field of a path comes under its base.
//! - An optional part that is missing prints nothing, and so does a list
//!   that is empty. A part that has a label prints inside it: `(label NAME)`,
//!   `(type ...)`, `(default ...)`, `(result ...)`, `(body ...)`,
//!   `(tail ...)`, `(else ...)`, `(params ...)`, `(fields ...)`
//!   and `(public)`. A label is a level, so its content is on the next line.
//! - A bare entry of the tuple type of a result is `(given NAME)`, where a
//!   binder would be.
//! - The attributes of a statement of the top level come first among its
//!   children, one `(attr NAME ...)` each, with its arguments as children.
//! - A constructor pattern written with parentheses prints `(fields ...)`
//!   even when they are empty, so that `.Yes()` is told from `.Yes`.
//! - An argument of a call and an element of a tuple are the same node: `(arg
//!   ...)` by position, and `(arg NAME ...)` when the entry is given by name.
//! - Spans are not printed, so a snapshot does not change when a comment does.
//! - Every line ends with a newline, closing parentheses included. A file with
//!   no statement prints nothing.
//!
//! ```text
//! public double = function (x: free u64) -> free u64 { x + x };
//! ```
//!
//! prints as
//!
//! ```text
//! (def (public) double
//!   (function
//!     (binder x
//!       (type
//!         (mark free
//!           (name u64))))
//!     (result
//!       (mark free
//!         (name u64)))
//!     (body
//!       (block
//!         (tail
//!           (binary +
//!             (name x)
//!             (name x)))))))
//! ```

use crate::ast::{
    Arg, Ast, BinOp, Binder, Branch, CtorDecl, Expr, ExprId, FieldPat, Ident, LoopState, Mark, Pat,
    PatId, Range, Stmt, StmtId,
};
use crate::intern::{Interner, Symbol};

/// The tree as S-expressions. `text` is the source the tree was parsed from,
/// which is where a string literal is read.
pub fn print_ast(ast: &Ast, text: &str, interner: &Interner) -> String {
    let mut printer = Printer {
        ast,
        text,
        interner,
        out: String::new(),
    };
    for &id in ast.stmt_list(ast.top) {
        printer.stmt(0, id);
        printer.out.push('\n');
    }
    printer.out
}

/// Writes one tree into a string. Each method is given the level of the node
/// it prints, and starts writing where the cursor already is.
struct Printer<'a> {
    ast: &'a Ast,
    text: &'a str,
    interner: &'a Interner,
    out: String,
}

impl<'a> Printer<'a> {
    /// The text of a symbol. It borrows the interner and not the printer, so a
    /// name can be written while the output grows.
    fn sym(&self, sym: Symbol) -> &'a str {
        self.interner.get(sym)
    }

    /// Opens a node.
    fn open(&mut self, head: &str) {
        self.out.push('(');
        self.out.push_str(head);
    }

    /// Closes a node.
    fn close(&mut self) {
        self.out.push(')');
    }

    /// A node with nothing in it.
    fn leaf(&mut self, head: &str) {
        self.open(head);
        self.close();
    }

    /// An atom on the line that is being written.
    fn word(&mut self, text: &str) {
        self.out.push(' ');
        self.out.push_str(text);
    }

    /// Starts the line of a child at `level`.
    fn line(&mut self, level: usize) {
        self.out.push('\n');
        for _ in 0..level {
            self.out.push_str("  ");
        }
    }

    /// A name on the line that is being written.
    fn ident(&mut self, ident: Ident) {
        let text = self.sym(ident.sym);
        self.word(text);
    }

    /// A node whose head is followed by one name: `(name x)`.
    fn named(&mut self, head: &str, name: Ident) {
        self.open(head);
        self.ident(name);
        self.close();
    }

    /// An expression on a line of its own at `level`.
    fn child(&mut self, level: usize, value: ExprId) {
        self.line(level);
        self.expr(level, value);
    }

    /// A labelled expression on its own line: `(label ...)`.
    fn labelled(&mut self, level: usize, label: &str, value: ExprId) {
        self.line(level);
        self.open(label);
        self.child(level + 1, value);
        self.close();
    }

    /// A labelled expression when there is one.
    fn labelled_opt(&mut self, level: usize, label: &str, value: Option<ExprId>) {
        if let Some(value) = value {
            self.labelled(level, label, value);
        }
    }

    /// The label of a function, a `type` or a loop, on its own line.
    fn label(&mut self, level: usize, label: Option<Ident>) {
        if let Some(name) = label {
            self.line(level);
            self.named("label", name);
        }
    }

    /// A node that holds one expression and nothing else: `(pointer ...)`.
    fn wrap(&mut self, level: usize, head: &str, inner: ExprId) {
        self.open(head);
        self.child(level + 1, inner);
        self.close();
    }

    // ---- statements --------------------------------------------------------

    /// One statement.
    fn stmt(&mut self, level: usize, id: StmtId) {
        match *self.ast.stmt(id) {
            Stmt::Error => self.leaf("error"),
            Stmt::Def {
                is_pub,
                name,
                ty,
                value,
            } => {
                self.open("def");
                if is_pub {
                    self.word("(public)");
                }
                self.ident(name);
                self.attributes(level + 1, id);
                self.labelled_opt(level + 1, "type", ty);
                if let Some(value) = value {
                    self.child(level + 1, value);
                }
                self.close();
            }
            Stmt::Extern {
                is_pub,
                name,
                ty,
                symbol,
            } => {
                self.open("external");
                if is_pub {
                    self.word("(public)");
                }
                self.ident(name);
                self.attributes(level + 1, id);
                self.labelled(level + 1, "type", ty);
                if let Some(symbol) = symbol {
                    self.line(level + 1);
                    self.out.push_str("(symbol");
                    self.ident(symbol);
                    self.out.push(')');
                }
                self.close();
            }
            Stmt::Let {
                pat,
                ty,
                value,
                exits,
            } => {
                self.open("let");
                self.attributes(level + 1, id);
                self.line(level + 1);
                self.pat(level + 1, pat);
                self.labelled_opt(level + 1, "type", ty);
                self.child(level + 1, value);
                if let Some(branches) = exits {
                    self.line(level + 1);
                    self.open("else");
                    self.branches(level + 2, branches);
                    self.close();
                }
                self.close();
            }
            Stmt::Write { target, value } => {
                self.open("write");
                self.child(level + 1, target);
                self.child(level + 1, value);
                self.close();
            }
            Stmt::Expr(value) => self.wrap(level, "expr", value),
        }
    }

    /// The attributes written before a statement, each on its own line.
    fn attributes(&mut self, level: usize, id: StmtId) {
        for attr in self.ast.attributes(id) {
            self.line(level);
            self.open("attr");
            self.ident(attr.name);
            for &arg in self.ast.expr_list(attr.args) {
                self.child(level + 1, arg);
            }
            self.close();
        }
    }

    // ---- expressions -------------------------------------------------------

    /// One expression.
    fn expr(&mut self, level: usize, id: ExprId) {
        match *self.ast.expr(id) {
            Expr::Error => self.leaf("error"),
            Expr::Type => self.leaf("type"),
            Expr::SelfFn => self.leaf("self_fn"),
            Expr::SelfType => self.leaf("self_type"),
            Expr::Hole => self.leaf("hole"),
            Expr::Name(name) => self.named("name", name),
            Expr::Ctor(name) => self.named("ctor", name),
            Expr::Number(digits) => {
                self.open("number");
                let digits = self.sym(digits);
                self.word(digits);
                self.close();
            }
            Expr::Negative(digits) => {
                self.open("number");
                let digits = self.sym(digits);
                self.out.push_str(" -");
                self.out.push_str(digits);
                self.close();
            }
            Expr::Str(span) => {
                self.open("str");
                let literal = self.text.get(span.range()).unwrap_or("");
                self.word(literal);
                self.close();
            }
            Expr::Marked { mark: kind, inner } => {
                self.open("mark");
                self.word(mark(kind));
                self.child(level + 1, inner);
                self.close();
            }
            Expr::Const(inner) => self.wrap(level, "constant", inner),
            Expr::Deref(inner) => self.wrap(level, "dereference", inner),
            Expr::AddressOf(inner) => self.wrap(level, "address_of", inner),
            Expr::Async(inner) => self.wrap(level, "async", inner),
            Expr::Await(inner) => self.wrap(level, "await", inner),
            Expr::InFrame(inner) => self.wrap(level, "in_frame", inner),
            Expr::Machine { part, .. } => {
                self.open("machine");
                self.word(&part.suffix());
                self.close();
            }
            Expr::Core(number) => {
                self.open("core");
                self.word(&number.to_string());
                self.close();
            }
            // Its binder prints it with the name. Anywhere else no parse
            // makes one.
            Expr::Given => self.leaf("given"),
            Expr::Path { base, field } => {
                self.open("path");
                self.child(level + 1, base);
                self.line(level + 1);
                let field = self.sym(field.sym);
                self.out.push_str(field);
                self.close();
            }
            Expr::Index { base, index } => {
                self.open("index");
                self.child(level + 1, base);
                self.child(level + 1, index);
                self.close();
            }
            Expr::Call { head, args } => {
                self.open("call");
                self.child(level + 1, head);
                self.args(level + 1, args);
                self.close();
            }
            Expr::Binary { op, lhs, rhs } => {
                self.open("binary");
                self.word(operator(op));
                self.child(level + 1, lhs);
                self.child(level + 1, rhs);
                self.close();
            }
            Expr::TupleType(binders) => {
                self.open("tuple_type");
                self.binders(level + 1, binders);
                self.close();
            }
            Expr::Tuple(elems) => {
                self.open("tuple");
                self.args(level + 1, elems);
                self.close();
            }
            Expr::List(elems) => {
                self.open("list");
                for &elem in self.ast.expr_list(elems) {
                    self.child(level + 1, elem);
                }
                self.close();
            }
            Expr::Repeat { value, count } => {
                self.open("repeat");
                self.child(level + 1, value);
                self.child(level + 1, count);
                self.close();
            }
            Expr::Block { stmts, tail } => {
                self.open("block");
                for &stmt in self.ast.stmt_list(stmts) {
                    self.line(level + 1);
                    self.stmt(level + 1, stmt);
                }
                self.labelled_opt(level + 1, "tail", tail);
                self.close();
            }
            Expr::TypeDef(id) => {
                let Some(data) = self.ast.type_def(id) else {
                    self.leaf("error");
                    return;
                };
                let data = *data;
                self.open("type_def");
                self.label(level + 1, data.label);
                if !data.params.is_empty() {
                    self.line(level + 1);
                    self.open("params");
                    self.binders(level + 2, data.params);
                    self.close();
                }
                for ctor in self.ast.ctors(data.ctors) {
                    self.line(level + 1);
                    self.ctor(level + 1, *ctor);
                }
                self.close();
            }
            Expr::Function(id) => {
                let Some(data) = self.ast.function(id) else {
                    self.leaf("error");
                    return;
                };
                let data = *data;
                self.open("function");
                self.label(level + 1, data.label);
                self.binders(level + 1, data.params);
                if let Some(fixed) = data.variadic {
                    self.line(level + 1);
                    self.out.push_str(&format!("(variadic after {fixed})"));
                }
                self.labelled_opt(level + 1, "result", data.result);
                self.labelled_opt(level + 1, "body", data.body);
                self.close();
            }
            Expr::Lambda { params, body } => {
                self.open("lambda");
                self.field_pats(level + 1, params);
                self.labelled(level + 1, "body", body);
                self.close();
            }
            Expr::Match {
                scrutinee,
                branches,
            } => {
                self.open("match");
                self.child(level + 1, scrutinee);
                self.branches(level + 1, branches);
                self.close();
            }
            Expr::Loop(id) => {
                let Some(data) = self.ast.loop_data(id) else {
                    self.leaf("error");
                    return;
                };
                let data = *data;
                self.open("loop");
                self.label(level + 1, data.label);
                for state in self.ast.loop_states(data.states) {
                    self.line(level + 1);
                    self.loop_state(level + 1, *state);
                }
                if data.unbounded {
                    self.line(level + 1);
                    self.out.push_str("(unbounded)");
                }
                self.labelled(level + 1, "body", data.body);
                self.close();
            }
        }
    }

    /// Every argument of one list, each on its own line.
    fn args(&mut self, level: usize, args: Range<Arg>) {
        for arg in self.ast.args(args) {
            self.line(level);
            self.arg(level, *arg);
        }
    }

    /// One argument of a call, or one element of a tuple.
    fn arg(&mut self, level: usize, arg: Arg) {
        self.open("arg");
        if let Some(name) = arg.name {
            self.ident(name);
        }
        self.child(level + 1, arg.value);
        self.close();
    }

    /// Every binder of one list, each on its own line.
    fn binders(&mut self, level: usize, binders: Range<Binder>) {
        for binder in self.ast.binders(binders) {
            self.line(level);
            self.binder(level, *binder);
        }
    }

    /// One binder: its name, its type and its default. A bare entry of a
    /// result has its name only.
    fn binder(&mut self, level: usize, binder: Binder) {
        if matches!(self.ast.expr(binder.ty), Expr::Given) {
            self.named("given", binder.name);
            return;
        }
        self.open("binder");
        self.ident(binder.name);
        self.labelled(level + 1, "type", binder.ty);
        self.labelled_opt(level + 1, "default", binder.default);
        self.close();
    }

    /// Every branch of one list, each on its own line.
    fn branches(&mut self, level: usize, branches: Range<Branch>) {
        for branch in self.ast.branches(branches) {
            self.line(level);
            self.branch(level, *branch);
        }
    }

    /// One branch: its pattern and its body.
    fn branch(&mut self, level: usize, branch: Branch) {
        self.open("branch");
        self.line(level + 1);
        self.pat(level + 1, branch.pat);
        self.child(level + 1, branch.body);
        self.close();
    }

    /// Every field of one pattern, or every parameter of one lambda, each on
    /// its own line.
    fn field_pats(&mut self, level: usize, fields: Range<FieldPat>) {
        for field in self.ast.field_pats(fields) {
            self.line(level);
            self.field_pat(level, *field);
        }
    }

    /// One field of a pattern, or one parameter of a lambda.
    fn field_pat(&mut self, level: usize, field: FieldPat) {
        self.open("field_pat");
        if field.is_pub {
            self.word("(public)");
        }
        if let Some(name) = field.name {
            self.ident(name);
        }
        self.line(level + 1);
        self.pat(level + 1, field.pat);
        self.close();
    }

    /// One constructor of a `type` body.
    fn ctor(&mut self, level: usize, ctor: CtorDecl) {
        self.open("ctor_decl");
        if ctor.is_pub {
            self.word("(public)");
        }
        self.ident(ctor.name);
        if !ctor.fields.is_empty() {
            self.line(level + 1);
            self.open("fields");
            self.binders(level + 2, ctor.fields);
            self.close();
        }
        self.labelled_opt(level + 1, "type", ctor.ty);
        self.close();
    }

    /// One state of a loop.
    fn loop_state(&mut self, level: usize, state: LoopState) {
        self.open("loop_state");
        self.ident(state.name);
        self.labelled_opt(level + 1, "type", state.ty);
        if let Some(start) = state.start {
            self.child(level + 1, start);
        }
        self.close();
    }

    // ---- patterns ----------------------------------------------------------

    /// One pattern.
    fn pat(&mut self, level: usize, id: PatId) {
        match *self.ast.pat(id) {
            Pat::Error => self.leaf("error"),
            Pat::Wildcard => self.leaf("wildcard"),
            Pat::Name(name) => self.named("name", name),
            Pat::Ctor {
                name,
                fields,
                parens,
            } => {
                self.open("ctor");
                self.ident(name);
                if parens {
                    self.line(level + 1);
                    self.open("fields");
                    self.field_pats(level + 2, fields);
                    self.close();
                }
                self.close();
            }
            Pat::Tuple(fields) => {
                self.open("tuple");
                self.field_pats(level + 1, fields);
                self.close();
            }
            Pat::Or { left, right } => {
                self.open("or");
                self.line(level + 1);
                self.pat(level + 1, left);
                self.line(level + 1);
                self.pat(level + 1, right);
                self.close();
            }
            Pat::As { pat, name } => {
                self.open("as");
                self.ident(name);
                self.line(level + 1);
                self.pat(level + 1, pat);
                self.close();
            }
        }
    }
}

/// How a mark is written.
fn mark(mark: Mark) -> &'static str {
    match mark {
        Mark::Zero => "ghost",
        Mark::One => "linear",
        Mark::Tracked => "tracked",
        Mark::Many => "free",
        Mark::Prop => "proposition",
    }
}

/// How an operator is written.
fn operator(op: BinOp) -> &'static str {
    op.written()
}

#[cfg(test)]
mod tests {
    use lus_diag::span::{FileId, Span};

    use super::*;
    use crate::ast::{AstBuilder, FunctionData, PatId, StmtId};

    /// A builder, its interner and the source the string literals are read
    /// from.
    struct Tree {
        builder: AstBuilder,
        interner: Interner,
        text: String,
    }

    impl Tree {
        fn new() -> Self {
            Tree {
                builder: AstBuilder::new(FileId::new(0)),
                interner: Interner::new(),
                text: String::new(),
            }
        }

        /// A name. The printer does not read spans, so every node gets the
        /// same.
        fn ident(&mut self, text: &str) -> Ident {
            Ident::new(self.interner.intern(text), Span::empty(0))
        }

        fn expr(&mut self, expr: Expr) -> ExprId {
            self.builder.add_expr(expr, Span::empty(0))
        }

        fn pat(&mut self, pat: Pat) -> PatId {
            self.builder.add_pat(pat, Span::empty(0))
        }

        fn stmt(&mut self, stmt: Stmt) -> StmtId {
            self.builder.add_stmt(stmt, Span::empty(0))
        }

        fn name(&mut self, text: &str) -> ExprId {
            let ident = self.ident(text);
            self.expr(Expr::Name(ident))
        }

        fn number(&mut self, digits: &str) -> ExprId {
            let digits = self.interner.intern(digits);
            self.expr(Expr::Number(digits))
        }

        fn binder(&mut self, name: &str, ty: ExprId, default: Option<ExprId>) -> Binder {
            let name = self.ident(name);
            Binder { name, ty, default }
        }

        /// A block with no statement and this tail, as a body is.
        fn body(&mut self, tail: ExprId) -> ExprId {
            let stmts = self.builder.add_stmt_list(&[]);
            self.expr(Expr::Block {
                stmts,
                tail: Some(tail),
            })
        }

        /// `name = value;` at the top level.
        fn def(&mut self, name: &str, value: ExprId) -> StmtId {
            let name = self.ident(name);
            self.stmt(Stmt::Def {
                is_pub: false,
                name,
                ty: None,
                value: Some(value),
            })
        }

        /// The printed file of these statements.
        fn print(mut self, stmts: &[StmtId]) -> String {
            let top = self.builder.add_stmt_list(stmts);
            let ast = self.builder.finish(top);
            print_ast(&ast, &self.text, &self.interner)
        }

        /// The printed file of one definition `x = value;`.
        fn print_value(mut self, value: ExprId) -> String {
            let def = self.def("x", value);
            self.print(&[def])
        }
    }

    #[test]
    fn the_example_of_the_module_comment() {
        // public double = function (x: free u64) -> free u64 { x + x };
        let mut t = Tree::new();
        let u64_param = t.name("u64");
        let param_ty = t.expr(Expr::Marked {
            mark: Mark::Many,
            inner: u64_param,
        });
        let x = t.binder("x", param_ty, None);
        let params = t.builder.add_binders(&[x]);
        let u64_result = t.name("u64");
        let result = t.expr(Expr::Marked {
            mark: Mark::Many,
            inner: u64_result,
        });
        let lhs = t.name("x");
        let rhs = t.name("x");
        let sum = t.expr(Expr::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        });
        let body = t.body(sum);
        let data = t.builder.add_function(FunctionData {
            label: None,
            params,
            variadic: None,
            result: Some(result),
            body: Some(body),
        });
        let function = t.expr(Expr::Function(data));
        let name = t.ident("double");
        let def = t.stmt(Stmt::Def {
            is_pub: true,
            name,
            ty: None,
            value: Some(function),
        });
        assert_eq!(
            t.print(&[def]),
            "\
(def (public) double
  (function
    (binder x
      (type
        (mark free
          (name u64))))
    (result
      (mark free
        (name u64)))
    (body
      (block
        (tail
          (binary +
            (name x)
            (name x)))))))
"
        );
    }

    #[test]
    fn the_leaves() {
        let mut t = Tree::new();
        t.text = "\"hi\"".to_string();
        let error = t.expr(Expr::Error);
        let ty = t.expr(Expr::Type);
        let self_fn = t.expr(Expr::SelfFn);
        let self_type = t.expr(Expr::SelfType);
        let hole = t.expr(Expr::Hole);
        let number = t.number("007");
        let string = t.expr(Expr::Str(Span::new(0, 4)));
        let some = t.ident("Some");
        let ctor = t.expr(Expr::Ctor(some));
        let elems = t
            .builder
            .add_expr_list(&[error, ty, self_fn, self_type, hole, number, string, ctor]);
        let list = t.expr(Expr::List(elems));
        assert_eq!(
            t.print_value(list),
            "\
(def x
  (list
    (error)
    (type)
    (self_fn)
    (self_type)
    (hole)
    (number 007)
    (str \"hi\")
    (ctor Some)))
"
        );
    }

    #[test]
    fn a_constructor_pattern_with_empty_parentheses_is_told_apart() {
        let mut t = Tree::new();
        let yes = t.ident("Yes");
        let empty = t.builder.add_field_pats(&[]);
        let with = t.pat(Pat::Ctor {
            name: yes,
            fields: empty,
            parens: true,
        });
        let without = t.pat(Pat::Ctor {
            name: yes,
            fields: empty,
            parens: false,
        });
        let error = t.pat(Pat::Error);
        let fields = t.builder.add_field_pats(&[
            FieldPat {
                is_pub: false,
                name: None,
                pat: with,
            },
            FieldPat {
                is_pub: false,
                name: None,
                pat: without,
            },
            FieldPat {
                is_pub: false,
                name: None,
                pat: error,
            },
        ]);
        let pat = t.pat(Pat::Tuple(fields));
        let value = t.expr(Expr::Hole);
        let bind = t.stmt(Stmt::Let {
            pat,
            ty: None,
            value,
            exits: None,
        });
        assert_eq!(
            t.print(&[bind]),
            "\
(let
  (tuple
    (field_pat
      (ctor Yes
        (fields)))
    (field_pat
      (ctor Yes))
    (field_pat
      (error)))
  (hole))
"
        );
    }

    #[test]
    fn a_node_of_another_tree_prints_as_an_error() {
        let mut other = AstBuilder::new(FileId::new(1));
        let params = other.add_binders(&[]);
        let function = other.add_function(FunctionData {
            label: None,
            params,
            variadic: None,
            result: None,
            body: None,
        });
        let mut t = Tree::new();
        let missing = t.expr(Expr::Function(function));
        assert_eq!(t.print_value(missing), "(def x\n  (error))\n");
    }
}
