//! Prints a tree as S-expressions, for `lus dump ast` and for the snapshots of
//! the test suite.
//!
//! The form, which the snapshots lock:
//!
//! - One node on each line, indented two spaces for each level.
//! - The head of a node is the name of its variant or of its struct in lower
//!   snake case: `def`, `let`, `call`, `function`, `type_def`, `field_pat`.
//!   An `Error` node of any kind is `(error)`.
//! - Children come in source order.
//! - An atom is a name as it is written, a number as its digits, a string as
//!   its literal, a mark (`0`, `1` or `*`), an operator, or one of the two
//!   words `(pub)` and `(unbounded)`. An atom is written on the head line of
//!   its node while no child has taken a line of its own, and on a line of its
//!   own after that. So the field of a path comes under its base.
//! - An optional part that is missing prints nothing. A part that has a label
//!   prints inside it whether it is optional or not: `(self NAME)`,
//!   `(type ...)`, `(result ...)`, `(decreases ...)`, `(body ...)`,
//!   `(else ...)`, `(motive NAME ...)`, `(names ...)`, `(params ...)`,
//!   `(fields ...)` and `(pub)`. A label is a level, so its content is on the
//!   next line.
//! - The module of an `import` prints as one atom with its dots:
//!   `(import std.vec)`.
//! - An argument of a call and an element of a tuple are the same node: `(arg
//!   ...)` by position, and `(arg NAME ...)` when the field is passed by name.
//! - Spans are not printed, so a snapshot does not change when a comment does.
//! - Every line ends with a newline, closing parentheses included. A file with
//!   no statement prints nothing.
//!
//! ```text
//! pub double = function (* x: u64) -> u64 {
//!     x + x;
//! };
//! ```
//!
//! prints as
//!
//! ```text
//! (def (pub) double
//!   (function
//!     (binder * x
//!       (type
//!         (name u64)))
//!     (result
//!       (name u64))
//!     (body
//!       (block
//!         (expr
//!           (binary +
//!             (name x)
//!             (name x)))))))
//! ```

use crate::ast::{
    Arg, Ast, BinOp, Binder, Branch, CtorDecl, Ends, Expr, ExprId, FieldPat, Ident, LoopState,
    Mark, Pat, PatId, Range, Stmt, StmtId,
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

    /// A labelled expression on its own line: `(label ...)`.
    fn labelled(&mut self, level: usize, label: &str, value: ExprId) {
        self.line(level);
        self.open(label);
        self.line(level + 1);
        self.expr(level + 1, value);
        self.close();
    }

    // ---- statements --------------------------------------------------------

    /// One statement.
    fn stmt(&mut self, level: usize, id: StmtId) {
        match *self.ast.stmt(id) {
            Stmt::Error => self.leaf("error"),
            Stmt::Import { module, names } => {
                self.open("import");
                let path = self.module_path(module);
                self.word(&path);
                if let Some(names) = names {
                    self.line(level + 1);
                    self.open("names");
                    for name in self.ast.idents(names) {
                        self.ident(*name);
                    }
                    self.close();
                }
                self.close();
            }
            Stmt::Def {
                is_pub,
                name,
                ty,
                value,
            } => {
                self.open("def");
                if is_pub {
                    self.word("(pub)");
                }
                self.ident(name);
                if let Some(ty) = ty {
                    self.labelled(level + 1, "type", ty);
                }
                if let Some(value) = value {
                    self.line(level + 1);
                    self.expr(level + 1, value);
                }
                self.close();
            }
            Stmt::Extern { is_pub, name, ty } => {
                self.declaration(level, "extern", is_pub, name, ty)
            }
            Stmt::Axiom { is_pub, name, ty } => self.declaration(level, "axiom", is_pub, name, ty),
            Stmt::Let {
                pat,
                ty,
                value,
                else_branches,
            } => {
                self.open("let");
                self.line(level + 1);
                self.pat(level + 1, pat);
                if let Some(ty) = ty {
                    self.labelled(level + 1, "type", ty);
                }
                self.line(level + 1);
                self.expr(level + 1, value);
                if let Some(branches) = else_branches {
                    self.line(level + 1);
                    self.open("else");
                    self.branches(level + 2, branches);
                    self.close();
                }
                self.close();
            }
            Stmt::Expr(value) => {
                self.open("expr");
                self.line(level + 1);
                self.expr(level + 1, value);
                self.close();
            }
        }
    }

    /// An `extern` or an `axiom`: both are a name with a declared type.
    fn declaration(&mut self, level: usize, head: &str, is_pub: bool, name: Ident, ty: ExprId) {
        self.open(head);
        if is_pub {
            self.word("(pub)");
        }
        self.ident(name);
        self.labelled(level + 1, "type", ty);
        self.close();
    }

    /// The module of an import, with its dots.
    fn module_path(&self, module: Range<Ident>) -> String {
        let mut path = String::new();
        for (index, part) in self.ast.idents(module).iter().enumerate() {
            if index > 0 {
                path.push('.');
            }
            path.push_str(self.sym(part.sym));
        }
        path
    }

    // ---- expressions -------------------------------------------------------

    /// One expression.
    fn expr(&mut self, level: usize, id: ExprId) {
        match *self.ast.expr(id) {
            Expr::Error => self.leaf("error"),
            Expr::Type => self.leaf("type"),
            Expr::Hole => self.leaf("hole"),
            Expr::Name(name) => {
                self.open("name");
                self.ident(name);
                self.close();
            }
            Expr::Number(digits) => {
                self.open("number");
                let digits = self.sym(digits);
                self.word(digits);
                self.close();
            }
            Expr::Str(span) => {
                self.open("str");
                let literal = self.text.get(span.range()).unwrap_or("");
                self.word(literal);
                self.close();
            }
            Expr::Path { base, field } => {
                self.open("path");
                self.line(level + 1);
                self.expr(level + 1, base);
                self.line(level + 1);
                let field = self.sym(field.sym);
                self.out.push_str(field);
                self.close();
            }
            Expr::Call { callee, args } => {
                self.open("call");
                self.line(level + 1);
                self.expr(level + 1, callee);
                for arg in self.ast.args(args) {
                    self.line(level + 1);
                    self.arg(level + 1, *arg);
                }
                self.close();
            }
            Expr::Tuple { elems } => {
                self.open("tuple");
                for elem in self.ast.args(elems) {
                    self.line(level + 1);
                    self.arg(level + 1, *elem);
                }
                self.close();
            }
            Expr::Binary { op, lhs, rhs } => {
                self.open("binary");
                self.word(operator(op));
                self.line(level + 1);
                self.expr(level + 1, lhs);
                self.line(level + 1);
                self.expr(level + 1, rhs);
                self.close();
            }
            Expr::Block { stmts } => {
                self.open("block");
                for &stmt in self.ast.stmt_list(stmts) {
                    self.line(level + 1);
                    self.stmt(level + 1, stmt);
                }
                self.close();
            }
            Expr::Lambda { params, body } => {
                self.open("lambda");
                for param in self.ast.field_pats(params) {
                    self.line(level + 1);
                    self.field_pat(level + 1, *param);
                }
                self.labelled(level + 1, "body", body);
                self.close();
            }
            Expr::Match(id) => {
                let Some(data) = self.ast.match_data(id) else {
                    self.leaf("error");
                    return;
                };
                let data = *data;
                self.open("match");
                self.line(level + 1);
                self.expr(level + 1, data.scrutinee);
                if let Some((name, motive)) = data.motive {
                    self.line(level + 1);
                    self.open("motive");
                    self.ident(name);
                    self.line(level + 2);
                    self.expr(level + 2, motive);
                    self.close();
                }
                self.branches(level + 1, data.branches);
                self.close();
            }
            Expr::Function(id) => {
                let Some(data) = self.ast.function(id) else {
                    self.leaf("error");
                    return;
                };
                let data = *data;
                self.open("function");
                if let Some(name) = data.self_name {
                    self.self_name(level + 1, name);
                }
                self.binders(level + 1, data.binders);
                self.labelled(level + 1, "result", data.result);
                if let Some(measure) = data.decreases {
                    self.labelled(level + 1, "decreases", measure);
                }
                if let Some(body) = data.body {
                    self.labelled(level + 1, "body", body);
                }
                self.close();
            }
            Expr::TupleType(id) => {
                let Some(data) = self.ast.tuple_type(id) else {
                    self.leaf("error");
                    return;
                };
                let data = *data;
                self.open("tuple_type");
                if let Some(name) = data.self_name {
                    self.self_name(level + 1, name);
                }
                self.binders(level + 1, data.binders);
                self.close();
            }
            Expr::TypeDef(id) => {
                let Some(data) = self.ast.type_def(id) else {
                    self.leaf("error");
                    return;
                };
                let data = *data;
                self.open("type_def");
                if let Some(name) = data.self_name {
                    self.self_name(level + 1, name);
                }
                if let Some(params) = data.params {
                    self.line(level + 1);
                    self.open("params");
                    self.binders(level + 2, params);
                    self.close();
                }
                for ctor in self.ast.ctors(data.ctors) {
                    self.line(level + 1);
                    self.ctor(level + 1, *ctor);
                }
                self.close();
            }
            Expr::Loop(id) => {
                let Some(data) = self.ast.loop_data(id) else {
                    self.leaf("error");
                    return;
                };
                let data = *data;
                self.open("loop");
                self.ident(data.name);
                for state in self.ast.loop_states(data.state) {
                    self.line(level + 1);
                    self.loop_state(level + 1, *state);
                }
                if let Some(result) = data.result {
                    self.labelled(level + 1, "result", result);
                }
                match data.ends {
                    Ends::Decreases(measure) => self.labelled(level + 1, "decreases", measure),
                    Ends::Unbounded => {
                        self.line(level + 1);
                        self.out.push_str("(unbounded)");
                    }
                }
                self.labelled(level + 1, "body", data.body);
                self.close();
            }
        }
    }

    /// The self name of a function, a tuple type or a `type`.
    fn self_name(&mut self, level: usize, name: Ident) {
        self.line(level);
        self.open("self");
        self.ident(name);
        self.close();
    }

    /// One argument of a call, or one element of a tuple.
    fn arg(&mut self, level: usize, arg: Arg) {
        self.open("arg");
        if let Some(name) = arg.name {
            self.ident(name);
        }
        self.line(level + 1);
        self.expr(level + 1, arg.value);
        self.close();
    }

    /// Every binder of one list, each on its own line.
    fn binders(&mut self, level: usize, binders: Range<Binder>) {
        for binder in self.ast.binders(binders) {
            self.line(level);
            self.binder(level, *binder);
        }
    }

    /// One binder: its mark, its name and its type.
    fn binder(&mut self, level: usize, binder: Binder) {
        self.open("binder");
        self.word(mark(binder.mark));
        self.ident(binder.name);
        self.labelled(level + 1, "type", binder.ty);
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
        self.line(level + 1);
        self.expr(level + 1, branch.body);
        self.close();
    }

    /// One field of a pattern, or one parameter of a lambda.
    fn field_pat(&mut self, level: usize, field: FieldPat) {
        self.open("field_pat");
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
            self.word("(pub)");
        }
        self.ident(ctor.name);
        if let Some(fields) = ctor.fields {
            self.line(level + 1);
            self.open("fields");
            self.binders(level + 2, fields);
            self.close();
        }
        if let Some(result) = ctor.result {
            self.labelled(level + 1, "result", result);
        }
        self.close();
    }

    /// One state variable of a loop.
    fn loop_state(&mut self, level: usize, state: LoopState) {
        self.open("loop_state");
        self.ident(state.name);
        if let Some(ty) = state.ty {
            self.labelled(level + 1, "type", ty);
        }
        if let Some(init) = state.init {
            self.line(level + 1);
            self.expr(level + 1, init);
        }
        self.close();
    }

    // ---- patterns ----------------------------------------------------------

    /// One pattern.
    fn pat(&mut self, level: usize, id: PatId) {
        match *self.ast.pat(id) {
            Pat::Error => self.leaf("error"),
            Pat::Wildcard => self.leaf("wildcard"),
            Pat::Name(name) => {
                self.open("name");
                self.ident(name);
                self.close();
            }
            Pat::Ctor { name, fields } => {
                self.open("ctor");
                self.ident(name);
                for field in self.ast.field_pats(fields) {
                    self.line(level + 1);
                    self.field_pat(level + 1, *field);
                }
                self.close();
            }
            Pat::Tuple { fields } => {
                self.open("tuple");
                for field in self.ast.field_pats(fields) {
                    self.line(level + 1);
                    self.field_pat(level + 1, *field);
                }
                self.close();
            }
            Pat::Path { base, fields } => {
                self.open("path");
                self.ident(base);
                for field in self.ast.idents(fields) {
                    self.ident(*field);
                }
                self.close();
            }
        }
    }
}

/// How a mark is written.
fn mark(mark: Mark) -> &'static str {
    match mark {
        Mark::Erased => "0",
        Mark::One => "1",
        Mark::Many => "*",
    }
}

/// How an operator is written.
fn operator(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Div => "/",
        BinOp::Lt => "<",
        BinOp::EqEq => "==",
    }
}
