//! The abstract syntax tree, and the builder that is the only way to make one.
//!
//! The tree is flat. Nodes live in vectors and refer to each other by an
//! identifier, which is a `NonZeroU32` newtype, so that an `Option` of one is
//! four bytes. The index into the vector is the number minus one. A list of
//! children is a `Range` into a side vector, so a node stays small and a whole
//! tree is a handful of allocations.

use std::marker::PhantomData;
use std::num::NonZeroU32;

use lus_diag::span::{FileId, Span};

use crate::intern::Symbol;

/// Defines one identifier type for each name it is given. Each one is a
/// `NonZeroU32` newtype whose number is the index into its vector plus one.
macro_rules! define_id {
    ($($name:ident),+ $(,)?) => {
        $(
            #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
            pub struct $name(NonZeroU32);

            impl $name {
                /// The id of the node that sits at `index` in its vector. A
                /// tree that does not fit in a `u32` gives an id that every
                /// getter reads as a missing node.
                fn from_index(index: usize) -> Self {
                    let number = u32::try_from(index.saturating_add(1)).unwrap_or(u32::MAX);
                    $name(NonZeroU32::new(number).unwrap_or(NonZeroU32::MAX))
                }

                /// The index of the node in its vector, which is its number
                /// minus one.
                pub fn index(self) -> usize {
                    self.0.get() as usize - 1
                }
            }
        )+
    };
}

define_id!(
    ExprId,
    PatId,
    StmtId,
    MatchId,
    FunctionId,
    TupleTypeId,
    TypeDefId,
    LoopId
);

/// A run of neighbours in one of the side vectors of the tree. `T` says which
/// vector, and only an [`AstBuilder`] can make one.
pub struct Range<T> {
    /// The index of the first child in its side vector.
    pub start: u32,
    /// How many children the range holds.
    pub len: u32,
    _t: PhantomData<T>,
}

impl<T> Range<T> {
    /// The range that holds no child.
    pub const EMPTY: Self = Range {
        start: 0,
        len: 0,
        _t: PhantomData,
    };

    /// The range of `len` children that starts at `start`.
    fn new(start: u32, len: u32) -> Self {
        Range {
            start,
            len,
            _t: PhantomData,
        }
    }

    /// True when the range holds no child.
    pub fn is_empty(self) -> bool {
        self.len == 0
    }
}

// `Range` carries `T` as a marker only, so it is `Copy` and comparable however
// `T` is. The derived versions would ask `T` for the same, which no side vector
// needs.
impl<T> Clone for Range<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for Range<T> {}

impl<T> PartialEq for Range<T> {
    fn eq(&self, other: &Self) -> bool {
        self.start == other.start && self.len == other.len
    }
}

impl<T> Eq for Range<T> {}

impl<T> std::fmt::Debug for Range<T> {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(out, "Range({}, {})", self.start, self.len)
    }
}

/// A name as it was written, with the place it was written at.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Ident {
    /// The text of the name.
    pub sym: Symbol,
    /// Where the name is.
    pub span: Span,
}

impl Ident {
    /// The name `sym` written at `span`.
    pub fn new(sym: Symbol, span: Span) -> Self {
        Ident { sym, span }
    }
}

/// The multiplicity written in front of a binder: none is erased.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mark {
    /// No mark: the binder exists for the checker only.
    Erased,
    /// `1`: used exactly once at runtime.
    One,
    /// `*`: used any number of times.
    Many,
}

/// A machine operator. Each one is sugar for an extern of `machine.lus`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BinOp {
    /// `+`
    Add,
    /// `-`
    Sub,
    /// `/`
    Div,
    /// `<`
    Lt,
    /// `==`
    EqEq,
}

/// An expression.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Expr {
    /// What the parser leaves where it could not read an expression.
    Error,
    /// The word `Type`.
    Type,
    /// `_`, a hole the checker fills.
    Hole,
    /// A name, which may be a variable, a definition or a constructor.
    Name(Ident),
    /// A number, as its digits were written.
    Number(Symbol),
    /// A string, as its literal was written, quotes included.
    Str(Span),
    /// `base.field`: a field path, or a name of a module.
    Path {
        /// What the field is taken from.
        base: ExprId,
        /// The name after the dot.
        field: Ident,
    },
    /// `callee(args)`.
    Call {
        /// What is called.
        callee: ExprId,
        /// The arguments, in the order they were written.
        args: Range<Arg>,
    },
    /// A tuple value of two elements or more.
    Tuple {
        /// The elements, in order.
        elems: Range<ExprId>,
    },
    /// `lhs op rhs`.
    Binary {
        /// The operator.
        op: BinOp,
        /// The left side.
        lhs: ExprId,
        /// The right side.
        rhs: ExprId,
    },
    /// `{ stmts }`. Its value is its last statement.
    Block {
        /// The statements, in order.
        stmts: Range<StmtId>,
    },
    /// `function (params) { body }`, whose types come from the context.
    Lambda {
        /// The parameters, each a pattern and an optional name to bind by.
        params: Range<FieldPat>,
        /// The body, which is a `Block`.
        body: ExprId,
    },
    /// `match ...`.
    Match(MatchId),
    /// A function, or a function type when it has no body.
    Function(FunctionId),
    /// `tuple ...`, a tuple type.
    TupleType(TupleTypeId),
    /// `type ...`, an inductive type.
    TypeDef(TypeDefId),
    /// `loop ...`.
    Loop(LoopId),
}

/// One argument of a call. The name is there when it is passed by name.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Arg {
    /// The name in front of the colon, when the argument is passed by name.
    pub name: Option<Ident>,
    /// The value.
    pub value: ExprId,
}

/// One parameter or field declaration: `[1|*] name : type`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Binder {
    /// The multiplicity in front of the name.
    pub mark: Mark,
    /// The name it binds.
    pub name: Ident,
    /// Its type.
    pub ty: ExprId,
}

/// One branch: `pat => body`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Branch {
    /// What the branch matches.
    pub pat: PatId,
    /// What it gives.
    pub body: ExprId,
}

/// One field of a pattern, or one parameter of a lambda. The name is there
/// when the field is bound by name.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FieldPat {
    /// The name in front of the colon, when the field is bound by name.
    pub name: Option<Ident>,
    /// The pattern the field is matched against.
    pub pat: PatId,
}

/// `match scrutinee [as name return motive] { branches }`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct MatchData {
    /// What is matched.
    pub scrutinee: ExprId,
    /// The name the scrutinee takes in the result type, and that type.
    pub motive: Option<(Ident, ExprId)>,
    /// The branches, in order.
    pub branches: Range<Branch>,
}

/// `function [self] (binders) -> result [decreases m] [{ body }]`. With no
/// body it is a function type.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FunctionData {
    /// The name the function calls itself by.
    pub self_name: Option<Ident>,
    /// The parameters, in order.
    pub binders: Range<Binder>,
    /// The result type.
    pub result: ExprId,
    /// The measure it recurses on.
    pub decreases: Option<ExprId>,
    /// The body. With none, this is a function type.
    pub body: Option<ExprId>,
}

/// `tuple [self] (binders)`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TupleTypeData {
    /// The name a field mentions another field through.
    pub self_name: Option<Ident>,
    /// The fields, in order.
    pub binders: Range<Binder>,
}

/// `type [Self] [(params)] { ctors }`. With no parentheses the type has no
/// parameters at all, which is not the same as an empty list.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TypeDefData {
    /// The name the constructors refer to the type by.
    pub self_name: Option<Ident>,
    /// The parameters, when parentheses were written.
    pub params: Option<Range<Binder>>,
    /// The constructors, in order.
    pub ctors: Range<CtorDecl>,
}

/// One constructor of a `type` body: `[pub] Name [(fields)] [: result]`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CtorDecl {
    /// True when the constructor is exported.
    pub is_pub: bool,
    /// Its name.
    pub name: Ident,
    /// Its fields, when parentheses were written.
    pub fields: Option<Range<Binder>>,
    /// Its result type, when it was written.
    pub result: Option<ExprId>,
    /// All of the constructor, from its first token to its last.
    pub span: Span,
}

/// `loop name (state) [-> result] ends { body }`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LoopData {
    /// The name that goes around.
    pub name: Ident,
    /// The state variables, in order.
    pub state: Range<LoopState>,
    /// The type of the value the loop leaves with.
    pub result: Option<ExprId>,
    /// How the loop ends.
    pub ends: Ends,
    /// The body, which is a `Block`.
    pub body: ExprId,
}

/// One state variable of a loop: `name [: type] [= init]`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LoopState {
    /// The name it binds.
    pub name: Ident,
    /// Its type, when it was written.
    pub ty: Option<ExprId>,
    /// Its first value, when it was written.
    pub init: Option<ExprId>,
}

/// How a loop ends.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Ends {
    /// `decreases m`: every call owes that `m` goes down.
    Decreases(ExprId),
    /// `unbounded`: no measure, and the definition around it may not end.
    Unbounded,
}

/// A pattern.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Pat {
    /// What the parser leaves where it could not read a pattern.
    Error,
    /// `_`.
    Wildcard,
    /// A bare name: a constructor or a variable, which the elaborator decides.
    Name(Ident),
    /// `Name(fields)`, written with parentheses.
    Ctor {
        /// The constructor.
        name: Ident,
        /// Its fields, in order.
        fields: Range<FieldPat>,
    },
    /// A tuple pattern of two fields or more.
    Tuple {
        /// The fields, in order.
        fields: Range<FieldPat>,
    },
    /// `base.a.b`, which rebinds a field. One field or more.
    Path {
        /// The name at the head of the path.
        base: Ident,
        /// The names after the dots.
        fields: Range<Ident>,
    },
}

/// A statement.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Stmt {
    /// What the parser leaves where it could not read a statement.
    Error,
    /// `import module [(names)] ;`.
    Import {
        /// The parts of the module path, from left to right.
        module: Range<Ident>,
        /// The names brought in bare, when a list was written.
        names: Option<Range<Ident>>,
    },
    /// `[pub] name [: ty] [= value] ;`. With no value it is a forward
    /// declaration and has a type.
    Def {
        /// True when the name is exported.
        is_pub: bool,
        /// The name it binds.
        name: Ident,
        /// The declared type, when it was written.
        ty: Option<ExprId>,
        /// The value, when it was written.
        value: Option<ExprId>,
    },
    /// `[pub] extern name : ty ;`, which exists at runtime.
    Extern {
        /// True when the name is exported.
        is_pub: bool,
        /// The name it declares.
        name: Ident,
        /// Its type.
        ty: ExprId,
    },
    /// `[pub] axiom name : ty ;`, which exists for the checker only.
    Axiom {
        /// True when the name is exported.
        is_pub: bool,
        /// The name it declares.
        name: Ident,
        /// Its type.
        ty: ExprId,
    },
    /// `pat [: ty] = value [else { branches }] ;`, inside a block only.
    Let {
        /// What the value is matched against.
        pat: PatId,
        /// The declared type, when it was written.
        ty: Option<ExprId>,
        /// The value.
        value: ExprId,
        /// The branches that leave early, when `else` was written.
        else_branches: Option<Range<Branch>>,
    },
    /// `expr ;`, inside a block only.
    Expr(ExprId),
}

/// One parsed file: its statements and every node they are made of.
#[derive(Debug)]
pub struct Ast {
    /// The file the tree was parsed from.
    pub file: FileId,
    /// The statements of the file, in order.
    pub top: Range<StmtId>,

    exprs: Vec<Expr>,
    expr_spans: Vec<Span>,
    pats: Vec<Pat>,
    pat_spans: Vec<Span>,
    stmts: Vec<Stmt>,
    stmt_spans: Vec<Span>,

    args: Vec<Arg>,
    binders: Vec<Binder>,
    branches: Vec<Branch>,
    field_pats: Vec<FieldPat>,
    ctors: Vec<CtorDecl>,
    loop_states: Vec<LoopState>,
    idents: Vec<Ident>,
    expr_lists: Vec<ExprId>,
    stmt_lists: Vec<StmtId>,

    matches: Vec<MatchData>,
    functions: Vec<FunctionData>,
    tuple_types: Vec<TupleTypeData>,
    type_defs: Vec<TypeDefData>,
    loops: Vec<LoopData>,
}

/// What a getter gives for an expression that the tree does not hold.
static MISSING_EXPR: Expr = Expr::Error;
/// What a getter gives for a pattern that the tree does not hold.
static MISSING_PAT: Pat = Pat::Error;
/// What a getter gives for a statement that the tree does not hold.
static MISSING_STMT: Stmt = Stmt::Error;

impl Ast {
    /// The expression `id` stands for. An id from another tree gives
    /// `Expr::Error`.
    pub fn expr(&self, id: ExprId) -> &Expr {
        self.exprs.get(id.index()).unwrap_or(&MISSING_EXPR)
    }

    /// All of the expression, from its first token to its last.
    pub fn expr_span(&self, id: ExprId) -> Span {
        self.expr_spans
            .get(id.index())
            .copied()
            .unwrap_or(Span::empty(0))
    }

    /// The pattern `id` stands for. An id from another tree gives `Pat::Error`.
    pub fn pat(&self, id: PatId) -> &Pat {
        self.pats.get(id.index()).unwrap_or(&MISSING_PAT)
    }

    /// All of the pattern, from its first token to its last.
    pub fn pat_span(&self, id: PatId) -> Span {
        self.pat_spans
            .get(id.index())
            .copied()
            .unwrap_or(Span::empty(0))
    }

    /// The statement `id` stands for. An id from another tree gives
    /// `Stmt::Error`.
    pub fn stmt(&self, id: StmtId) -> &Stmt {
        self.stmts.get(id.index()).unwrap_or(&MISSING_STMT)
    }

    /// All of the statement, from its first token to its last.
    pub fn stmt_span(&self, id: StmtId) -> Span {
        self.stmt_spans
            .get(id.index())
            .copied()
            .unwrap_or(Span::empty(0))
    }

    /// The `match` that `id` stands for.
    pub fn match_data(&self, id: MatchId) -> Option<&MatchData> {
        self.matches.get(id.index())
    }

    /// The function that `id` stands for.
    pub fn function(&self, id: FunctionId) -> Option<&FunctionData> {
        self.functions.get(id.index())
    }

    /// The tuple type that `id` stands for.
    pub fn tuple_type(&self, id: TupleTypeId) -> Option<&TupleTypeData> {
        self.tuple_types.get(id.index())
    }

    /// The `type` that `id` stands for.
    pub fn type_def(&self, id: TypeDefId) -> Option<&TypeDefData> {
        self.type_defs.get(id.index())
    }

    /// The loop that `id` stands for.
    pub fn loop_data(&self, id: LoopId) -> Option<&LoopData> {
        self.loops.get(id.index())
    }

    /// The arguments of a call.
    pub fn args(&self, range: Range<Arg>) -> &[Arg] {
        slice(&self.args, range)
    }

    /// The binders of a function, a tuple type, a `type` or a constructor.
    pub fn binders(&self, range: Range<Binder>) -> &[Binder] {
        slice(&self.binders, range)
    }

    /// The branches of a `match` or of an `else`.
    pub fn branches(&self, range: Range<Branch>) -> &[Branch] {
        slice(&self.branches, range)
    }

    /// The fields of a pattern, or the parameters of a lambda.
    pub fn field_pats(&self, range: Range<FieldPat>) -> &[FieldPat] {
        slice(&self.field_pats, range)
    }

    /// The constructors of a `type` body.
    pub fn ctors(&self, range: Range<CtorDecl>) -> &[CtorDecl] {
        slice(&self.ctors, range)
    }

    /// The state variables of a loop.
    pub fn loop_states(&self, range: Range<LoopState>) -> &[LoopState] {
        slice(&self.loop_states, range)
    }

    /// The names of a module path, of an import list, or of a path pattern.
    pub fn idents(&self, range: Range<Ident>) -> &[Ident] {
        slice(&self.idents, range)
    }

    /// The elements of a tuple.
    pub fn expr_list(&self, range: Range<ExprId>) -> &[ExprId] {
        slice(&self.expr_lists, range)
    }

    /// The statements of a block, or of the file.
    pub fn stmt_list(&self, range: Range<StmtId>) -> &[StmtId] {
        slice(&self.stmt_lists, range)
    }
}

/// The children a range points at. A range from another tree gives nothing.
fn slice<T>(items: &[T], range: Range<T>) -> &[T] {
    let start = range.start as usize;
    let end = start.saturating_add(range.len as usize);
    items.get(start..end).unwrap_or(&[])
}

/// Builds one [`Ast`]. It is the only way to make one.
///
/// A node is added when it is complete, so its children have ids already. A
/// list is added when it closes: the caller collects its children in a local
/// `Vec` and hands the whole of it over, so the children of one list are
/// always neighbours in their side vector.
#[derive(Debug)]
pub struct AstBuilder {
    ast: Ast,
}

impl AstBuilder {
    /// A builder for the tree of `file`, holding nothing yet.
    pub fn new(file: FileId) -> Self {
        AstBuilder {
            ast: Ast {
                file,
                top: Range::EMPTY,
                exprs: Vec::new(),
                expr_spans: Vec::new(),
                pats: Vec::new(),
                pat_spans: Vec::new(),
                stmts: Vec::new(),
                stmt_spans: Vec::new(),
                args: Vec::new(),
                binders: Vec::new(),
                branches: Vec::new(),
                field_pats: Vec::new(),
                ctors: Vec::new(),
                loop_states: Vec::new(),
                idents: Vec::new(),
                expr_lists: Vec::new(),
                stmt_lists: Vec::new(),
                matches: Vec::new(),
                functions: Vec::new(),
                tuple_types: Vec::new(),
                type_defs: Vec::new(),
                loops: Vec::new(),
            },
        }
    }

    /// Adds an expression with the span of all of it.
    pub fn add_expr(&mut self, expr: Expr, span: Span) -> ExprId {
        self.ast.exprs.push(expr);
        self.ast.expr_spans.push(span);
        ExprId::from_index(self.ast.exprs.len() - 1)
    }

    /// Adds a pattern with the span of all of it.
    pub fn add_pat(&mut self, pat: Pat, span: Span) -> PatId {
        self.ast.pats.push(pat);
        self.ast.pat_spans.push(span);
        PatId::from_index(self.ast.pats.len() - 1)
    }

    /// Adds a statement with the span of all of it.
    pub fn add_stmt(&mut self, stmt: Stmt, span: Span) -> StmtId {
        self.ast.stmts.push(stmt);
        self.ast.stmt_spans.push(span);
        StmtId::from_index(self.ast.stmts.len() - 1)
    }

    /// Adds the parts of a `match`. The span goes on the `Expr::Match` node
    /// that holds the id this gives back.
    pub fn add_match(&mut self, data: MatchData) -> MatchId {
        self.ast.matches.push(data);
        MatchId::from_index(self.ast.matches.len() - 1)
    }

    /// Adds the parts of a function or of a function type. The span goes on
    /// the `Expr::Function` node that holds the id this gives back.
    pub fn add_function(&mut self, data: FunctionData) -> FunctionId {
        self.ast.functions.push(data);
        FunctionId::from_index(self.ast.functions.len() - 1)
    }

    /// Adds the parts of a tuple type. The span goes on the
    /// `Expr::TupleType` node that holds the id this gives back.
    pub fn add_tuple_type(&mut self, data: TupleTypeData) -> TupleTypeId {
        self.ast.tuple_types.push(data);
        TupleTypeId::from_index(self.ast.tuple_types.len() - 1)
    }

    /// Adds the parts of a `type`. The span goes on the `Expr::TypeDef` node
    /// that holds the id this gives back.
    pub fn add_type_def(&mut self, data: TypeDefData) -> TypeDefId {
        self.ast.type_defs.push(data);
        TypeDefId::from_index(self.ast.type_defs.len() - 1)
    }

    /// Adds the parts of a loop. The span goes on the `Expr::Loop` node that
    /// holds the id this gives back.
    pub fn add_loop(&mut self, data: LoopData) -> LoopId {
        self.ast.loops.push(data);
        LoopId::from_index(self.ast.loops.len() - 1)
    }

    /// Appends the arguments of one call as neighbours.
    pub fn add_args(&mut self, args: &[Arg]) -> Range<Arg> {
        append(&mut self.ast.args, args)
    }

    /// Appends the binders of one list as neighbours.
    pub fn add_binders(&mut self, binders: &[Binder]) -> Range<Binder> {
        append(&mut self.ast.binders, binders)
    }

    /// Appends the branches of one `match` or of one `else` as neighbours.
    pub fn add_branches(&mut self, branches: &[Branch]) -> Range<Branch> {
        append(&mut self.ast.branches, branches)
    }

    /// Appends the fields of one pattern, or the parameters of one lambda, as
    /// neighbours.
    pub fn add_field_pats(&mut self, field_pats: &[FieldPat]) -> Range<FieldPat> {
        append(&mut self.ast.field_pats, field_pats)
    }

    /// Appends the constructors of one `type` body as neighbours.
    pub fn add_ctors(&mut self, ctors: &[CtorDecl]) -> Range<CtorDecl> {
        append(&mut self.ast.ctors, ctors)
    }

    /// Appends the state variables of one loop as neighbours.
    pub fn add_loop_states(&mut self, states: &[LoopState]) -> Range<LoopState> {
        append(&mut self.ast.loop_states, states)
    }

    /// Appends the names of one module path, one import list or one path
    /// pattern as neighbours.
    pub fn add_idents(&mut self, idents: &[Ident]) -> Range<Ident> {
        append(&mut self.ast.idents, idents)
    }

    /// Appends the elements of one tuple as neighbours.
    pub fn add_expr_list(&mut self, exprs: &[ExprId]) -> Range<ExprId> {
        append(&mut self.ast.expr_lists, exprs)
    }

    /// Appends the statements of one block, or of the file, as neighbours.
    pub fn add_stmt_list(&mut self, stmts: &[StmtId]) -> Range<StmtId> {
        append(&mut self.ast.stmt_lists, stmts)
    }

    /// All of the expression `id`, as it was given to [`Self::add_expr`]. It
    /// is how a caller gives an enclosing node the span of all of it.
    pub fn expr_span(&self, id: ExprId) -> Span {
        self.ast.expr_span(id)
    }

    /// All of the pattern `id`, as it was given to [`Self::add_pat`].
    pub fn pat_span(&self, id: PatId) -> Span {
        self.ast.pat_span(id)
    }

    /// All of the statement `id`, as it was given to [`Self::add_stmt`].
    pub fn stmt_span(&self, id: StmtId) -> Span {
        self.ast.stmt_span(id)
    }

    /// Closes the tree on the statements of the file.
    pub fn finish(mut self, top: Range<StmtId>) -> Ast {
        self.ast.top = top;
        self.ast
    }
}

/// Appends `items` to a side vector and gives back the range they landed in.
fn append<T: Copy>(vector: &mut Vec<T>, items: &[T]) -> Range<T> {
    let start = u32::try_from(vector.len()).unwrap_or(u32::MAX);
    vector.extend_from_slice(items);
    let len = u32::try_from(items.len()).unwrap_or(u32::MAX);
    Range::new(start, len)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::intern::Interner;
    use lus_diag::span::FileId;

    fn builder() -> AstBuilder {
        AstBuilder::new(FileId::new(0))
    }

    #[test]
    fn a_node_is_small() {
        assert!(size_of::<Expr>() <= 24, "Expr is {}", size_of::<Expr>());
        assert!(size_of::<Pat>() <= 24, "Pat is {}", size_of::<Pat>());
        assert!(size_of::<Stmt>() <= 32, "Stmt is {}", size_of::<Stmt>());
    }

    #[test]
    fn an_optional_id_is_four_bytes() {
        assert_eq!(size_of::<ExprId>(), 4);
        assert_eq!(size_of::<Option<ExprId>>(), 4);
        assert_eq!(size_of::<Option<PatId>>(), 4);
        assert_eq!(size_of::<Option<StmtId>>(), 4);
    }

    #[test]
    fn the_first_node_sits_at_index_zero() {
        let mut builder = builder();
        let first = builder.add_expr(Expr::Type, Span::new(0, 4));
        let second = builder.add_expr(Expr::Hole, Span::new(5, 6));
        assert_eq!(first.index(), 0);
        assert_eq!(second.index(), 1);
    }

    #[test]
    fn a_getter_gives_the_node_and_its_span() {
        let mut builder = builder();
        let hole = builder.add_expr(Expr::Hole, Span::new(5, 6));
        let pat = builder.add_pat(Pat::Wildcard, Span::new(0, 1));
        let stmt = builder.add_stmt(Stmt::Expr(hole), Span::new(0, 7));
        let top = builder.add_stmt_list(&[stmt]);
        let ast = builder.finish(top);
        assert_eq!(ast.expr(hole), &Expr::Hole);
        assert_eq!(ast.expr_span(hole), Span::new(5, 6));
        assert_eq!(ast.pat(pat), &Pat::Wildcard);
        assert_eq!(ast.pat_span(pat), Span::new(0, 1));
        assert_eq!(ast.stmt(stmt), &Stmt::Expr(hole));
        assert_eq!(ast.stmt_span(stmt), Span::new(0, 7));
        assert_eq!(ast.stmt_list(ast.top), &[stmt]);
        assert_eq!(ast.file, FileId::new(0));
    }

    #[test]
    fn two_lists_of_one_vector_stay_apart() {
        let mut interner = Interner::new();
        let mut builder = builder();
        let span = Span::empty(0);
        let a = Ident::new(interner.intern("a"), span);
        let b = Ident::new(interner.intern("b"), span);
        let c = Ident::new(interner.intern("c"), span);
        let first = builder.add_idents(&[a, b]);
        let second = builder.add_idents(&[c]);
        let third = builder.add_idents(&[]);
        let ast = builder.finish(Range::EMPTY);
        assert_eq!(ast.idents(first), &[a, b]);
        assert_eq!(ast.idents(second), &[c]);
        assert!(ast.idents(third).is_empty());
        assert!(third.is_empty());
    }

    #[test]
    fn an_id_of_another_tree_gives_an_error_node() {
        let mut other = builder();
        let hole = other.add_expr(Expr::Hole, Span::new(1, 2));
        let missing = other.add_pat(Pat::Wildcard, Span::new(1, 2));
        let ast = builder().finish(Range::EMPTY);
        assert_eq!(ast.expr(hole), &Expr::Error);
        assert_eq!(ast.expr_span(hole), Span::empty(0));
        assert_eq!(ast.pat(missing), &Pat::Error);
        assert!(
            ast.match_data(other.add_match(MatchData {
                scrutinee: hole,
                motive: None,
                branches: Range::EMPTY,
            }))
            .is_none()
        );
    }

    #[test]
    fn a_range_of_another_tree_gives_nothing() {
        let mut other = builder();
        let hole = other.add_expr(Expr::Hole, Span::empty(0));
        let range = other.add_expr_list(&[hole, hole]);
        let ast = builder().finish(Range::EMPTY);
        assert!(ast.expr_list(range).is_empty());
    }

    #[test]
    fn the_builder_gives_back_the_span_it_was_given() {
        let mut builder = builder();
        let left = builder.add_expr(Expr::Hole, Span::new(0, 1));
        let right = builder.add_expr(Expr::Hole, Span::new(4, 5));
        let span = builder.expr_span(left).join(builder.expr_span(right));
        assert_eq!(span, Span::new(0, 5));
    }
}
