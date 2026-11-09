//! The abstract syntax tree, and the builder that is the only way to make one.
//!
//! The tree is flat. Nodes live in vectors and refer to each other by an
//! identifier, which is a `NonZeroU32` newtype, so that an `Option` of one is
//! four bytes. The index into the vector is the number minus one. A list of
//! children is a `Range` into a side vector, so a node stays small and a whole
//! tree is a handful of allocations.
//!
//! An entry of a side vector (a binder, an argument, a constructor, a loop
//! state, a branch, a field of a pattern, a step of a path) has an id of its
//! own too, so that [`Ast::children`] can hand it out as a node.

use std::marker::PhantomData;
use std::num::NonZeroU32;

use lus_diag::span::{FileId, Span};

use crate::intern::Symbol;

/// Defines one identifier type for each name it is given. Each one is a
/// `NonZeroU32` newtype whose number is the index into its vector plus one.
macro_rules! define_id {
    ($($(#[$doc:meta])* $name:ident),+ $(,)?) => {
        $(
            $(#[$doc])*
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
    /// An expression of one tree.
    ExprId,
    /// A pattern of one tree.
    PatId,
    /// A statement of one tree.
    StmtId,
    /// The parts of one function or function type.
    FunctionId,
    /// The parts of one `type`.
    TypeDefId,
    /// The parts of one loop.
    LoopId,
    /// One binder: a parameter, a field of a tuple type or of a constructor.
    BinderId,
    /// One argument of a call, or one element of a tuple value.
    ArgId,
    /// One constructor of a `type` body.
    CtorId,
    /// One state of a loop.
    StateId,
    /// One branch of a `match` or of an `else`.
    BranchId,
    /// One field of a pattern, or one parameter of a lambda.
    FieldPatId,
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

    /// The range of `count` children that starts at `start`.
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
    /// The name `symmetry` written at `span`.
    pub fn new(sym: Symbol, span: Span) -> Self {
        Ident { sym, span }
    }
}

/// A word written in front of a type or a value: its class.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Mark {
    /// `ghost`
    Zero,
    /// `linear`
    One,
    /// `tracked`
    Tracked,
    /// `free`
    Many,
    /// `proposition`: before `type` or `Type` only, the class of a claim
    /// (`lang.md` 1.1).
    Prop,
}

/// An operator. What it stands for is the expected type's to say: a function
/// of `Natural` or of `Integer`, a claim, or an extern of the machine (`lang.md`
/// 2.12).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum BinOp {
    /// `+`
    Add,
    /// `-`
    Sub,
    /// `*`
    Mul,
    /// `/`
    Div,
    /// `%`
    Rem,
    /// `<`
    Lt,
    /// `<=`
    Le,
    /// `>`
    Gt,
    /// `>=`
    Ge,
    /// `==`
    EqEq,
    /// `!=`
    Ne,
}

impl BinOp {
    /// Whether it is one of the six comparisons, which give a `Decision` in code
    /// and are a claim where a type is expected.
    pub fn compares(self) -> bool {
        matches!(
            self,
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::EqEq | BinOp::Ne
        )
    }

    /// How tightly it binds: the level of `lang.md` 2.1, 1 for the six
    /// comparisons, 2 for `+` and `-`, 3 for `*`, `/` and `%`. The parser
    /// and the printer both read it.
    pub fn level(self) -> u8 {
        match self {
            BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge | BinOp::EqEq | BinOp::Ne => 1,
            BinOp::Add | BinOp::Sub => 2,
            BinOp::Mul | BinOp::Div | BinOp::Rem => 3,
        }
    }

    /// Whether this operator, written as an operand of `outer`, on its
    /// `right` side or not, is grouped in `{ }`: it binds less tightly, or as
    /// tightly on the right, and comparisons do not chain.
    pub fn grouped_under(self, outer: BinOp, right: bool) -> bool {
        let (inner, level) = (self.level(), outer.level());
        inner < level || (inner == level && (right || self.compares()))
    }

    /// How a program writes it.
    pub fn written(self) -> &'static str {
        match self {
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Mul => "*",
            BinOp::Div => "/",
            BinOp::Rem => "%",
            BinOp::Lt => "<",
            BinOp::Le => "<=",
            BinOp::Gt => ">",
            BinOp::Ge => ">=",
            BinOp::EqEq => "==",
            BinOp::Ne => "!=",
        }
    }
}

/// What an expression stands under, of the forms that bind tighter than
/// some operator.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Under {
    /// An operand of this operator, the right one when the flag is set.
    Operator(BinOp, bool),
    /// What a prefix or a postfix stands on.
    Fix,
}

/// An expression. A type is an expression too.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Expr {
    /// What the parser leaves where it could not read an expression.
    Error,
    /// The word `Type`.
    Type,
    /// `self`: the innermost function or loop.
    SelfFn,
    /// `Self`: the innermost type.
    SelfType,
    /// A name, which may be a variable or a definition.
    Name(Ident),
    /// A number, as its digits were written.
    Number(Symbol),
    /// `-digits`, a negative literal: the digits after the `-`, as they were
    /// written.
    Negative(Symbol),
    /// A string, as its literal was written, quotes included.
    Str(Span),
    /// `_`, a hole the checker fills.
    Hole,
    /// `.Name`, a constructor looked up in the type the context expects.
    Ctor(Ident),
    /// `ghost e`, `linear e`, `tracked e`, `free e` or `proposition e`.
    Marked {
        /// The mark.
        mark: Mark,
        /// What it is written on.
        inner: ExprId,
    },
    /// `constant e`: the value the checker computes, and before a type the type
    /// of its computed values.
    Const(ExprId),
    /// `base.dereference`: the cell an address points to. In the target of a
    /// write it is a step like a field or an index.
    Deref(ExprId),
    /// `base.pointer`: the address of the place `base` names. It is no step of
    /// the target of a write.
    AddressOf(ExprId),
    /// A bare entry of the tuple type of a result, `read` in `-> (got: T,
    /// read)`, where the type of its binder would be: the type of the
    /// parameter of the binder's name.
    Given,
    /// `base.field`.
    Path {
        /// What the field is taken from.
        base: ExprId,
        /// The name after the dot.
        field: Ident,
    },
    /// `base[index]`.
    Index {
        /// What is indexed.
        base: ExprId,
        /// The index.
        index: ExprId,
    },
    /// `head(arguments)`.
    Call {
        /// What is called.
        head: ExprId,
        /// The arguments, in the order they were written.
        args: Range<Arg>,
    },
    /// `lhs operation rhs`.
    Binary {
        /// The operator.
        op: BinOp,
        /// The left side.
        lhs: ExprId,
        /// The right side.
        rhs: ExprId,
    },
    /// `(name: T, ...)`, a tuple type of one field or more. After the `->` of
    /// a function a binder may be a bare name, whose type is then
    /// [`Expr::Given`].
    TupleType(Range<Binder>),
    /// `(e, ...)`, a tuple value: two entries or more, one entry by name, or
    /// one bare name, which is the field of that name.
    Tuple(Range<Arg>),
    /// `[e, ...]`, a list.
    List(Range<ExprId>),
    /// `[value; count]`, an array.
    Repeat {
        /// The value of every element.
        value: ExprId,
        /// How many elements.
        count: ExprId,
    },
    /// `{ stmts tail }`. With no tail the block has no value.
    Block {
        /// The statements, in order.
        stmts: Range<StmtId>,
        /// The expression after the last statement, which is the value.
        tail: Option<ExprId>,
    },
    /// `type ...`, an inductive type.
    TypeDef(TypeDefId),
    /// A function, or a function type when it has no body.
    Function(FunctionId),
    /// `function (params) { body }`, whose types come from the context.
    Lambda {
        /// The parameters, each a pattern and an optional name to bind by.
        params: Range<FieldPat>,
        /// The body, which is a `Block`.
        body: ExprId,
    },
    /// `match scrutinee { branches }`.
    Match {
        /// What is matched.
        scrutinee: ExprId,
        /// The branches, in order.
        branches: Range<Branch>,
    },
    /// `loop ...`.
    Loop(LoopId),
    /// `async function ...`: the function it holds has points where it stops
    /// and is resumed (`lang.md` 2.5). It stands only as the value of a
    /// definition of the top level.
    Async(ExprId),
    /// `e.await`: where the innermost async body stops until `e` is answered.
    Await(ExprId),
    /// One part of what the checker makes of an async function: the value of
    /// a definition the parser writes beside the one of the program. The
    /// function is not a child of it: it is the child of the definition the
    /// program wrote.
    Machine {
        /// The `Async` node of the definition.
        function: ExprId,
        /// Which part.
        part: MachinePart,
    },
    /// A term the checker made, by its number among the terms of the tree it
    /// builds for a part of an async function. No file holds one.
    Core(u32),
    /// `x = in_frame;` in the step of an async function: `x` is a local
    /// with an address whose cell is the one at this address in the task's
    /// frame, with its access in scope (`lang.md` 2.10, 4.11). The step
    /// neither makes the cell nor ends it. No file holds one.
    InFrame(ExprId),
}

/// The most `await`s an async function holds, and the most fields the
/// checker names in one state of it.
pub const MACHINE_LIMIT: usize = 256;

/// The parts of what the checker makes of an async function, each the value
/// of a definition, in the order the definitions stand.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum MachinePart {
    /// The body as a plain function, which hands each request to a function
    /// it is given: the body as the program wrote it, checked as any body.
    Plain,
    /// The parameters, as a tuple: what a future holds.
    Args,
    /// Where the machine stopped, with what it keeps there in the program.
    Frame,
    /// What it keeps there erased: the equation of each parameter it keeps
    /// to the argument the task started with.
    Held,
    /// The state: the frame and what is held.
    State,
    /// The type of its result.
    Output,
    /// The record of the slots of the children it awaits, one for each
    /// callee.
    Children,
    /// What it holds of those slots in each state.
    Kids,
    /// What it waits for in each state.
    Asks,
    /// The state it starts in, built where the task starts from its
    /// arguments, with the facts that it is full and waits on nothing yet.
    Start,
    /// The step.
    Step,
    /// What runs after the `await` of that number, in the order of the
    /// source: a function of what the state of its stop keeps and of the
    /// value of the `await`, which the step calls where the `await` gives its
    /// value.
    After(u16),
    /// The `loop` of that number among those that hold an `await`, in the
    /// order of the source: a function that runs it from given states, and
    /// the code after it, which the step calls where it enters the loop and
    /// where a turn that a stop cut goes on to the next.
    Loop(u16),
    /// What a call of the function is: the future of its arguments, which
    /// runs nothing. It names the record, so it stands after it.
    Future,
}

/// The names the checker writes in the trees it builds for an async
/// function, beside the numbered ones of [`MachinePart::numbered`]: it reads
/// the interner and never writes it, so the parser interns them all where an
/// `async` stands. A name with a `#` is none a source can write.
pub const MACHINE_NAMES: &[&str] = &[
    "std",
    "driver",
    "memory",
    "invariant",
    "effects",
    "Request",
    "Reply",
    "Machine",
    "TaskCell",
    "ThreadId",
    "Mask",
    "Host",
    "Top",
    "read",
    "Option",
    "None",
    "Some",
    "Unit",
    "Equal",
    "Type",
    "Reflexivity",
    "Start",
    "Replied",
    "Wait",
    "Done",
    "Ok",
    "State",
    "Output",
    "Asks",
    "step",
    "same",
    "reply",
    "want",
    "next",
    "after",
    "value",
    "result",
    "at",
    "got",
    "none",
    "u",
    "state",
    "frame",
    "held",
    "first",
    "thread",
    "host",
    "root",
    "may",
    "perform#",
    "at#",
    "got#",
    "whole#",
    "phase#",
    "held#",
    "read#",
    "asked#",
    "reply#",
    "same#",
    "none#",
    "result#",
    "frame#",
    "args#",
    "Arguments",
    "arguments",
    "start",
    "Future",
    "Children",
    "Kids",
    "Access",
    "Uninitialized",
    "child#",
    "fut",
    "Slot",
    "step_machine",
    "move_out",
    "forget",
    "equal_initialized_give_equal_values",
    "cast",
    "symmetry",
    "Wake",
    "Shell",
    "Error",
    "reason",
    "cell",
    "slot",
    "asks",
    "kids",
    "left",
    "right",
    "content",
    "Family",
    "equal",
    "x",
    "a",
    "b",
    "T",
    "F",
    "Pointer",
    "is#",
    "kids#",
    "got0#",
    "slot#",
    "cell#",
    "from#",
    "written#",
    "filled",
    "filled#",
    "Filled",
    "record",
    "start_machine",
    "kids0#",
    "first#",
    "Frame",
    "OwnOf",
    "AfterOf",
    "Awaiting",
    "Slots",
    "SlotAccess",
    "access",
    "slots",
    "fresh",
    "empty",
    "out#",
    "own#",
    "thread#",
    "root#",
    "state#",
    "own",
    "out",
    "done",
    "Exited",
    "Event",
    "List",
    "Result",
    "append",
    "Step",
    "cell0#",
    "slot0#",
    "emptied",
    "cells#",
    "ran#",
    "slots#",
    "mask#",
    "post#",
    "wanted#",
    "asking#",
    "ask",
    "woken_as",
    "asking",
    "Asking",
    "MailOf",
    "kind",
    "box",
    "operation",
    "bound",
    "Read",
    "Write",
    "Accept",
    "Connect",
    "Ready",
    "Notify",
    "Sleep",
    "Yield",
    "Spawn",
    "Join",
    "Cancel",
    "JoinNext",
    "CancelAll",
    "Room",
    "m#Read",
    "m#Write",
    "m#Accept",
    "m#Connect",
    "m#Ready",
    "m#Notify",
    "m#Sleep",
    "m#Yield",
    "m#Spawn",
    "m#Join",
    "m#Cancel",
    "m#JoinNext",
    "m#CancelAll",
    "m#Room",
    "OperationKind",
    "OperationOf",
    "Bound",
    "Kinded",
    "kinded",
    "reply_ref",
    "ReplyOf",
    "reply_access",
    "reply_emptied",
    "split_request",
    "asked",
    "Asked",
    "mail",
    "K",
    "stated",
    "u8",
    "0",
    "fields",
    "fm#",
    "z#",
    "fr#",
    "f0#",
    "h0#",
    "own1#",
    "frame0#",
    "fields0#",
];

impl MachinePart {
    /// The numbered names of [`MACHINE_NAMES`]: `Await1` for the state after
    /// the first `await`, `reply#0` for the reply to the first, `f#0` for
    /// the first field the checker names, `asked#0`, `want#0` and `same#0`
    /// for a request a call builds, and for an `await` on a future the slot
    /// `c#0`, the child's arguments `a#0` and state `s#0`, the arguments the
    /// state read holds `ra#0`, and the names the
    /// step gives what it takes apart there, `loop#0` for the label of a
    /// loop the step writes, at the depth of the loops around it, `t#0` for
    /// a state of a loop where the loop's part takes it, `r#0` for the value
    /// of an `await` where the part after it takes it, and `h#0` for a fact
    /// a stop decides again; for a local whose cell is in
    /// the task's frame, `l#0` for the cell, `fv#0` and `ff#0` for what a
    /// state keeps of it and that it is filled, `hf#0` for that fact where
    /// a stop decides it, `fc#0` and `ffc#0` for the same two as states of
    /// a loop the step writes, `la#0` for the address of the cell, and
    /// `kf#0` for a fact of it the slots keep; for an `await` on a request
    /// whose operation the code does not show, `fk#0`, `fo#0`, `fb#0` and
    /// `fq#0` for what its state keeps of the request by its kind, `ob#0`
    /// for the bound where the stop takes the request apart, and `o#0` for
    /// a field of the operation there, by its number; for an `await` whose
    /// mail lies in its constructor of the frame, `mail#0` and `ms#0` for
    /// the mail as the stop builds it and its equation to the request, `k#0`
    /// for a token of a field where the frame is held cut; each to
    /// `MACHINE_LIMIT`.
    pub fn numbered() -> impl Iterator<Item = String> {
        (0..MACHINE_LIMIT).flat_map(|at| {
            [
                format!("Await{}", at + 1),
                format!("reply#{at}"),
                format!("f#{at}"),
                format!("asked#{at}"),
                format!("want#{at}"),
                format!("same#{at}"),
                format!("c#{at}"),
                format!("a#{at}"),
                format!("s#{at}"),
                format!("p#{at}"),
                format!("e#{at}"),
                format!("child#{at}"),
                format!("n#{at}"),
                format!("after#{at}"),
                format!("back#{at}"),
                format!("cslot#{at}"),
                format!("ra#{at}"),
                format!("r#{at}"),
                format!("fa#{at}"),
                format!("fs#{at}"),
                format!("fg#{at}"),
                format!("first#{at}"),
                format!("fe#{at}"),
                format!("loop#{at}"),
                format!("t#{at}"),
                format!("h#{at}"),
                format!("l#{at}"),
                format!("fv#{at}"),
                format!("ff#{at}"),
                format!("hf#{at}"),
                format!("fc#{at}"),
                format!("ffc#{at}"),
                format!("kf#{at}"),
                format!("la#{at}"),
                format!("wk#{at}"),
                format!("wb#{at}"),
                format!("wo#{at}"),
                format!("wd#{at}"),
                format!("fw#{at}"),
                format!("w#{at}"),
                format!("ka#{at}"),
                format!("gw#{at}"),
                format!("fk#{at}"),
                format!("fo#{at}"),
                format!("fb#{at}"),
                format!("fq#{at}"),
                format!("ob#{at}"),
                format!("o#{at}"),
                format!("mail#{at}"),
                format!("ms#{at}"),
                format!("k#{at}"),
            ]
        })
    }

    /// Every part, in the order of the definitions.
    pub const ALL: [MachinePart; 11] = [
        MachinePart::Plain,
        MachinePart::Args,
        MachinePart::Frame,
        MachinePart::Held,
        MachinePart::State,
        MachinePart::Output,
        MachinePart::Children,
        MachinePart::Kids,
        MachinePart::Asks,
        MachinePart::Start,
        MachinePart::Step,
    ];

    /// The parts that stand after the definition the program wrote.
    pub const AFTER: [MachinePart; 1] = [MachinePart::Future];

    /// The parts that stand before the definition the program wrote, for
    /// the async function whose `async` node is `function`: [`Self::ALL`],
    /// with an [`MachinePart::After`] for each `await` of its body and a
    /// [`MachinePart::Loop`] for each `loop` of it that holds one, before the
    /// step. Each of those calls only parts whose place in the source is
    /// later: the code after an `await` runs into later `await`s and into
    /// the loops around it, and a loop's exit into what follows it. So they
    /// stand latest first, an `await` by where it starts and a loop by where
    /// it ends, and each is defined before every part that calls it.
    pub fn of_async(ast: &Ast, function: ExprId) -> Vec<MachinePart> {
        let mut later: Vec<(u32, MachinePart)> = Vec::new();
        if let Some(body) = async_body(ast, function) {
            for (at, node) in async_awaits(ast, body).iter().enumerate() {
                let at = u16::try_from(at).unwrap_or(u16::MAX);
                later.push((ast.expr_span(*node).start, MachinePart::After(at)));
            }
            for (at, node) in async_loops(ast, body).iter().enumerate() {
                let at = u16::try_from(at).unwrap_or(u16::MAX);
                later.push((ast.expr_span(*node).end, MachinePart::Loop(at)));
            }
        }
        later.sort_by_key(|(at, _)| std::cmp::Reverse(*at));
        let mut parts: Vec<MachinePart> = Self::ALL
            .iter()
            .copied()
            .filter(|part| *part != MachinePart::Step)
            .collect();
        parts.extend(later.into_iter().map(|(_, part)| part));
        parts.push(MachinePart::Step);
        parts
    }

    /// The end of the name of the definition: `name#plain` for `name`. A
    /// name of the source holds no `#`, so none is taken.
    pub fn suffix(self) -> String {
        match self {
            MachinePart::Plain => "#plain".to_string(),
            MachinePart::Args => "#Args".to_string(),
            MachinePart::Frame => "#Frame".to_string(),
            MachinePart::Held => "#Held".to_string(),
            MachinePart::State => "#State".to_string(),
            MachinePart::Output => "#Output".to_string(),
            MachinePart::Children => "#Children".to_string(),
            MachinePart::Kids => "#Kids".to_string(),
            MachinePart::Asks => "#Asks".to_string(),
            MachinePart::Start => "#start".to_string(),
            MachinePart::Step => "#step".to_string(),
            MachinePart::After(at) => format!("#after{at}"),
            MachinePart::Loop(at) => format!("#loop{at}"),
            MachinePart::Future => "#future".to_string(),
        }
    }
}

/// The body of the function an `async` node stands before.
pub fn async_body(ast: &Ast, function: ExprId) -> Option<ExprId> {
    let Expr::Async(inner) = *ast.expr(function) else {
        return None;
    };
    match *ast.expr(inner) {
        Expr::Function(id) => ast.function(id).and_then(|data| data.body),
        _ => None,
    }
}

/// The `await`s under `body`, in the order of the source: the number of each
/// is its place here. A walk that takes the first child first meets them in
/// that order.
pub fn async_awaits(ast: &Ast, body: ExprId) -> Vec<ExprId> {
    let mut found = Vec::new();
    let mut todo = vec![NodeId::Expr(body)];
    let mut kids = Vec::new();
    while let Some(node) = todo.pop() {
        if let NodeId::Expr(id) = node
            && matches!(ast.expr(id), Expr::Await(_))
        {
            found.push(id);
        }
        ast.children_into(node, &mut kids);
        todo.extend(kids.drain(..).rev());
    }
    found
}

/// The `loop`s under `body` that hold an `await`, in the order of the
/// source: the number of each is its place here.
pub fn async_loops(ast: &Ast, body: ExprId) -> Vec<ExprId> {
    let mut found = Vec::new();
    let mut todo = vec![NodeId::Expr(body)];
    let mut kids = Vec::new();
    while let Some(node) = todo.pop() {
        if let NodeId::Expr(id) = node
            && matches!(ast.expr(id), Expr::Loop(_))
            && !async_awaits(ast, id).is_empty()
        {
            found.push(id);
        }
        ast.children_into(node, &mut kids);
        todo.extend(kids.drain(..).rev());
    }
    found
}

/// One argument of a call, or one element of a tuple value. The name is there
/// when the entry is given by name.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Arg {
    /// The name in front of the `=`, when the entry is given by name.
    pub name: Option<Ident>,
    /// The value.
    pub value: ExprId,
}

/// One parameter or field declaration: `name : type [= default]`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Binder {
    /// The name it binds.
    pub name: Ident,
    /// Its type, with the prefixes written on it.
    pub ty: ExprId,
    /// The value a call that leaves the entry out gives it.
    pub default: Option<ExprId>,
}

/// One constructor of a `type` body: `[public] Name [(fields)] [: type]`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct CtorDecl {
    /// True when the constructor is exported.
    pub is_pub: bool,
    /// Its name.
    pub name: Ident,
    /// Its fields, in order.
    pub fields: Range<Binder>,
    /// The type it builds, when it was written.
    pub ty: Option<ExprId>,
    /// All of the constructor, from its first token to its last.
    pub span: Span,
}

/// One state of a loop: `name [: type] [= start]`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LoopState {
    /// The name it binds.
    pub name: Ident,
    /// Its type, when it was written.
    pub ty: Option<ExprId>,
    /// Its first value, when it was written.
    pub start: Option<ExprId>,
}

/// One branch: `pattern { body }`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Branch {
    /// What the branch matches.
    pub pat: PatId,
    /// What it runs, which is a `Block`.
    pub body: ExprId,
}

/// One field of a pattern, or one parameter of a lambda. The name is there
/// when the field is bound by name.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FieldPat {
    /// True when `public` was written before the entry.
    pub is_pub: bool,
    /// The name in front of the `=`, when the field is bound by name.
    pub name: Option<Ident>,
    /// The pattern the field is matched against.
    pub pat: PatId,
}

/// One attribute before a definition at the top level: `name [(arguments)]`
/// (`lang.md` 2.2). The parser takes any name and any arguments; the names
/// phase says which fit.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Attr {
    /// Its name.
    pub name: Ident,
    /// The arguments written in parentheses, in order. A list without
    /// parentheses and an empty one are both empty.
    pub args: Range<ExprId>,
    /// All of the attribute, from its name to its `)`.
    pub span: Span,
}

/// `function [label] (params) [-> result] [{ body }]`. With no body it is a
/// function type.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FunctionData {
    /// The label written after `function`.
    pub label: Option<Ident>,
    /// The parameters, in order.
    pub params: Range<Binder>,
    /// How many parameters stand before `...`, when it is written: those are
    /// the fixed parameters of a declared C function, and the rest are
    /// passed as C passes the arguments of `...` (`lang.md` 5).
    pub variadic: Option<u32>,
    /// The result type. With none, the function has no value.
    pub result: Option<ExprId>,
    /// The body. With none, this is a function type.
    pub body: Option<ExprId>,
}

/// `type [label] [(params)] { constructors }`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TypeDefData {
    /// The label written after `type`.
    pub label: Option<Ident>,
    /// The parameters, in order.
    pub params: Range<Binder>,
    /// The constructors, in order.
    pub ctors: Range<CtorDecl>,
}

/// `loop [label] (states) [unbounded] { body }`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LoopData {
    /// The label written after `loop`.
    pub label: Option<Ident>,
    /// The states, in order.
    pub states: Range<LoopState>,
    /// True when `unbounded` was written: the loop needs no measure.
    pub unbounded: bool,
    /// The body, which is a `Block`.
    pub body: ExprId,
}

/// A pattern.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Pat {
    /// What the parser leaves where it could not read a pattern.
    Error,
    /// `_`.
    Wildcard,
    /// A bare name, which binds a variable.
    Name(Ident),
    /// `.Name` or `.Name(fields)`.
    Ctor {
        /// The constructor.
        name: Ident,
        /// Its fields, in order.
        fields: Range<FieldPat>,
        /// True when parentheses were written, so that `.Yes()` is told
        /// from `.Yes`.
        parens: bool,
    },
    /// `(field, field, ...)`, a tuple pattern. One field alone is bound by
    /// name, `(name = pattern)`, or is a bare name, `(name)`.
    Tuple(Range<FieldPat>),
    /// `left | right`, an or-pattern: a value either side takes (`lang.md`
    /// 2.6). A run of them nests to the left.
    Or {
        /// The patterns before the last `|`.
        left: PatId,
        /// The pattern after it.
        right: PatId,
    },
    /// `pat as name`.
    As {
        /// The pattern on the left.
        pat: PatId,
        /// The name the whole value takes.
        name: Ident,
    },
}

/// A statement.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Stmt {
    /// What the parser leaves where it could not read a statement.
    Error,
    /// `[public] name [: ty] [= value] ;`. With no value it is a forward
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
    /// `[public] external name : ty [= "symbol"] ;`.
    Extern {
        /// True when the name is exported.
        is_pub: bool,
        /// The name it declares.
        name: Ident,
        /// Its type.
        ty: ExprId,
        /// The C symbol it names, when one is written after `=`: the text
        /// between the quotes, and the span of the string. Without it the
        /// symbol is the name (`lang.md` 2.2).
        symbol: Option<Ident>,
    },
    /// `pat [: ty] = value [else { branches }] ;`: a binding in a block, which
    /// only creates (`lang.md` 2.7), or the names taken from a module
    /// (`lang.md` 2.9). A write is [`Stmt::Write`].
    Let {
        /// What the value is matched against.
        pat: PatId,
        /// The declared type, when it was written.
        ty: Option<ExprId>,
        /// The value.
        value: ExprId,
        /// The branches that leave early, when `else` was written.
        exits: Option<Range<Branch>>,
    },
    /// `mutable target = value ;`: a write to the cell a path names, inside a
    /// block only. The target is a name followed by field, index and
    /// `.dereference` steps.
    Write {
        /// The path, which is a name and its steps.
        target: ExprId,
        /// The value written.
        value: ExprId,
    },
    /// `expr ;`, inside a block only.
    Expr(ExprId),
}

/// Any node of a tree: what [`Ast::children`] hands out.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum NodeId {
    /// A statement.
    Stmt(StmtId),
    /// An expression.
    Expr(ExprId),
    /// A pattern.
    Pat(PatId),
    /// A binder.
    Binder(BinderId),
    /// An argument of a call, or an element of a tuple value.
    Arg(ArgId),
    /// A constructor of a `type` body.
    Ctor(CtorId),
    /// A state of a loop.
    State(StateId),
    /// A branch.
    Branch(BranchId),
    /// A field of a pattern, or a parameter of a lambda.
    FieldPat(FieldPatId),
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
    stmt_lists: Vec<StmtId>,
    expr_lists: Vec<ExprId>,
    attrs: Vec<Attr>,
    /// The statements written with attributes, in the order of their ids,
    /// each with its list. Few statements have one, so this is a side table
    /// and not a field of every [`Stmt::Def`].
    attr_lists: Vec<(StmtId, Range<Attr>, Span)>,

    functions: Vec<FunctionData>,
    type_defs: Vec<TypeDefData>,
    loops: Vec<LoopData>,

    /// The expressions the checker wrote and the program did not, in the
    /// order of their ids: the nodes a tree it builds for an async function
    /// adds around the copies of the program's own. The parser adds none.
    made_exprs: Vec<ExprId>,
    /// The patterns the checker wrote, the same way.
    made_pats: Vec<PatId>,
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

    /// What `id` stands under, where that binds tighter than some operator:
    /// an operator, and whether `id` is its right operand, or a prefix or a
    /// postfix, which binds tighter than every operator (`lang.md` 2.1).
    ///
    /// # Cost
    ///
    /// One scan of the expressions of the tree.
    pub fn stands_under(&self, id: ExprId) -> Option<Under> {
        self.exprs.iter().find_map(|expr| match *expr {
            Expr::Binary { op, lhs, .. } if lhs == id => Some(Under::Operator(op, false)),
            Expr::Binary { op, rhs, .. } if rhs == id => Some(Under::Operator(op, true)),
            Expr::Marked { inner, .. } | Expr::Const(inner) if inner == id => Some(Under::Fix),
            Expr::Path { base, .. }
            | Expr::Index { base, .. }
            | Expr::Deref(base)
            | Expr::AddressOf(base)
                if base == id =>
            {
                Some(Under::Fix)
            }
            Expr::Call { head, .. } if head == id => Some(Under::Fix),
            _ => None,
        })
    }

    /// All of the expression, from its first token to its last.
    pub fn expr_span(&self, id: ExprId) -> Span {
        self.expr_spans
            .get(id.index())
            .copied()
            .unwrap_or(Span::empty(0))
    }

    /// Whether the checker wrote the expression, and the program did not. A
    /// node it wrote stands at text that is not its own, so nothing is said
    /// of how that text is spelled, and no edit is made to it.
    ///
    /// # Cost
    ///
    /// A binary search of the nodes the checker wrote, none in a parsed tree.
    pub fn is_made_expr(&self, id: ExprId) -> bool {
        self.made_exprs.binary_search(&id).is_ok()
    }

    /// Whether the checker wrote the pattern, as [`Self::is_made_expr`].
    pub fn is_made_pat(&self, id: PatId) -> bool {
        self.made_pats.binary_search(&id).is_ok()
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

    /// The function that `id` stands for.
    pub fn function(&self, id: FunctionId) -> Option<&FunctionData> {
        self.functions.get(id.index())
    }

    /// The `type` that `id` stands for.
    pub fn type_def(&self, id: TypeDefId) -> Option<&TypeDefData> {
        self.type_defs.get(id.index())
    }

    /// The loop that `id` stands for.
    pub fn loop_data(&self, id: LoopId) -> Option<&LoopData> {
        self.loops.get(id.index())
    }

    /// The binder that `id` stands for.
    pub fn binder(&self, id: BinderId) -> Option<&Binder> {
        self.binders.get(id.index())
    }

    /// The argument that `id` stands for.
    pub fn arg(&self, id: ArgId) -> Option<&Arg> {
        self.args.get(id.index())
    }

    /// The constructor that `id` stands for.
    pub fn ctor(&self, id: CtorId) -> Option<&CtorDecl> {
        self.ctors.get(id.index())
    }

    /// The loop state that `id` stands for.
    pub fn loop_state(&self, id: StateId) -> Option<&LoopState> {
        self.loop_states.get(id.index())
    }

    /// The branch that `id` stands for.
    pub fn branch(&self, id: BranchId) -> Option<&Branch> {
        self.branches.get(id.index())
    }

    /// The field of a pattern that `id` stands for.
    pub fn field_pat(&self, id: FieldPatId) -> Option<&FieldPat> {
        self.field_pats.get(id.index())
    }

    /// The arguments of a call, or the elements of a tuple.
    pub fn args(&self, range: Range<Arg>) -> &[Arg] {
        slice(&self.args, range)
    }

    /// The binders of a function, a tuple type, a `type` or a constructor.
    pub fn binders(&self, range: Range<Binder>) -> &[Binder] {
        slice(&self.binders, range)
    }

    /// Every binder of the file, of every list, in the order they were read:
    /// what finds the binder whose type stands at a place.
    pub fn every_binder(&self) -> &[Binder] {
        &self.binders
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

    /// The states of a loop.
    pub fn loop_states(&self, range: Range<LoopState>) -> &[LoopState] {
        slice(&self.loop_states, range)
    }

    /// The statements of a block, or of the file.
    pub fn stmt_list(&self, range: Range<StmtId>) -> &[StmtId] {
        slice(&self.stmt_lists, range)
    }

    /// The elements of a list.
    pub fn expr_list(&self, range: Range<ExprId>) -> &[ExprId] {
        slice(&self.expr_lists, range)
    }

    /// The attributes written before the statement `id`, in order. A
    /// statement with none, or of another tree, gives nothing.
    pub fn attributes(&self, id: StmtId) -> &[Attr] {
        match self
            .attr_lists
            .binary_search_by_key(&id, |&(stmt, _, _)| stmt)
        {
            Ok(at) => self
                .attr_lists
                .get(at)
                .map_or(&[], |&(_, range, _)| slice(&self.attrs, range)),
            Err(_) => &[],
        }
    }

    /// The span of the list `#[...]` written before the statement `id`, from
    /// `#` to `]`, when one was written: an empty list too, which states
    /// nothing and is refused (`lang.md` 2.1).
    pub fn attribute_list_span(&self, id: StmtId) -> Option<Span> {
        let at = self
            .attr_lists
            .binary_search_by_key(&id, |&(stmt, _, _)| stmt)
            .ok()?;
        self.attr_lists.get(at).map(|&(_, _, span)| span)
    }

    /// The children of a node, in the order they were written, pushed onto
    /// the end of `out`. Every node of a tree is the child of exactly one
    /// other, but the statements of the file, which are in [`Ast::top`]. A
    /// name is no node, so a label, a binder's name or a field name is not
    /// handed out: a walk that needs it reads it on the node. A walk passes
    /// the stack of the nodes it has yet to visit, or one buffer it reuses,
    /// so it allocates nothing for each node.
    pub fn children_into(&self, node: NodeId, out: &mut Vec<NodeId>) {
        self.for_each_child(node, &mut |child| out.push(child));
    }

    /// The children of a node, as [`Ast::children_into`] pushes them, in a
    /// vector of their own.
    pub fn children(&self, node: NodeId) -> impl Iterator<Item = NodeId> + use<> {
        let mut out = Vec::new();
        self.children_into(node, &mut out);
        out.into_iter()
    }

    /// Hands the children of a node to `visit`, in the order
    /// [`Ast::children_into`] pushes them, for a caller that keeps no buffer
    /// of nodes.
    pub(crate) fn for_each_child(&self, node: NodeId, visit: &mut impl FnMut(NodeId)) {
        match node {
            NodeId::Stmt(id) => self.stmt_children(id, visit),
            NodeId::Expr(id) => self.expr_children(id, visit),
            NodeId::Pat(id) => self.pat_children(id, visit),
            NodeId::Binder(id) => {
                if let Some(binder) = self.binder(id) {
                    visit(NodeId::Expr(binder.ty));
                    visit_opt(visit, binder.default);
                }
            }
            NodeId::Arg(id) => {
                if let Some(arg) = self.arg(id) {
                    visit(NodeId::Expr(arg.value));
                }
            }
            NodeId::Ctor(id) => {
                if let Some(ctor) = self.ctor(id) {
                    self.visit_binders(ctor.fields, visit);
                    visit_opt(visit, ctor.ty);
                }
            }
            NodeId::State(id) => {
                if let Some(state) = self.loop_state(id) {
                    visit_opt(visit, state.ty);
                    visit_opt(visit, state.start);
                }
            }
            NodeId::Branch(id) => {
                if let Some(branch) = self.branch(id) {
                    visit(NodeId::Pat(branch.pat));
                    visit(NodeId::Expr(branch.body));
                }
            }
            NodeId::FieldPat(id) => {
                if let Some(field) = self.field_pat(id) {
                    visit(NodeId::Pat(field.pat));
                }
            }
        }
    }

    /// The ids of the constructors of a `type`, in order.
    pub(crate) fn ctor_ids(&self, range: Range<CtorDecl>) -> impl Iterator<Item = CtorId> {
        ids(self.ctors.len(), range, CtorId::from_index)
    }

    /// The children of a statement. The arguments of its attributes come
    /// first, as they are written before it.
    fn stmt_children(&self, id: StmtId, visit: &mut impl FnMut(NodeId)) {
        for attr in self.attributes(id) {
            for &arg in self.expr_list(attr.args) {
                visit(NodeId::Expr(arg));
            }
        }
        match *self.stmt(id) {
            Stmt::Error => {}
            Stmt::Def { ty, value, .. } => {
                visit_opt(visit, ty);
                visit_opt(visit, value);
            }
            Stmt::Extern { ty, .. } => visit(NodeId::Expr(ty)),
            Stmt::Let {
                pat,
                ty,
                value,
                exits,
            } => {
                visit(NodeId::Pat(pat));
                visit_opt(visit, ty);
                visit(NodeId::Expr(value));
                if let Some(exits) = exits {
                    self.visit_branches(exits, visit);
                }
            }
            Stmt::Write { target, value } => {
                visit(NodeId::Expr(target));
                visit(NodeId::Expr(value));
            }
            Stmt::Expr(value) => visit(NodeId::Expr(value)),
        }
    }

    /// The children of an expression.
    fn expr_children(&self, id: ExprId, visit: &mut impl FnMut(NodeId)) {
        match *self.expr(id) {
            Expr::Error
            | Expr::Type
            | Expr::SelfFn
            | Expr::SelfType
            | Expr::Name(_)
            | Expr::Number(_)
            | Expr::Negative(_)
            | Expr::Str(_)
            | Expr::Hole
            | Expr::Given
            | Expr::Ctor(_)
            | Expr::Machine { .. }
            | Expr::Core(_) => {}
            Expr::Marked { inner, .. }
            | Expr::Const(inner)
            | Expr::Deref(inner)
            | Expr::AddressOf(inner)
            | Expr::Async(inner)
            | Expr::Await(inner)
            | Expr::InFrame(inner) => visit(NodeId::Expr(inner)),
            Expr::Path { base, .. } => visit(NodeId::Expr(base)),
            Expr::Index { base, index } => {
                visit(NodeId::Expr(base));
                visit(NodeId::Expr(index));
            }
            Expr::Call { head, args } => {
                visit(NodeId::Expr(head));
                self.visit_args(args, visit);
            }
            Expr::Binary { lhs, rhs, .. } => {
                visit(NodeId::Expr(lhs));
                visit(NodeId::Expr(rhs));
            }
            Expr::TupleType(binders) => self.visit_binders(binders, visit),
            Expr::Tuple(args) => self.visit_args(args, visit),
            Expr::List(elems) => {
                for &elem in self.expr_list(elems) {
                    visit(NodeId::Expr(elem));
                }
            }
            Expr::Repeat { value, count } => {
                visit(NodeId::Expr(value));
                visit(NodeId::Expr(count));
            }
            Expr::Block { stmts, tail } => {
                for &stmt in self.stmt_list(stmts) {
                    visit(NodeId::Stmt(stmt));
                }
                visit_opt(visit, tail);
            }
            Expr::TypeDef(data) => {
                if let Some(data) = self.type_def(data) {
                    self.visit_binders(data.params, visit);
                    for id in self.ctor_ids(data.ctors) {
                        visit(NodeId::Ctor(id));
                    }
                }
            }
            Expr::Function(data) => {
                if let Some(data) = self.function(data) {
                    self.visit_binders(data.params, visit);
                    visit_opt(visit, data.result);
                    visit_opt(visit, data.body);
                }
            }
            Expr::Lambda { params, body } => {
                self.visit_field_pats(params, visit);
                visit(NodeId::Expr(body));
            }
            Expr::Match {
                scrutinee,
                branches,
            } => {
                visit(NodeId::Expr(scrutinee));
                self.visit_branches(branches, visit);
            }
            Expr::Loop(data) => {
                if let Some(data) = self.loop_data(data) {
                    for id in ids(self.loop_states.len(), data.states, StateId::from_index) {
                        visit(NodeId::State(id));
                    }
                    visit(NodeId::Expr(data.body));
                }
            }
        }
    }

    /// The children of a pattern.
    fn pat_children(&self, id: PatId, visit: &mut impl FnMut(NodeId)) {
        match *self.pat(id) {
            Pat::Error | Pat::Wildcard | Pat::Name(_) => {}
            Pat::Ctor { fields, .. } | Pat::Tuple(fields) => self.visit_field_pats(fields, visit),
            Pat::As { pat, .. } => visit(NodeId::Pat(pat)),
            Pat::Or { left, right } => {
                visit(NodeId::Pat(left));
                visit(NodeId::Pat(right));
            }
        }
    }

    /// Hands out every binder of a list.
    fn visit_binders(&self, range: Range<Binder>, visit: &mut impl FnMut(NodeId)) {
        for id in ids(self.binders.len(), range, BinderId::from_index) {
            visit(NodeId::Binder(id));
        }
    }

    /// Hands out every argument of a list.
    fn visit_args(&self, range: Range<Arg>, visit: &mut impl FnMut(NodeId)) {
        for id in ids(self.args.len(), range, ArgId::from_index) {
            visit(NodeId::Arg(id));
        }
    }

    /// Hands out every branch of a list.
    fn visit_branches(&self, range: Range<Branch>, visit: &mut impl FnMut(NodeId)) {
        for id in ids(self.branches.len(), range, BranchId::from_index) {
            visit(NodeId::Branch(id));
        }
    }

    /// Hands out every field of a pattern, or every parameter of a lambda.
    fn visit_field_pats(&self, range: Range<FieldPat>, visit: &mut impl FnMut(NodeId)) {
        for id in ids(self.field_pats.len(), range, FieldPatId::from_index) {
            visit(NodeId::FieldPat(id));
        }
    }
}

/// Hands an expression to `visit` when there is one.
fn visit_opt(visit: &mut impl FnMut(NodeId), id: Option<ExprId>) {
    if let Some(id) = id {
        visit(NodeId::Expr(id));
    }
}

/// The ids of the entries of `range` in a side vector of `stored` entries.
/// A range from another tree gives only the ids this tree holds.
fn ids<T, I>(stored: usize, range: Range<T>, make: fn(usize) -> I) -> impl Iterator<Item = I> {
    let start = range.start as usize;
    let end = start.saturating_add(range.len as usize).min(stored);
    (start..end).map(make)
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
/// `ArrayList` and hands the whole of it over, so the children of one list are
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
                stmt_lists: Vec::new(),
                expr_lists: Vec::new(),
                attrs: Vec::new(),
                attr_lists: Vec::new(),
                functions: Vec::new(),
                type_defs: Vec::new(),
                loops: Vec::new(),
                made_exprs: Vec::new(),
                made_pats: Vec::new(),
            },
        }
    }

    /// Adds an expression with the span of all of it.
    pub fn add_expr(&mut self, expr: Expr, span: Span) -> ExprId {
        self.ast.exprs.push(expr);
        self.ast.expr_spans.push(span);
        ExprId::from_index(self.ast.exprs.len() - 1)
    }

    /// Adds an expression the checker writes, which the program did not, at
    /// `span`, the text it stands for ([`Ast::is_made_expr`]).
    pub fn add_made_expr(&mut self, expr: Expr, span: Span) -> ExprId {
        let id = self.add_expr(expr, span);
        self.ast.made_exprs.push(id);
        id
    }

    /// Adds a pattern the checker writes ([`Ast::is_made_pat`]).
    pub fn add_made_pat(&mut self, pat: Pat, span: Span) -> PatId {
        let id = self.add_pat(pat, span);
        self.ast.made_pats.push(id);
        id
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

    /// Adds the parts of a function or of a function type. The span goes on
    /// the `Expr::Function` node that holds the id this gives back.
    pub fn add_function(&mut self, data: FunctionData) -> FunctionId {
        self.ast.functions.push(data);
        FunctionId::from_index(self.ast.functions.len() - 1)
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

    /// Appends the arguments of one call, or the elements of one tuple, as
    /// neighbours.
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

    /// Appends the states of one loop as neighbours.
    pub fn add_loop_states(&mut self, states: &[LoopState]) -> Range<LoopState> {
        append(&mut self.ast.loop_states, states)
    }

    /// Appends the statements of one block, or of the file, as neighbours.
    pub fn add_stmt_list(&mut self, stmts: &[StmtId]) -> Range<StmtId> {
        append(&mut self.ast.stmt_lists, stmts)
    }

    /// Appends the elements of one list as neighbours.
    pub fn add_expr_list(&mut self, exprs: &[ExprId]) -> Range<ExprId> {
        append(&mut self.ast.expr_lists, exprs)
    }

    /// Gives the statement `id` the attributes written before it, and the
    /// span of their list, an empty one too. The parser calls it once per
    /// statement, in the order the statements were added, so the table stays
    /// sorted by id; a call out of that order is dropped.
    pub fn add_attributes(&mut self, id: StmtId, attrs: &[Attr], span: Span) {
        let in_order = self
            .ast
            .attr_lists
            .last()
            .is_none_or(|&(last, _, _)| last < id);
        if !in_order {
            return;
        }
        let range = append(&mut self.ast.attrs, attrs);
        self.ast.attr_lists.push((id, range, span));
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

    /// The pattern `id`, as it was given to [`Self::add_pat`]. It is how the
    /// parser reads what one entry of a list turned out to be.
    pub fn pat(&self, id: PatId) -> &Pat {
        self.ast.pat(id)
    }

    /// The expression `id`, as it was given to [`Self::add_expr`], for the
    /// same reading of one entry of a list.
    pub fn expr(&self, id: ExprId) -> &Expr {
        self.ast.expr(id)
    }

    /// All of the statement `id`, as it was given to [`Self::add_stmt`].
    pub fn stmt_span(&self, id: StmtId) -> Span {
        self.ast.stmt_span(id)
    }

    /// The statement `id`, as it was given to [`Self::add_stmt`].
    pub fn stmt(&self, id: StmtId) -> &Stmt {
        self.ast.stmt(id)
    }

    /// The tree as it stands, to read what was added.
    pub fn tree(&self) -> &Ast {
        &self.ast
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
    use std::collections::BTreeSet;

    use super::*;
    use crate::intern::Interner;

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
        assert_eq!(size_of::<Option<BinderId>>(), 4);
    }

    #[test]
    fn an_id_of_another_tree_gives_an_error_node() {
        let mut other = builder();
        let hole = other.add_expr(Expr::Hole, Span::new(1, 2));
        let missing = other.add_pat(Pat::Wildcard, Span::new(1, 2));
        let function = other.add_function(FunctionData {
            label: None,
            params: Range::EMPTY,
            variadic: None,
            result: None,
            body: None,
        });
        let ast = builder().finish(Range::EMPTY);
        assert_eq!(ast.expr(hole), &Expr::Error);
        assert_eq!(ast.expr_span(hole), Span::empty(0));
        assert_eq!(ast.pat(missing), &Pat::Error);
        assert!(ast.function(function).is_none());
        assert_eq!(ast.children(NodeId::Expr(hole)).count(), 0);
    }

    #[test]
    fn a_range_of_another_tree_gives_nothing() {
        let mut other = builder();
        let hole = other.add_expr(Expr::Hole, Span::empty(0));
        let argument = Arg {
            name: None,
            value: hole,
        };
        let range = other.add_args(&[argument, argument]);
        let call = other.add_expr(
            Expr::Call {
                head: hole,
                args: range,
            },
            Span::empty(0),
        );
        let ast = builder().finish(Range::EMPTY);
        assert!(ast.args(range).is_empty());
        // The call is missing too, so nothing hands out ids past the vector.
        assert_eq!(ast.children(NodeId::Expr(call)).count(), 0);
    }

    #[test]
    fn a_range_that_runs_past_its_vector_hands_out_only_what_is_there() {
        let mut builder = builder();
        let hole = builder.add_expr(Expr::Hole, Span::empty(0));
        let argument = Arg {
            name: None,
            value: hole,
        };
        let one = builder.add_args(&[argument]);
        let long = Range::new(one.start, 5);
        let call = builder.add_expr(
            Expr::Call {
                head: hole,
                args: long,
            },
            Span::empty(0),
        );
        let ast = builder.finish(Range::EMPTY);
        let children: Vec<NodeId> = ast.children(NodeId::Expr(call)).collect();
        assert_eq!(
            children,
            vec![NodeId::Expr(hole), NodeId::Arg(ArgId::from_index(0))]
        );
    }

    // ---- children ------------------------------------------------------------

    /// The name of the kind of a node. The matches are exhaustive, so a new
    /// variant does not compile until the walk below builds one.
    fn kind(ast: &Ast, node: NodeId) -> &'static str {
        match node {
            NodeId::Stmt(id) => match ast.stmt(id) {
                Stmt::Error => "stmt error",
                Stmt::Def { .. } => "def",
                Stmt::Extern { .. } => "external",
                Stmt::Let { .. } => "let",
                Stmt::Write { .. } => "write",
                Stmt::Expr(_) => "stmt expr",
            },
            NodeId::Expr(id) => match ast.expr(id) {
                Expr::Error => "expr error",
                Expr::Type => "type",
                Expr::SelfFn => "self",
                Expr::SelfType => "Self",
                Expr::Name(_) => "name",
                Expr::Number(_) => "number",
                Expr::Negative(_) => "negative",
                Expr::Str(_) => "str",
                Expr::Hole => "hole",
                Expr::Ctor(_) => "ctor",
                Expr::Marked { .. } => "marked",
                Expr::Const(_) => "constant",
                Expr::Deref(_) => "dereference",
                Expr::AddressOf(_) => "address of",
                Expr::Given => "given",
                Expr::Path { .. } => "path",
                Expr::Index { .. } => "index",
                Expr::Call { .. } => "call",
                Expr::Binary { .. } => "binary",
                Expr::TupleType(_) => "tuple type",
                Expr::Tuple(_) => "tuple",
                Expr::List(_) => "list",
                Expr::Repeat { .. } => "repeat",
                Expr::Block { .. } => "block",
                Expr::TypeDef(_) => "type def",
                Expr::Function(_) => "function",
                Expr::Lambda { .. } => "lambda",
                Expr::Match { .. } => "match",
                Expr::Loop(_) => "loop",
                Expr::Async(_) => "async",
                Expr::Await(_) => "await",
                Expr::Machine { .. } => "machine",
                Expr::Core(_) => "core",
                Expr::InFrame(_) => "in frame",
            },
            NodeId::Pat(id) => match ast.pat(id) {
                Pat::Error => "pat error",
                Pat::Wildcard => "wildcard",
                Pat::Name(_) => "pat name",
                Pat::Ctor { .. } => "pat ctor",
                Pat::Tuple(_) => "pat tuple",
                Pat::As { .. } => "as",
                Pat::Or { .. } => "or",
            },
            NodeId::Binder(_) => "binder",
            NodeId::Arg(_) => "arg",
            NodeId::Ctor(_) => "ctor decl",
            NodeId::State(_) => "state",
            NodeId::Branch(_) => "branch",
            NodeId::FieldPat(_) => "field pat",
        }
    }

    /// Every kind `kind` can give, but the missing step.
    const KINDS: [&str; 51] = [
        "stmt error",
        "def",
        "external",
        "let",
        "stmt expr",
        "write",
        "expr error",
        "type",
        "self",
        "Self",
        "name",
        "number",
        "negative",
        "str",
        "hole",
        "ctor",
        "marked",
        "constant",
        "dereference",
        "address of",
        "given",
        "path",
        "index",
        "call",
        "binary",
        "tuple type",
        "tuple",
        "list",
        "repeat",
        "block",
        "type def",
        "function",
        "lambda",
        "match",
        "loop",
        "async",
        "await",
        "machine",
        "core",
        "pat error",
        "wildcard",
        "pat name",
        "pat ctor",
        "pat tuple",
        "as",
        "binder",
        "arg",
        "ctor decl",
        "state",
        "branch",
        "field pat",
    ];

    /// A tree that holds one node of every kind, each reachable from the top.
    struct Every {
        builder: AstBuilder,
        interner: Interner,
    }

    impl Every {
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

        fn binder(&mut self, text: &str, default: bool) -> Binder {
            let name = self.ident(text);
            let ty = self.expr(Expr::Type);
            let default = default.then(|| self.expr(Expr::Hole));
            Binder { name, ty, default }
        }
    }

    /// Builds the tree: the statements of the file, and how many nodes of
    /// each kind of id it added.
    fn every_kind() -> (Ast, usize) {
        let mut t = Every {
            builder: builder(),
            interner: Interner::new(),
        };

        // Leaves and prefixes.
        let error = t.expr(Expr::Error);
        let self_fn = t.expr(Expr::SelfFn);
        let self_type = t.expr(Expr::SelfType);
        let number = t.interner.intern("7");
        let number = t.expr(Expr::Number(number));
        let string = t.expr(Expr::Str(Span::new(0, 2)));
        let some = t.ident("Some");
        let ctor = t.expr(Expr::Ctor(some));
        let marked = t.expr(Expr::Marked {
            mark: Mark::One,
            inner: self_type,
        });
        let referred = t.expr(Expr::AddressOf(self_fn));
        let constant = t.expr(Expr::Const(string));
        let field = t.ident("f");
        let path = t.expr(Expr::Path { base: ctor, field });
        let at = t.name("i");
        let index = t.expr(Expr::Index {
            base: path,
            index: at,
        });

        // A call with one argument by name.
        let head = t.name("g");
        let label = t.ident("to");
        let args = t.builder.add_args(&[
            Arg {
                name: None,
                value: marked,
            },
            Arg {
                name: Some(label),
                value: referred,
            },
        ]);
        let call = t.expr(Expr::Call { head, args });
        let binary = t.expr(Expr::Binary {
            op: BinOp::Add,
            lhs: number,
            rhs: constant,
        });

        // Tuples, lists and arrays.
        let a = t.binder("a", false);
        let b = t.binder("b", true);
        let given = t.ident("c");
        let given = Binder {
            name: given,
            ty: t.expr(Expr::Given),
            default: None,
        };
        let fields = t.builder.add_binders(&[a, b, given]);
        let tuple_type = t.expr(Expr::TupleType(fields));
        let args = t.builder.add_args(&[
            Arg {
                name: None,
                value: index,
            },
            Arg {
                name: None,
                value: call,
            },
        ]);
        let tuple = t.expr(Expr::Tuple(args));
        let elems = t.builder.add_expr_list(&[binary, tuple_type, tuple]);
        let list = t.expr(Expr::List(elems));
        let value = t.expr(Expr::Hole);
        let count = t.name("n");
        let repeat = t.expr(Expr::Repeat { value, count });

        // A type with one constructor.
        let p = t.binder("p", false);
        let params = t.builder.add_binders(&[p]);
        let x = t.binder("x", false);
        let ctor_fields = t.builder.add_binders(&[x]);
        let built = t.name("T");
        let none = t.ident("None");
        let ctors = t.builder.add_ctors(&[CtorDecl {
            is_pub: true,
            name: none,
            fields: ctor_fields,
            ty: Some(built),
            span: Span::empty(0),
        }]);
        let type_label = t.ident("T");
        let data = t.builder.add_type_def(TypeDefData {
            label: Some(type_label),
            params,
            ctors,
        });
        let type_def = t.expr(Expr::TypeDef(data));

        // Patterns, used by a match, a lambda and a binding.
        let pat_error = t.pat(Pat::Error);
        let wildcard = t.pat(Pat::Wildcard);
        let bound = t.ident("y");
        let pat_name = t.pat(Pat::Name(bound));
        let whole = t.ident("whole");
        let as_pat = t.pat(Pat::As {
            pat: pat_name,
            name: whole,
        });
        let field_pats = t.builder.add_field_pats(&[FieldPat {
            is_pub: false,
            name: None,
            pat: as_pat,
        }]);
        let pat_ctor = t.pat(Pat::Ctor {
            name: some,
            fields: field_pats,
            parens: true,
        });
        let first = t.ident("first");
        let tuple_fields = t.builder.add_field_pats(&[
            FieldPat {
                is_pub: true,
                name: Some(first),
                pat: pat_error,
            },
            FieldPat {
                is_pub: false,
                name: None,
                pat: wildcard,
            },
        ]);
        let pat_tuple = t.pat(Pat::Tuple(tuple_fields));
        let xs = t.ident("xs");
        let pat_bound = t.pat(Pat::Name(xs));

        // A match with two branches.
        let arm = t.expr(Expr::Hole);
        let empty = t.builder.add_stmt_list(&[]);
        let arm = t.expr(Expr::Block {
            stmts: empty,
            tail: Some(arm),
        });
        let other = t.expr(Expr::Type);
        let other = t.expr(Expr::Block {
            stmts: empty,
            tail: Some(other),
        });
        let branches = t.builder.add_branches(&[
            Branch {
                pat: pat_ctor,
                body: arm,
            },
            Branch {
                pat: pat_tuple,
                body: other,
            },
        ]);
        let scrutinee = t.name("v");
        let matched = t.expr(Expr::Match {
            scrutinee,
            branches,
        });

        // A lambda, a function and a loop.
        let lambda_body = t.expr(Expr::Block {
            stmts: empty,
            tail: Some(matched),
        });
        let lambda_params = t.builder.add_field_pats(&[]);
        let lambda = t.expr(Expr::Lambda {
            params: lambda_params,
            body: lambda_body,
        });
        let state_ty = t.name("u64");
        let state_start = t.interner.intern("1");
        let state_start = t.expr(Expr::Negative(state_start));
        let state_start = t.expr(Expr::AddressOf(state_start));
        let state_name = t.ident("k");
        let states = t.builder.add_loop_states(&[LoopState {
            name: state_name,
            ty: Some(state_ty),
            start: Some(state_start),
        }]);
        let loop_body = t.expr(Expr::Block {
            stmts: empty,
            tail: Some(repeat),
        });
        let loop_label = t.ident("go");
        let data = t.builder.add_loop(LoopData {
            label: Some(loop_label),
            states,
            unbounded: true,
            body: loop_body,
        });
        let looped = t.expr(Expr::Loop(data));

        // The body of the function: every statement a block holds.
        let used = t.stmt(Stmt::Expr(looped));
        let exit_body = t.expr(Expr::Hole);
        let exit_body = t.expr(Expr::Block {
            stmts: empty,
            tail: Some(exit_body),
        });
        let exit_pat = t.pat(Pat::Wildcard);
        let exits = t.builder.add_branches(&[Branch {
            pat: exit_pat,
            body: exit_body,
        }]);
        let let_ty = t.expr(Expr::Type);
        let bind = t.stmt(Stmt::Let {
            pat: pat_bound,
            ty: Some(let_ty),
            value: lambda,
            exits: Some(exits),
        });
        let stmt_error = t.stmt(Stmt::Error);
        let cell = t.name("w");
        let target = t.expr(Expr::Deref(cell));
        let value = t.name("h");
        let write = t.stmt(Stmt::Write { target, value });
        let stmts = t.builder.add_stmt_list(&[used, bind, write, stmt_error]);
        let body = t.expr(Expr::Block {
            stmts,
            tail: Some(list),
        });
        let q = t.binder("q", true);
        let fn_params = t.builder.add_binders(&[q]);
        let result = t.expr(Expr::Type);
        let fn_label = t.ident("f");
        let data = t.builder.add_function(FunctionData {
            label: Some(fn_label),
            params: fn_params,
            variadic: None,
            result: Some(result),
            body: Some(body),
        });
        let function = t.expr(Expr::Function(data));

        // The file.
        let main = t.ident("main");
        let def = t.stmt(Stmt::Def {
            is_pub: true,
            name: main,
            ty: Some(type_def),
            value: Some(function),
        });
        let io = t.ident("io");
        let extern_ty = t.expr(Expr::Type);
        let declared = t.stmt(Stmt::Extern {
            is_pub: false,
            name: io,
            ty: extern_ty,
            symbol: None,
        });
        let module = t.name("m");
        let unused = t.stmt(Stmt::Expr(error));
        let modules = t.pat(Pat::Wildcard);
        let names = t.stmt(Stmt::Let {
            pat: modules,
            ty: None,
            value: module,
            exits: None,
        });
        // The forms of an async function: the mark and `await`, and what the
        // checker writes in the trees it builds, a part and a term.
        let core = t.expr(Expr::Core(0));
        let awaited = t.expr(Expr::Await(core));
        let marked_async = t.expr(Expr::Async(awaited));
        let asynced = t.stmt(Stmt::Expr(marked_async));
        let part = t.expr(Expr::Machine {
            function: marked_async,
            part: MachinePart::Plain,
        });
        let machine = t.stmt(Stmt::Expr(part));
        let top = t
            .builder
            .add_stmt_list(&[def, declared, names, unused, asynced, machine]);
        let ast = t.builder.finish(top);
        let added = ast.exprs.len()
            + ast.pats.len()
            + ast.stmts.len()
            + ast.binders.len()
            + ast.args.len()
            + ast.ctors.len()
            + ast.loop_states.len()
            + ast.branches.len()
            + ast.field_pats.len();
        (ast, added)
    }

    #[test]
    fn children_reach_every_node_once_and_cover_every_kind() {
        let (ast, added) = every_kind();
        let mut seen = Vec::new();
        let mut kinds = BTreeSet::new();
        let mut stack: Vec<NodeId> = ast
            .stmt_list(ast.top)
            .iter()
            .rev()
            .map(|&id| NodeId::Stmt(id))
            .collect();
        while let Some(node) = stack.pop() {
            seen.push(node);
            kinds.insert(kind(&ast, node));
            let children: Vec<NodeId> = ast.children(node).collect();
            stack.extend(children.into_iter().rev());
        }
        let unique: BTreeSet<NodeId> = seen.iter().copied().collect();
        assert_eq!(unique.len(), seen.len(), "a node is the child of two");
        assert_eq!(seen.len(), added, "a node is the child of none");
        let expected: BTreeSet<&str> = KINDS.iter().copied().collect();
        assert_eq!(kinds, expected);
    }

    #[test]
    fn children_come_in_the_order_they_were_written() {
        let (ast, _) = every_kind();
        let Some(&def) = ast.stmt_list(ast.top).first() else {
            panic!("the file has no statement");
        };
        let Stmt::Def {
            ty: Some(ty),
            value: Some(value),
            ..
        } = *ast.stmt(def)
        else {
            panic!("the first statement is not the definition");
        };
        let children: Vec<NodeId> = ast.children(NodeId::Stmt(def)).collect();
        assert_eq!(children, vec![NodeId::Expr(ty), NodeId::Expr(value)]);
        // A function: its parameters, then its result, then its body.
        let children: Vec<&str> = ast
            .children(NodeId::Expr(value))
            .map(|node| kind(&ast, node))
            .collect();
        assert_eq!(children, vec!["binder", "type", "block"]);
        // A binder: its type, then its default.
        let Some(&NodeId::Binder(binder)) = ast
            .children(NodeId::Expr(value))
            .collect::<Vec<_>>()
            .first()
        else {
            panic!("the function has no parameter");
        };
        let children: Vec<&str> = ast
            .children(NodeId::Binder(binder))
            .map(|node| kind(&ast, node))
            .collect();
        assert_eq!(children, vec!["type", "hole"]);
    }

    #[test]
    fn the_arguments_of_attributes_come_before_the_parts_of_their_definition() {
        let mut interner = Interner::new();
        let mut builder = builder();
        let one = builder.add_expr(Expr::Number(interner.intern("1")), Span::new(9, 10));
        let value = builder.add_expr(Expr::Hole, Span::new(17, 18));
        let def = builder.add_stmt(
            Stmt::Def {
                is_pub: false,
                name: Ident::new(interner.intern("f"), Span::new(13, 14)),
                ty: None,
                value: Some(value),
            },
            Span::new(13, 19),
        );
        let args = builder.add_expr_list(&[one]);
        let attr = Attr {
            name: Ident::new(interner.intern("cold"), Span::new(2, 6)),
            args,
            span: Span::new(2, 11),
        };
        builder.add_attributes(def, &[attr], Span::new(0, 12));
        let top = builder.add_stmt_list(&[def]);
        let ast = builder.finish(top);
        assert_eq!(ast.attributes(def), &[attr]);
        assert_eq!(ast.attribute_list_span(def), Some(Span::new(0, 12)));
        let children: Vec<NodeId> = ast.children(NodeId::Stmt(def)).collect();
        assert_eq!(children, vec![NodeId::Expr(one), NodeId::Expr(value)]);
    }

    #[test]
    fn a_statement_written_without_attributes_has_none() {
        let mut builder = builder();
        let def = builder.add_stmt(Stmt::Error, Span::empty(0));
        let ast = builder.finish(Range::EMPTY);
        assert!(ast.attributes(def).is_empty());
    }
}
