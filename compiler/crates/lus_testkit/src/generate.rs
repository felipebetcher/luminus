//! Whole programs written from a seed, for the differential test.
//!
//! A program is a `main` that calls one function for each case, with the inputs
//! of the case as literals. A case calls functions of the shapes the backend
//! lowers: the operators and the externs of the integers at every width and
//! sign, their checked and wrapping forms, the three conversions, a `loop`, a
//! call in tail position, a cell written through its address and through a
//! copy of it, an array read through its address in a loop, a record given
//! back in place, a type of several constructors, a cell of the heap, a cell
//! of static memory, a cell of `alloca`, an array filled with `[e; n]`, held in
//! memory past 4096 leaves, an array constant in static data, the bytes of a
//! word, an address exposed and given back, the instructions of a sequential
//! cell, a function value and a key. The generator computes
//! what each call gives, and the case compares: it prints `case N` where a
//! value differs. `main` prints `done` at its end. A program that runs right
//! prints `done` alone, built with the facts of its proofs or without them, or
//! interpreted.
//!
//! Every program is one the checker accepts. An operator that owes a proof
//! stands under a test that gives it (`lang.md` 2.12), and an operation that
//! may not fit is the wrapping or the checked extern. No literal stands
//! where only another literal could give it a type (`lang.md` 2.11), and no
//! call has only literals for arguments, which would be a closed computation
//! (`lang.md` 2.15).

use std::fmt::Write as _;

/// A program and how many values its cases compare.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Generated {
    /// The text of the file, with `main`.
    pub text: String,
    /// How many `case N` lines it may print.
    pub cases: usize,
}

/// What a generated program prints when every value is the one computed.
pub const RIGHT: &str = "done\n";

/// The program of a seed. The same seed gives the same text.
pub fn program(seed: u64) -> Generated {
    let mut writer = Writer {
        rng: Rng(seed),
        top: String::new(),
        main: String::new(),
        cases: 0,
        funcs: Vec::new(),
        names: 0,
        params: Vec::new(),
    };
    writer.write_all();
    let mut text = String::new();
    let _ = writeln!(
        text,
        "// Written by the generator of programs, seed {seed}."
    );
    text.push_str(HEADER);
    text.push_str(&writer.top);
    text.push_str("main = function (host: Host(.Nil)) -> (host: Host(_) = _) {\n");
    text.push_str(&writer.main);
    text.push_str("    puts(text = \"done\");\n};\n");
    Generated {
        text,
        cases: writer.cases,
    }
}

/// What every program imports, and the helpers its cells use.
const HEADER: &str = "\
(Event, Host, puts, open_heap, close_heap) = std.effects;
(Pointer, Access, alloca) = std.memory;
memory = std.memory;
bytes = std.bytes;
(Mask, first) = std.invariant;
atomic = std.atomic;

Box = type { Box(p: Pointer(u64)) };

put = function (p: Pointer(u64), old: ghost u64 = _, w: Access(p, old) = _, value: u64) -> (w: Access(p, value) = _) {
    mutable p.dereference = value;
};

poke = function (
    p: ghost Pointer(u64) = _,
    old: ghost u64 = _,
    w: Access(p, old) = _,
    b: Pointer(Box),
    rb: Access(b, .Box(p), part = _) = _,
    value: u64,
) -> (w: Access(p, value) = _, rb = _) {
    q = b.p;
    mutable q.dereference = value;
};

take = function (at: Pointer(u64), v: ghost u64 = _, access: Access(at, v) = _) -> (got: u64, access: Access(at, .Uninitialized) = _) {
    (got = at.dereference)
};

larger = function (T: free Type = _, decidable_order: constant DecidableOrder(T) = _, a: T, b: T) -> T {
    match decidable_order.decide(a, b) {
        .Less { b }
        .Equal { b }
        .Greater { a }
    }
};

";

// ---- numbers ---------------------------------------------------------------

/// SplitMix64: small, and the same on every machine.
struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// A number in `0..count`, or 0 when `count` is 0.
    fn below(&mut self, count: u64) -> u64 {
        if count == 0 { 0 } else { self.next() % count }
    }

    /// An index into a list of `count` things.
    fn index(&mut self, len: usize) -> usize {
        usize::try_from(self.below(len as u64)).unwrap_or(0)
    }

    /// True `num` times in `den`.
    fn chance(&mut self, num: u64, den: u64) -> bool {
        self.below(den) < num
    }

    /// A number in `low..=high`, or `low` when the range is empty.
    fn between(&mut self, low: i128, high: i128) -> i128 {
        if high <= low {
            return low;
        }
        let span = u128::try_from(high - low).unwrap_or(u128::MAX);
        let wide = (u128::from(self.next()) << 64) | u128::from(self.next());
        let step = if span == u128::MAX {
            wide
        } else {
            wide % (span + 1)
        };
        low + i128::try_from(step).unwrap_or(0)
    }
}

/// An integer type of the machine (`lang.md` 2.11).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Int {
    signed: bool,
    bits: u32,
}

/// The eight integer types.
const INTS: [Int; 8] = [
    Int {
        signed: false,
        bits: 8,
    },
    Int {
        signed: false,
        bits: 16,
    },
    Int {
        signed: false,
        bits: 32,
    },
    Int {
        signed: false,
        bits: 64,
    },
    Int {
        signed: true,
        bits: 8,
    },
    Int {
        signed: true,
        bits: 16,
    },
    Int {
        signed: true,
        bits: 32,
    },
    Int {
        signed: true,
        bits: 64,
    },
];

/// `u64`, the type of a count and of a cell.
const U64: Int = Int {
    signed: false,
    bits: 64,
};

/// `u8`, the type of the number of a byte.
const U8: Int = Int {
    signed: false,
    bits: 8,
};

impl Int {
    fn name(self) -> String {
        format!("{}{}", if self.signed { 'i' } else { 'u' }, self.bits)
    }

    fn sign(self) -> &'static str {
        if self.signed { ".Signed" } else { ".Unsigned" }
    }

    fn width(self) -> String {
        format!(".Bits{}", self.bits)
    }

    fn min(self) -> i128 {
        if self.signed {
            -(1i128 << (self.bits - 1))
        } else {
            0
        }
    }

    fn max(self) -> i128 {
        if self.signed {
            (1i128 << (self.bits - 1)) - 1
        } else {
            (1i128 << self.bits) - 1
        }
    }

    fn mask(self) -> u128 {
        (1u128 << self.bits) - 1
    }

    /// The bits of a value: its residue modulo `2^bits`.
    fn pattern(self, value: i128) -> u128 {
        (value as u128) & self.mask()
    }

    /// The value of a pattern of bits.
    fn of_pattern(self, pattern: u128) -> i128 {
        let pattern = pattern & self.mask();
        let negative = self.signed && (pattern >> (self.bits - 1)) & 1 == 1;
        let value = i128::try_from(pattern).unwrap_or(0);
        if negative {
            value - (1i128 << self.bits)
        } else {
            value
        }
    }

    fn wrap(self, value: i128) -> i128 {
        self.of_pattern(self.pattern(value))
    }

    fn holds(self, value: i128) -> bool {
        self.min() <= value && value <= self.max()
    }

    /// True when every value of `other` is one of this type.
    fn holds_type(self, other: Int) -> bool {
        self.holds(other.min()) && self.holds(other.max())
    }

    /// A value of the type: small ones, the ends, and any.
    fn value(self, rng: &mut Rng) -> i128 {
        match rng.below(6) {
            0 => rng.between(0, 16.min(self.max())),
            1 => [self.min(), self.max(), self.min() + 1, self.max() - 1][rng.index(4)],
            2 if self.signed => rng.between(-16, 16),
            _ => self.of_pattern(u128::from(rng.next())),
        }
    }

    /// A value of the type that is not below zero, to stand as an operand.
    /// At a signed type it is below 5000: the equation of a wrapping
    /// operation by a larger literal makes the checker go deeper than it can
    /// at the next hole (LUS9002).
    fn operand(self, rng: &mut Rng) -> i128 {
        let most = if self.signed { 5000 } else { self.max() };
        if rng.chance(2, 3) {
            rng.between(0, 40.min(self.max()))
        } else {
            rng.between(0, most.min(self.max()))
        }
    }
}

// ---- functions over integers -------------------------------------------------

/// What a statement reads: a local or a literal.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Operand {
    Local(usize),
    Lit(i128),
}

/// The three wrapping and checked operations.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Arith {
    Add,
    Sub,
    Mul,
}

impl Arith {
    const ALL: [Arith; 3] = [Arith::Add, Arith::Sub, Arith::Mul];

    /// The extern's stem and the field of its result.
    fn names(self) -> (&'static str, &'static str) {
        match self {
            Arith::Add => ("sum", "sum"),
            Arith::Sub => ("difference", "difference"),
            Arith::Mul => ("product", "product"),
        }
    }

    fn exact(self, a: i128, b: i128) -> Option<i128> {
        match self {
            Arith::Add => a.checked_add(b),
            Arith::Sub => a.checked_sub(b),
            Arith::Mul => a.checked_mul(b),
        }
    }

    fn wrapped(self, ty: Int, a: i128, b: i128) -> i128 {
        let (a, b) = (ty.pattern(a), ty.pattern(b));
        let bits = match self {
            Arith::Add => a.wrapping_add(b),
            Arith::Sub => a.wrapping_sub(b),
            Arith::Mul => a.wrapping_mul(b),
        };
        ty.of_pattern(bits)
    }
}

/// A wrapping operation at this type. A product is unsigned only: the
/// equation of `wrapping_product` at a signed type in scope makes the checker go
/// deeper than it can at the next hole (LUS9002).
fn wrapping(rng: &mut Rng, ty: Int) -> Arith {
    let most = if ty.signed { 2 } else { 3 };
    Arith::ALL[rng.index(most)]
}

/// The three operations on bits, each a function of `fixed_integers.lus`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Bitwise {
    And,
    Or,
    Xor,
}

impl Bitwise {
    const ALL: [Bitwise; 3] = [Bitwise::And, Bitwise::Or, Bitwise::Xor];

    fn text(self) -> &'static str {
        match self {
            Bitwise::And => "and",
            Bitwise::Or => "or",
            Bitwise::Xor => "xor",
        }
    }

    fn apply(self, ty: Int, a: i128, b: i128) -> i128 {
        let (a, b) = (ty.pattern(a), ty.pattern(b));
        ty.of_pattern(match self {
            Bitwise::And => a & b,
            Bitwise::Or => a | b,
            Bitwise::Xor => a ^ b,
        })
    }
}

/// How a value goes to another integer type.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Conversion {
    /// `convert`: the target holds every value of the source.
    Exact,
    /// `wrapping_convert`: the bits, modulo the width.
    Wrap,
    /// `checked_convert`, and this value where it does not fit.
    Checked(Operand),
}

/// What one statement computes.
#[derive(Clone, PartialEq, Eq, Debug)]
enum Op {
    /// `wrapping_sum`, `wrapping_difference` or `wrapping_product`.
    Wrap(Arith, Operand, Operand),
    /// `and`, `or` or `xor`.
    Bits(Bitwise, Operand, Operand),
    /// `shift_left` or `shift_right` by a literal below the width.
    Shift { left: bool, x: Operand, count: u32 },
    /// `/` or `%` by a literal above zero.
    Divide { rem: bool, x: Operand, by: i128 },
    /// A `match` on `x < y` or on `x == y`.
    Select {
        equal: bool,
        x: Operand,
        y: Operand,
        yes: Operand,
        no: Operand,
    },
    /// Unsigned: `x + add` where `x < below`, `x` elsewhere.
    AddBelow { x: Operand, below: i128, add: i128 },
    /// Unsigned: `x * by` where `x < below`, `x` elsewhere.
    MulBelow { x: Operand, below: i128, by: i128 },
    /// Unsigned: `x` where `x < at`, `x - at` elsewhere.
    SubFrom { x: Operand, at: i128 },
    /// Signed: `x + add` where `low < x < high`, `x` elsewhere. `add` may be
    /// below zero, and is then a subtraction.
    AddBetween {
        x: Operand,
        low: i128,
        high: i128,
        add: i128,
    },
    /// Signed: `0 - x` where it fits, `x` elsewhere.
    Negate(Operand),
    /// `checked_sum`, `checked_difference` or `checked_product`, and this value where it
    /// does not fit.
    Checked(Arith, Operand, Operand, Operand),
    /// The value of `x` at another type.
    Convert(Conversion, Operand),
    /// A call of a function before this one.
    Call(usize, Vec<Operand>),
}

/// One statement: what it computes and the type of the local it binds.
#[derive(Clone, PartialEq, Eq, Debug)]
struct Stmt {
    ty: Int,
    op: Op,
}

/// A function over integers: its parameters, then one local for each
/// statement. It gives back its last local.
#[derive(Clone, PartialEq, Eq, Debug)]
struct IntFunc {
    name: String,
    params: Vec<Int>,
    stmts: Vec<Stmt>,
}

impl IntFunc {
    fn result(&self) -> Int {
        self.stmts
            .last()
            .map(|stmt| stmt.ty)
            .or_else(|| self.params.first().copied())
            .unwrap_or(U64)
    }

    fn local_ty(&self, at: usize) -> Int {
        match at.checked_sub(self.params.len()) {
            None => self.params.get(at).copied().unwrap_or(U64),
            Some(stmt) => self.stmts.get(stmt).map_or(U64, |stmt| stmt.ty),
        }
    }

    fn local_count(&self) -> usize {
        self.params.len() + self.stmts.len()
    }

    /// True when the value of a local is no `match` in the core: a
    /// parameter, a wrapping operation, an operation on bits, a shift, or a
    /// conversion that cannot fail.
    fn plain(&self, at: usize) -> bool {
        let Some(stmt) = at
            .checked_sub(self.params.len())
            .and_then(|stmt| self.stmts.get(stmt))
        else {
            return at < self.params.len();
        };
        matches!(
            stmt.op,
            Op::Wrap(..)
                | Op::Bits(..)
                | Op::Shift { .. }
                | Op::Convert(Conversion::Wrap | Conversion::Exact, _)
        )
    }
}

/// The name of a local: `x0` for a parameter, `v3` for a statement.
fn local_name(func: &IntFunc, at: usize) -> String {
    if at < func.params.len() {
        format!("x{at}")
    } else {
        format!("v{at}")
    }
}

/// What a function gives on these arguments.
fn eval(funcs: &[IntFunc], index: usize, args: &[i128]) -> i128 {
    let Some(func) = funcs.get(index) else {
        return 0;
    };
    let mut values: Vec<i128> = args.to_vec();
    for stmt in &func.stmts {
        let get = |operand: Operand| match operand {
            Operand::Local(at) => values.get(at).copied().unwrap_or(0),
            Operand::Lit(value) => value,
        };
        let ty = stmt.ty;
        let value = match &stmt.op {
            Op::Wrap(arith, a, b) => arith.wrapped(ty, get(*a), get(*b)),
            Op::Bits(bits, a, b) => bits.apply(ty, get(*a), get(*b)),
            Op::Shift { left, x, count } => {
                let x = get(*x);
                if *left {
                    ty.of_pattern(ty.pattern(x) << count)
                } else if ty.signed {
                    x >> count
                } else {
                    ty.of_pattern(ty.pattern(x) >> count)
                }
            }
            Op::Divide { rem, x, by } => {
                let x = get(*x);
                if *rem { x % by } else { x / by }
            }
            Op::Select {
                equal,
                x,
                y,
                yes,
                no,
            } => {
                let holds = if *equal {
                    get(*x) == get(*y)
                } else {
                    get(*x) < get(*y)
                };
                get(if holds { *yes } else { *no })
            }
            Op::AddBelow { x, below, add } => {
                let x = get(*x);
                if x < *below { x + add } else { x }
            }
            Op::MulBelow { x, below, by } => {
                let x = get(*x);
                if x < *below { x * by } else { x }
            }
            Op::SubFrom { x, at } => {
                let x = get(*x);
                if x < *at { x } else { x - at }
            }
            Op::AddBetween { x, low, high, add } => {
                let x = get(*x);
                if x < *high && *low < x { x + add } else { x }
            }
            Op::Negate(x) => {
                let x = get(*x);
                if ty.holds(-x) { -x } else { x }
            }
            Op::Checked(arith, a, b, fallback) => match arith.exact(get(*a), get(*b)) {
                Some(value) if ty.holds(value) => value,
                _ => get(*fallback),
            },
            Op::Convert(conversion, x) => {
                let x = get(*x);
                match conversion {
                    Conversion::Exact => x,
                    Conversion::Wrap => ty.wrap(x),
                    Conversion::Checked(fallback) => {
                        if ty.holds(x) {
                            x
                        } else {
                            get(*fallback)
                        }
                    }
                }
            }
            Op::Call(callee, call_args) => {
                let call_args: Vec<i128> = call_args.iter().map(|arg| get(*arg)).collect();
                eval(funcs, *callee, &call_args)
            }
        };
        values.push(value);
    }
    values.last().copied().unwrap_or(0)
}

/// Builds the body of a function over integers.
struct Body<'a> {
    rng: &'a mut Rng,
    func: IntFunc,
    /// The functions it may call.
    callable: &'a [IntFunc],
    /// The type most of its statements take.
    home: Int,
}

impl Body<'_> {
    /// A local of this type, the later ones more often, or none.
    fn local_of(&mut self, ty: Int) -> Option<usize> {
        let found: Vec<usize> = (0..self.func.local_count())
            .filter(|at| self.func.local_ty(*at) == ty)
            .collect();
        if found.is_empty() {
            return None;
        }
        // Half the time the last of them, so that values flow on.
        if self.rng.chance(1, 2) {
            return found.last().copied();
        }
        found.get(self.rng.index(found.len())).copied()
    }

    /// A local of this type whose value is no `match`, made from a parameter
    /// where there is none. An exact operator, a test and a call stand as a
    /// `match` in the core, and the fact of a test on one of them is not
    /// found for the operator under it.
    fn plain_of(&mut self, ty: Int) -> Operand {
        let found: Vec<usize> = (0..self.func.local_count())
            .filter(|at| self.func.local_ty(*at) == ty && self.func.plain(*at))
            .collect();
        if let Some(at) = found.get(self.rng.index(found.len())) {
            return Operand::Local(*at);
        }
        let from = self.rng.index(self.func.params.len());
        let op = self.conversion_to(ty, from);
        self.push(ty, op);
        Operand::Local(self.func.local_count() - 1)
    }

    /// A conversion of a local to `ty`. To a signed type it is no wrapping
    /// one: a signed operation on the value of `wrapping_convert`, and then a
    /// hole, is LUS7001, the kernel reading another problem.
    fn conversion_to(&mut self, ty: Int, from: usize) -> Op {
        let x = Operand::Local(from);
        if !ty.signed {
            return Op::Convert(Conversion::Wrap, x);
        }
        if ty.holds_type(self.func.local_ty(from)) {
            return Op::Convert(Conversion::Exact, x);
        }
        Op::Convert(Conversion::Checked(Operand::Lit(ty.operand(self.rng))), x)
    }

    /// A parameter of this type, or none.
    fn param_of(&mut self, ty: Int) -> Option<Operand> {
        let found: Vec<usize> = (0..self.func.params.len())
            .filter(|at| self.func.local_ty(*at) == ty)
            .collect();
        found
            .get(self.rng.index(found.len()))
            .map(|at| Operand::Local(*at))
    }

    /// An operand of this type: a local, or a literal that is not below zero.
    fn operand_of(&mut self, ty: Int) -> Operand {
        if self.rng.chance(2, 3)
            && let Some(at) = self.local_of(ty)
        {
            return Operand::Local(at);
        }
        Operand::Lit(ty.operand(self.rng))
    }

    /// A local of this type, made by a conversion where there is none.
    fn name_of(&mut self, ty: Int) -> Operand {
        if let Some(at) = self.local_of(ty) {
            return Operand::Local(at);
        }
        let from = self.rng.index(self.func.local_count());
        let op = self.conversion_to(ty, from);
        self.push(ty, op);
        Operand::Local(self.func.local_count() - 1)
    }

    fn push(&mut self, ty: Int, op: Op) {
        self.func.stmts.push(Stmt { ty, op });
    }

    /// The type of the next statement: mostly the one of the function.
    fn next_ty(&mut self) -> Int {
        if self.rng.chance(2, 3) {
            self.home
        } else {
            INTS[self.rng.index(INTS.len())]
        }
    }

    /// One more statement.
    fn statement(&mut self) {
        let ty = self.next_ty();
        let op = match self.rng.below(12) {
            0 | 1 if ty.signed => match self.param_of(ty) {
                // At a signed type a wrapping operation takes parameters and
                // literals: its equation over the value of a conversion makes
                // the kernel read another problem at the next hole (LUS7001).
                Some(a) => {
                    let b = match self.param_of(ty) {
                        Some(b) if self.rng.chance(1, 2) => b,
                        _ => Operand::Lit(ty.operand(self.rng)),
                    };
                    Op::Wrap(wrapping(self.rng, ty), a, b)
                }
                None => {
                    let a = self.name_of(ty);
                    Op::Bits(Bitwise::Xor, a, self.operand_of(ty))
                }
            },
            0 | 1 => {
                let arith = wrapping(self.rng, ty);
                let a = self.name_of(ty);
                Op::Wrap(arith, a, self.operand_of(ty))
            }
            2 => {
                let bits = Bitwise::ALL[self.rng.index(3)];
                let a = self.name_of(ty);
                Op::Bits(bits, a, self.operand_of(ty))
            }
            3 => {
                let x = self.name_of(ty);
                let count = u32::try_from(self.rng.below(u64::from(ty.bits))).unwrap_or(0);
                Op::Shift {
                    left: self.rng.chance(1, 2),
                    x,
                    count,
                }
            }
            4 => {
                let x = self.name_of(ty);
                let by = self.rng.between(1, 40.min(ty.max()));
                Op::Divide {
                    rem: self.rng.chance(1, 2),
                    x,
                    by,
                }
            }
            5 => {
                let on = if self.rng.chance(1, 2) {
                    ty
                } else {
                    INTS[self.rng.index(INTS.len())]
                };
                let x = self.name_of(on);
                let y = self.operand_of(on);
                let (yes, no) = (self.operand_of(ty), self.operand_of(ty));
                Op::Select {
                    equal: self.rng.chance(1, 3),
                    x,
                    y,
                    yes,
                    no,
                }
            }
            6 | 7 => self.guarded(ty),
            8 => {
                let arith = Arith::ALL[self.rng.index(3)];
                let a = self.name_of(ty);
                let (b, fallback) = (self.operand_of(ty), self.operand_of(ty));
                Op::Checked(arith, a, b, fallback)
            }
            9 => {
                let from = INTS[self.rng.index(INTS.len())];
                let x = self.name_of(from);
                let conversion = match self.rng.below(3) {
                    0 if ty != from && ty.holds_type(from) => Conversion::Exact,
                    2 if !ty.signed => Conversion::Wrap,
                    _ => Conversion::Checked(self.operand_of(ty)),
                };
                Op::Convert(conversion, x)
            }
            _ => match self.call() {
                Some((callee, args, result)) => {
                    self.push(result, Op::Call(callee, args));
                    return;
                }
                None => {
                    let a = self.name_of(ty);
                    Op::Wrap(Arith::Add, a, self.operand_of(ty))
                }
            },
        };
        self.push(ty, op);
    }

    /// An operator that owes a proof, under the test that gives it.
    fn guarded(&mut self, ty: Int) -> Op {
        let x = self.plain_of(ty);
        if ty.signed {
            if self.rng.chance(1, 4) {
                return Op::Negate(x);
            }
            let low = self.rng.between(ty.min(), ty.max() - 2);
            let high = self.rng.between(low + 2, ty.max());
            // `low < x < high`, so `x + add` fits when `high - 1 + add` and
            // `low + 1 + add` do. The literal is written as a number of the
            // type that is not below zero, after `+` or `-`.
            let least = (ty.min() - (low + 1)).max(-ty.max());
            let most = (ty.max() - (high - 1)).min(ty.max());
            let add = self.rng.between(least, most);
            return Op::AddBetween { x, low, high, add };
        }
        match self.rng.below(3) {
            0 => {
                let below = self.rng.between(1, ty.max());
                let add = self.rng.between(0, ty.max() - (below - 1));
                Op::AddBelow { x, below, add }
            }
            1 => {
                let below = self.rng.between(1, 1000.min(ty.max()));
                let most = ty.max() / (below - 1).max(1);
                let by = self.rng.between(0, most.min(1000));
                Op::MulBelow { x, below, by }
            }
            _ => Op::SubFrom {
                x,
                at: self.rng.between(0, ty.max()),
            },
        }
    }

    /// A call of a function before this one, with an argument of each type it
    /// takes and at least one local among them.
    fn call(&mut self) -> Option<(usize, Vec<Operand>, Int)> {
        if self.callable.is_empty() {
            return None;
        }
        let callee = self.rng.index(self.callable.len());
        let target = self.callable.get(callee)?;
        let (params, result) = (target.params.clone(), target.result());
        let mut args: Vec<Operand> = params.iter().map(|ty| self.operand_of(*ty)).collect();
        if !args.iter().any(|arg| matches!(arg, Operand::Local(_))) {
            let first = params.first().copied().unwrap_or(U64);
            let name = self.name_of(first);
            if let Some(slot) = args.first_mut() {
                *slot = name;
            }
        }
        Some((callee, args, result))
    }
}

/// The text of an operand.
fn operand_text(func: &IntFunc, operand: Operand) -> String {
    match operand {
        Operand::Local(at) => local_name(func, at),
        Operand::Lit(value) => value.to_string(),
    }
}

/// The text of a function over integers.
fn int_func_text(funcs: &[IntFunc], func: &IntFunc) -> String {
    let mut out = String::new();
    let params: Vec<String> = func
        .params
        .iter()
        .enumerate()
        .map(|(at, ty)| format!("x{at}: {}", ty.name()))
        .collect();
    let _ = writeln!(
        out,
        "{} = function ({}) -> {} {{",
        func.name,
        params.join(", "),
        func.result().name()
    );
    for (index, stmt) in func.stmts.iter().enumerate() {
        let at = func.params.len() + index;
        let name = local_name(func, at);
        let ty = stmt.ty.name();
        let o = |operand: Operand| operand_text(func, operand);
        match &stmt.op {
            Op::Wrap(arith, a, b) => {
                let (stem, field) = arith.names();
                let _ = writeln!(
                    out,
                    "    ({field} = {name}) = wrapping_{stem}(a = {}, b = {});",
                    o(*a),
                    o(*b)
                );
            }
            Op::Bits(bits, a, b) => {
                let _ = writeln!(
                    out,
                    "    {name}: {ty} = {}(a = {}, b = {}).result;",
                    bits.text(),
                    o(*a),
                    o(*b)
                );
            }
            Op::Shift { left, x, count } => {
                let shift = if *left { "shift_left" } else { "shift_right" };
                let _ = writeln!(
                    out,
                    "    {name}: {ty} = {shift}(a = {}, b = {count}).result;",
                    o(*x)
                );
            }
            Op::Divide { rem, x, by } => {
                let divide = if *rem { "%" } else { "/" };
                let _ = writeln!(out, "    {name}: {ty} = {{ {} {divide} {by} }};", o(*x));
            }
            Op::Select {
                equal,
                x,
                y,
                yes,
                no,
            } => {
                let test = if *equal { "==" } else { "<" };
                let _ = writeln!(
                    out,
                    "    {name}: {ty} = match {} {test} {} {{ .Yes {{ {} }} .No {{ {} }} }};",
                    o(*x),
                    o(*y),
                    o(*yes),
                    o(*no)
                );
            }
            Op::AddBelow { x, below, add } => {
                let x = o(*x);
                let _ = writeln!(
                    out,
                    "    {name}: {ty} = match {x} < {below} {{ .Yes {{ {x} + {add} }} .No {{ {x} }} }};"
                );
            }
            Op::MulBelow { x, below, by } => {
                let x = o(*x);
                let _ = writeln!(
                    out,
                    "    {name}: {ty} = match {x} < {below} {{ .Yes {{ {x} * {by} }} .No {{ {x} }} }};"
                );
            }
            Op::SubFrom { x, at } => {
                let x = o(*x);
                let _ = writeln!(
                    out,
                    "    {name}: {ty} = match {x} < {at} {{ .Yes {{ {x} }} .No {{ {x} - {at} }} }};"
                );
            }
            Op::AddBetween { x, low, high, add } => {
                let x = o(*x);
                let step = if *add < 0 {
                    format!("{x} - {}", -add)
                } else {
                    format!("{x} + {add}")
                };
                // A bound below zero is a typed binding, since a literal
                // beside a test takes no type from it.
                let _ = writeln!(out, "    low{at}: {ty} = {low};");
                let _ = writeln!(out, "    high{at}: {ty} = {high};");
                let _ = writeln!(out, "    {name}: {ty} = match {x} < high{at} {{");
                let _ = writeln!(out, "        .Yes {{");
                let _ = writeln!(
                    out,
                    "            match low{at} < {x} {{ .Yes {{ {step} }} .No {{ {x} }} }}"
                );
                let _ = writeln!(out, "        }}");
                let _ = writeln!(out, "        .No {{ {x} }}");
                let _ = writeln!(out, "    }};");
            }
            Op::Negate(x) => {
                let x = o(*x);
                let low = stmt.ty.min();
                let _ = writeln!(out, "    {name}: {ty} = match {x} < 0 {{");
                let _ = writeln!(out, "        .Yes {{");
                let _ = writeln!(out, "            low{at}: {ty} = {low};");
                let _ = writeln!(
                    out,
                    "            match low{at} < {x} {{ .Yes {{ 0 - {x} }} .No {{ {x} }} }}"
                );
                let _ = writeln!(out, "        }}");
                let _ = writeln!(out, "        .No {{ 0 - {x} }}");
                let _ = writeln!(out, "    }};");
            }
            Op::Checked(arith, a, b, fallback) => {
                let (stem, field) = arith.names();
                let _ = writeln!(
                    out,
                    "    {name}: {ty} = match checked_{stem}(a = {}, b = {}) {{",
                    o(*a),
                    o(*b)
                );
                let _ = writeln!(out, "        .Ok(value = ({field} = s{at})) {{ s{at} }}");
                let _ = writeln!(out, "        .Error {{ {} }}", o(*fallback));
                let _ = writeln!(out, "    }};");
            }
            Op::Convert(conversion, x) => {
                let x = o(*x);
                let (sign, width) = (stmt.ty.sign(), stmt.ty.width());
                match conversion {
                    Conversion::Exact => {
                        let _ = writeln!(
                            out,
                            "    (to = {name}) = convert(x = {x}, sign = {sign}, width = {width});"
                        );
                    }
                    Conversion::Wrap => {
                        let _ = writeln!(
                            out,
                            "    (to = {name}) = wrapping_convert(sign = {sign}, width = {width}, x = {x});"
                        );
                    }
                    Conversion::Checked(fallback) => {
                        let _ = writeln!(
                            out,
                            "    {name}: {ty} = match checked_convert(sign = {sign}, width = {width}, x = {x}) {{"
                        );
                        let _ = writeln!(out, "        .Some(value = (to = t{at})) {{ t{at} }}");
                        let _ = writeln!(out, "        .None {{ {} }}", o(*fallback));
                        let _ = writeln!(out, "    }};");
                    }
                }
            }
            Op::Call(callee, args) => {
                let callee_name = funcs.get(*callee).map_or("", |f| f.name.as_str());
                let args: Vec<String> = args
                    .iter()
                    .enumerate()
                    .map(|(place, arg)| {
                        // A bare name fills the binder of its name.
                        let text = o(*arg);
                        if text == format!("x{place}") {
                            text
                        } else {
                            format!("x{place} = {text}")
                        }
                    })
                    .collect();
                let _ = writeln!(out, "    {name} = {callee_name}({});", args.join(", "));
            }
        }
    }
    let last = local_name(func, func.local_count().saturating_sub(1));
    let _ = writeln!(out, "    {last}\n}};\n");
    out
}

// ---- the program -------------------------------------------------------------

/// What writes one program.
struct Writer {
    rng: Rng,
    /// The definitions above `main`.
    top: String,
    /// The statements of the case being written, and of `main` between
    /// two cases.
    main: String,
    /// How many values the cases compare.
    cases: usize,
    /// The functions over integers written so far.
    funcs: Vec<IntFunc>,
    /// How many names were made, for the next one.
    names: usize,
    /// The parameters of the case being written: a name, a type and the
    /// value `main` gives it.
    params: Vec<(String, Int, i128)>,
}

impl Writer {
    fn fresh(&mut self, stem: &str) -> String {
        self.names += 1;
        format!("{stem}{}", self.names)
    }

    /// The case compares a value with the one computed, and says which
    /// case differs.
    fn compare(&mut self, got: &str, ty: Int, expected: i128) {
        let case = self.cases;
        self.cases += 1;
        let _ = writeln!(
            self.main,
            "    match {got} == {} {{ .Yes {{ }} .No {{ puts(text = \"case {case}\"); }} }};",
            ty.wrap(expected)
        );
    }

    /// Parameters of the case being written that take these values, and
    /// the name of each. The case is checked with its parameters unknown, so
    /// no call in it is a computation the checker would run (`lang.md`
    /// 2.15); `main` gives the values as literals.
    fn inputs(&mut self, ty: Int, values: &[i128]) -> Vec<String> {
        let mut names = Vec::with_capacity(values.len());
        for value in values {
            let name = self.fresh("in");
            self.params.push((name.clone(), ty, *value));
            names.push(name);
        }
        names
    }

    /// Every case of the program: four to seven functions over integers,
    /// one case of each other shape, and sometimes a second loop and cell.
    fn write_all(&mut self) {
        let ints = usize::try_from(self.rng.between(4, 7)).unwrap_or(4);
        let mut shapes: Vec<u8> = vec![0; ints];
        shapes.extend([1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]);
        if self.rng.chance(1, 2) {
            shapes.extend([1, 2]);
        }
        for shape in shapes {
            // Every case is a function of its own that `main` calls with the
            // values of its parameters: the goal of a hole binds every local
            // of its site, so a long `main` would make each one slower.
            let before = std::mem::take(&mut self.main);
            // What a case takes beside `host` and its values, and gives back
            // beside `host`.
            let mut tokens: Option<(String, String)> = None;
            match shape {
                0 => self.int_case(),
                1 => self.loop_case(),
                2 => self.cell_case(),
                3 => self.scan_case(),
                4 => self.record_case(),
                5 => self.variant_case(),
                6 => self.heap_case(),
                7 => tokens = Some(self.static_case()),
                9 => self.fill_case(),
                10 => tokens = Some(self.seq_case()),
                11 => self.bytes_case(),
                12 => self.tail_case(),
                13 => self.constant_case(),
                14 => self.alloca_case(),
                15 => self.exposed_case(),
                _ => {
                    self.apply_case();
                    self.key_case();
                }
            }
            let body = std::mem::replace(&mut self.main, before);
            let params = std::mem::take(&mut self.params);
            let name = self.fresh("test");
            let mut binders = vec!["done: List(Event) = _, host: Host(done) = _".to_string()];
            let mut args = Vec::new();
            for (param, ty, value) in &params {
                binders.push(format!("{param}: {}", ty.name()));
                args.push(format!("{param} = {value}"));
            }
            let mut result = "host: Host(append(_, done)) = _".to_string();
            if let Some((taken, given)) = tokens {
                binders.push(taken);
                result.push_str(", ");
                result.push_str(&given);
            }
            let head = binders.join(", ");
            let _ = writeln!(
                self.top,
                "{name} = function ({head}) -> ({result}) {{\n{body}}};\n"
            );
            let _ = writeln!(self.main, "    {name}({});", args.join(", "));
        }
    }

    /// A function over integers that gives back a value of `result`, when
    /// that is said.
    fn int_function(&mut self, params: Vec<Int>, home: Int, result: Option<Int>) -> usize {
        let name = self.fresh("f");
        let count = self.rng.between(2, 6);
        let mut body = Body {
            rng: &mut self.rng,
            func: IntFunc {
                name,
                params,
                stmts: Vec::new(),
            },
            callable: &self.funcs,
            home,
        };
        for _ in 0..count {
            body.statement();
        }
        if let Some(result) = result
            && body.func.result() != result
        {
            let last = body.func.local_count() - 1;
            let op = body.conversion_to(result, last);
            body.push(result, op);
        }
        let func = body.func;
        self.top.push_str(&int_func_text(&self.funcs, &func));
        self.funcs.push(func);
        self.funcs.len() - 1
    }

    fn int_case(&mut self) {
        let home = INTS[self.rng.index(INTS.len())];
        let mut params = vec![home];
        for _ in 0..self.rng.below(3) {
            params.push(if self.rng.chance(1, 2) {
                home
            } else {
                INTS[self.rng.index(INTS.len())]
            });
        }
        let index = self.int_function(params.clone(), home, None);
        let values: Vec<i128> = params.iter().map(|ty| ty.value(&mut self.rng)).collect();
        let mut args = Vec::new();
        for (place, (ty, value)) in params.iter().zip(&values).enumerate() {
            let cell = self.inputs(*ty, &[*value]);
            args.push(format!("x{place} = {}", cell.join("")));
        }
        let Some(func) = self.funcs.get(index) else {
            return;
        };
        let (name, result) = (func.name.clone(), func.result());
        let expected = eval(&self.funcs, index, &values);
        let got = format!("{name}({})", args.join(", "));
        self.compare(&got, result, expected);
    }

    /// A `loop` in tail position: a count of turns, and a state that each
    /// turn changes with one or two operations.
    fn loop_case(&mut self) {
        let ty = INTS[self.rng.index(INTS.len())];
        let name = self.fresh("l");
        let turns = self.rng.between(0, 40);
        let steps = self.rng.between(1, 3);
        let mut early = self.rng.chance(1, 3);
        let mut body = String::new();
        let mut ops: Vec<(u8, i128)> = Vec::new();
        let mut last = "accessible".to_string();
        for step in 0..steps {
            let mut kind = u8::try_from(self.rng.below(5)).unwrap_or(0);
            if kind == 2 && ty.signed {
                kind = 0;
            }
            let by = if self.rng.chance(1, 2) {
                None
            } else {
                Some(ty.operand(&mut self.rng))
            };
            let by_text = by.map_or_else(|| "x1".to_string(), |value| value.to_string());
            let next = format!("t{step}");
            match kind {
                0..=2 => {
                    let arith = Arith::ALL[usize::from(kind)];
                    let (stem, field) = arith.names();
                    let _ = writeln!(
                        body,
                        "        ({field} = {next}) = wrapping_{stem}(a = {last}, b = {by_text});"
                    );
                }
                3 => {
                    let _ = writeln!(
                        body,
                        "        {next}: {} = xor(a = {last}, b = {by_text}).result;",
                        ty.name()
                    );
                }
                _ => {
                    let _ = writeln!(
                        body,
                        "        {next}: {} = or(a = {last}, b = {by_text}).result;",
                        ty.name()
                    );
                }
            }
            ops.push((kind, by.unwrap_or(i128::MIN)));
            last = next;
        }
        // A loop that leaves early on a test of a product is LUS9003 in the
        // search for its measure.
        if ops.iter().any(|(kind, _)| *kind == 2) {
            early = false;
        }
        let ty_name = ty.name();
        let mut text = String::new();
        let _ = writeln!(
            text,
            "{name} = function (x0: {ty_name}, x1: {ty_name}) -> {ty_name} {{"
        );
        let _ = writeln!(text, "    loop (i: u64 = 0, accessible: {ty_name} = x0) {{");
        let _ = writeln!(
            text,
            "        .Yes = i < {turns} else {{ .No {{ accessible }} }};"
        );
        text.push_str(&body);
        if early {
            let _ = writeln!(
                text,
                "        match {last} == x1 {{ .Yes {{ {last} }} .No {{ self(i = i + 1, accessible = {last}) }} }}"
            );
        } else {
            let _ = writeln!(text, "        self(i = i + 1, accessible = {last})");
        }
        let _ = writeln!(text, "    }}\n}};\n");
        self.top.push_str(&text);
        let (start, other) = (ty.value(&mut self.rng), ty.value(&mut self.rng));
        let mut acc = start;
        for _ in 0..turns {
            let mut value = acc;
            for (kind, by) in &ops {
                let by = if *by == i128::MIN { other } else { *by };
                value = match kind {
                    0..=2 => Arith::ALL[usize::from(*kind)].wrapped(ty, value, by),
                    3 => Bitwise::Xor.apply(ty, value, by),
                    _ => Bitwise::Or.apply(ty, value, by),
                };
            }
            acc = value;
            if early && value == other {
                break;
            }
        }
        let cells = self.inputs(ty, &[start, other]);
        let got = format!("{name}(x0 = {}, x1 = {})", cells[0], cells[1]);
        self.compare(&got, ty, acc);
    }

    /// A cell written and read through its address, and written through a
    /// copy of the address that a record holds, which no fact of `p` may
    /// hide (`lang.md` 5).
    fn cell_case(&mut self) {
        let name = self.fresh("c");
        let through_copy = self.rng.chance(2, 3);
        let values: Vec<i128> = (0..3).map(|_| U64.value(&mut self.rng)).collect();
        let start = U64.value(&mut self.rng);
        let names = ["x", "y", "z"];
        let mut cell = start;
        let mut got = values[0];
        let mut last: Option<usize> = None;
        let mut body = String::new();
        let mut acc = "x".to_string();
        let steps = self.rng.between(2, 8);
        for step in 0..steps {
            let kind = self.rng.below(if through_copy { 4 } else { 3 });
            let which = self.rng.index(3);
            let value = values[which];
            match kind {
                0 => {
                    let _ = writeln!(body, "    mutable p.dereference = {};", names[which]);
                    cell = value;
                    last = Some(which);
                }
                1 => {
                    let _ = writeln!(body, "    put(p, value = {});", names[which]);
                    cell = value;
                    last = Some(which);
                }
                2 => {
                    let _ = writeln!(body, "    r{step} = p.dereference;");
                    let _ = writeln!(
                        body,
                        "    (product = h{step}) = wrapping_product(a = {acc}, b = 31);"
                    );
                    let _ = writeln!(
                        body,
                        "    (sum = g{step}) = wrapping_sum(a = h{step}, b = r{step});"
                    );
                    got = U64.wrap(U64.wrap(got * 31) + cell);
                    acc = format!("g{step}");
                }
                _ => {
                    let _ = writeln!(body, "    poke(b, value = {});", names[which]);
                    cell = value;
                    last = Some(which);
                }
            }
        }
        // The content the access comes back with is what was written last.
        let last = match last {
            Some(which) => names[which].to_string(),
            None => {
                let _ = writeln!(body, "    mutable p.dereference = z;");
                cell = values[2];
                "z".to_string()
            }
        };
        let copy_params = if through_copy {
            ", b: Pointer(Box), rb: Access(b, .Box(p), part = _) = _"
        } else {
            ""
        };
        let copy_result = if through_copy { ", rb = _" } else { "" };
        let _ = writeln!(
            self.top,
            "{name} = function (p: Pointer(u64), old: ghost u64 = _, w: Access(p, old) = _{copy_params}, x: u64, y: u64, z: u64)\n    -> (got: u64, w: Access(p, {last}) = _{copy_result}) {{"
        );
        self.top.push_str(&body);
        let _ = writeln!(self.top, "    (got = {acc})\n}};\n");
        let at = self.fresh("cell");
        let _ = writeln!(self.main, "    {at}: u64 = {start};");
        let copy_arg = if through_copy {
            let boxed = self.fresh("box");
            let _ = writeln!(self.main, "    {boxed}: Box = .Box(p = {at}.pointer);");
            format!(", b = {boxed}.pointer")
        } else {
            String::new()
        };
        let cells = self.inputs(U64, &values);
        let result = self.fresh("got");
        let _ = writeln!(
            self.main,
            "    (got = {result}) = {name}(p = {at}.pointer{copy_arg}, x = {}, y = {}, z = {});",
            cells[0], cells[1], cells[2]
        );
        self.compare(&result, U64, got);
        self.compare(&at, U64, cell);
    }

    /// An array of the frame read through its address in a loop, with the
    /// part of the access a read takes and gives back (`lang.md` 2.10).
    fn scan_case(&mut self) {
        let ty = INTS[self.rng.index(INTS.len())];
        let ty_name = ty.name();
        let name = self.fresh("s");
        let kind = self.rng.below(if ty.signed { 2 } else { 3 });
        let step = match kind {
            0 => "(sum = next) = wrapping_sum(a = total, b = values[i]);".to_string(),
            1 => format!("next: {ty_name} = {{ xor(a = total, b = values[i]).result }};"),
            _ => "(product = scaled) = wrapping_product(a = total, b = 3);\n        (sum = next) = wrapping_sum(a = scaled, b = values[i]);".to_string(),
        };
        let _ = writeln!(
            self.top,
            "{name} = function (
    n: Natural = _,
    items: List({ty_name}) = _,
    values: Pointer(Array({ty_name}, n)),
    long: length(items) == n = _,
    read: Access(values, items) = _,
    count: u64,
    count_ok: count == n = _,
    seed: {ty_name},
) -> (total: {ty_name}, read = _) {{
    loop (i: u64 = 0, total: {ty_name} = seed) {{
        .Yes = i < count else {{ .No {{ (total) }} }};
        {step}
        self(i = i + 1, total = next)
    }}
}};
"
        );
        let length = usize::try_from(self.rng.between(1, 12)).unwrap_or(1);
        let items: Vec<i128> = (0..length).map(|_| ty.value(&mut self.rng)).collect();
        let seed = ty.value(&mut self.rng);
        let mut total = seed;
        for item in &items {
            total = match kind {
                0 => Arith::Add.wrapped(ty, total, *item),
                1 => Bitwise::Xor.apply(ty, total, *item),
                _ => Arith::Add.wrapped(ty, Arith::Mul.wrapped(ty, total, 3), *item),
            };
        }
        let data = self.fresh("data");
        let list: Vec<String> = items.iter().map(ToString::to_string).collect();
        let _ = writeln!(
            self.main,
            "    {data}: Array({ty_name}, {length}) = [{}];",
            list.join(", ")
        );
        let cells = self.inputs(ty, &[seed]);
        let result = self.fresh("total");
        let _ = writeln!(
            self.main,
            "    (total = {result}) = {name}(values = {data}.pointer, count = {length}, seed = {});",
            cells[0]
        );
        self.compare(&result, ty, total);
    }

    /// A record taken and given back in place: its fields moved among
    /// themselves, one of them added to (`lang.md` 5).
    fn record_case(&mut self) {
        let record = self.fresh("R");
        let name = self.fresh("r");
        let count = usize::try_from(self.rng.between(2, 5)).unwrap_or(2);
        let tys: Vec<Int> = (0..count)
            .map(|_| INTS[self.rng.index(INTS.len())])
            .collect();
        let fields: Vec<String> = tys
            .iter()
            .enumerate()
            .map(|(at, ty)| format!("f{at}: {}", ty.name()))
            .collect();
        let _ = writeln!(
            self.top,
            "{record} = type {{ {record}({}) }};\n",
            fields.join(", ")
        );
        let changed = self.rng.index(count);
        let ty = tys[changed];
        // Each field takes the value of a field of its type.
        let sources: Vec<usize> = (0..count)
            .map(|at| {
                let same: Vec<usize> = (0..count).filter(|other| tys[*other] == tys[at]).collect();
                same.get(self.rng.index(same.len())).copied().unwrap_or(at)
            })
            .collect();
        let names: Vec<String> = (0..count).map(|at| format!("f{at}")).collect();
        let built: Vec<String> = (0..count)
            .map(|at| {
                if at == changed {
                    format!("f{at} = n")
                } else if sources[at] == at {
                    // A bare name fills the binder of its name.
                    format!("f{at}")
                } else {
                    format!("f{at} = f{}", sources[at])
                }
            })
            .collect();
        let _ = writeln!(
            self.top,
            "{name} = function (r: {record}, k: u64) -> (r: {record}) {{
    .{record}({}) = r;
    (to = kk) = wrapping_convert(sign = {}, width = {}, x = k);
    (sum = n) = wrapping_sum(a = f{}, b = kk);
    (r = .{record}({}))
}};
",
            names.join(", "),
            ty.sign(),
            ty.width(),
            sources[changed],
            built.join(", ")
        );
        let values: Vec<i128> = tys.iter().map(|ty| ty.value(&mut self.rng)).collect();
        let k = U64.value(&mut self.rng);
        let given = self.fresh("rec");
        let mut literal = Vec::with_capacity(count);
        for (at, (ty, value)) in tys.iter().zip(&values).enumerate() {
            let cell = self.inputs(*ty, &[*value]);
            literal.push(format!("f{at} = {}", cell[0]));
        }
        let _ = writeln!(
            self.main,
            "    {given}: {record} = .{record}({});",
            literal.join(", ")
        );
        let cells = self.inputs(U64, &[k]);
        let out = self.fresh("out");
        let _ = writeln!(
            self.main,
            "    (r = {out}) = {name}(r = {given}, k = {});",
            cells[0]
        );
        let parts: Vec<String> = (0..count).map(|at| format!("f{at} = {out}_{at}")).collect();
        let _ = writeln!(self.main, "    .{record}({}) = {out};", parts.join(", "));
        for at in 0..count {
            let expected = if at == changed {
                Arith::Add.wrapped(ty, values[sources[changed]], ty.wrap(k))
            } else {
                values[sources[at]]
            };
            self.compare(&format!("{out}_{at}"), tys[at], expected);
        }
    }

    /// A type of several constructors: one is chosen by a number, and its
    /// fields are folded into one.
    fn variant_case(&mut self) {
        let ty_name = self.fresh("V");
        let make = self.fresh("mk");
        let fold = self.fresh("fold");
        let ctors = usize::try_from(self.rng.between(2, 4)).unwrap_or(2);
        let mut shapes: Vec<Vec<Int>> = Vec::new();
        for _ in 0..ctors {
            let fields = usize::try_from(self.rng.between(0, 3)).unwrap_or(0);
            shapes.push(
                (0..fields)
                    .map(|_| INTS[self.rng.index(INTS.len())])
                    .collect(),
            );
        }
        let mut params: Vec<(String, Int)> = Vec::new();
        let mut decl = Vec::new();
        for (number, fields) in shapes.iter().enumerate() {
            let ctor = format!("C{number}");
            if fields.is_empty() {
                decl.push(ctor);
                continue;
            }
            let list: Vec<String> = fields
                .iter()
                .enumerate()
                .map(|(at, ty)| {
                    params.push((format!("a{number}_{at}"), *ty));
                    format!("g{at}: {}", ty.name())
                })
                .collect();
            decl.push(format!("{ctor}({})", list.join(", ")));
        }
        // Its class is written: constructors with no field would make it a
        // type of class `ghost`, and a `match` on one runs nowhere (`lang.md` 2.4).
        let _ = writeln!(
            self.top,
            "{ty_name} = free type {{ {} }};\n",
            decl.join(", ")
        );
        // The constructor `k` picks: the first whose bound is above it.
        let bounds: Vec<i128> = {
            let mut found: Vec<i128> = (0..ctors - 1).map(|_| self.rng.between(1, 100)).collect();
            found.sort_unstable();
            found
        };
        let build = |number: usize| -> String {
            let fields = shapes.get(number).map_or(0, Vec::len);
            if fields == 0 {
                return format!(".C{number}");
            }
            let list: Vec<String> = (0..fields)
                .map(|at| format!("g{at} = a{number}_{at}"))
                .collect();
            format!(".C{number}({})", list.join(", "))
        };
        let mut chain = build(ctors - 1);
        for (number, bound) in bounds.iter().enumerate().rev() {
            chain = format!(
                "match k < {bound} {{ .Yes {{ {} }} .No {{ {chain} }} }}",
                build(number)
            );
        }
        let param_list: Vec<String> = params
            .iter()
            .map(|(name, ty)| format!("{name}: {}", ty.name()))
            .collect();
        let mut all_params = vec!["k: u64".to_string()];
        all_params.extend(param_list);
        let _ = writeln!(
            self.top,
            "{make} = function ({}) -> {ty_name} {{\n    {chain}\n}};\n",
            all_params.join(", ")
        );
        let tags: Vec<i128> = (0..ctors).map(|_| U64.operand(&mut self.rng)).collect();
        let mut arms = String::new();
        for (number, fields) in shapes.iter().enumerate() {
            if fields.is_empty() {
                let _ = writeln!(arms, "        .C{number} {{ {} }}", tags[number]);
                continue;
            }
            let binders: Vec<String> = (0..fields.len()).map(|at| format!("g{at}")).collect();
            let _ = writeln!(arms, "        .C{number}({}) {{", binders.join(", "));
            let mut acc = tags[number].to_string();
            for at in 0..fields.len() {
                let _ = writeln!(
                    arms,
                    "            (to = w{at}) = wrapping_convert(sign = .Unsigned, width = .Bits64, x = g{at});"
                );
                let _ = writeln!(
                    arms,
                    "            (sum = s{at}) = wrapping_sum(a = w{at}, b = {acc});"
                );
                acc = format!("s{at}");
            }
            let _ = writeln!(arms, "            {acc}\n        }}");
        }
        let _ = writeln!(
            self.top,
            "{fold} = function (v: {ty_name}) -> u64 {{\n    match v {{\n{arms}    }}\n}};\n"
        );
        let k = if self.rng.chance(1, 4) {
            U64.value(&mut self.rng)
        } else {
            self.rng.between(0, 110)
        };
        let values: Vec<i128> = params
            .iter()
            .map(|(_, ty)| ty.value(&mut self.rng))
            .collect();
        let chosen = bounds
            .iter()
            .position(|bound| k < *bound)
            .unwrap_or(ctors - 1);
        let mut expected = tags[chosen];
        let mut at = 0usize;
        for (number, fields) in shapes.iter().enumerate() {
            for _ in fields {
                if number == chosen {
                    let value = values.get(at).copied().unwrap_or(0);
                    expected = Arith::Add.wrapped(U64, U64.wrap(value), expected);
                }
                at += 1;
            }
        }
        let mut args = vec![format!("k = {}", self.inputs(U64, &[k])[0])];
        for ((name, ty), value) in params.iter().zip(&values) {
            let cell = self.inputs(*ty, &[*value]);
            args.push(format!("{name} = {}", cell[0]));
        }
        let got = format!("{fold}(v = {make}({}))", args.join(", "));
        self.compare(&got, U64, expected);
    }

    /// A cell of the heap: allocated, written, read, moved out and freed.
    fn heap_case(&mut self) {
        let value = U64.value(&mut self.rng);
        let cells = self.inputs(U64, &[value]);
        let (seen, moved) = (self.fresh("seen"), self.fresh("moved"));
        let first = self.cases;
        self.cases += 2;
        let _ = writeln!(
            self.main,
            "    open_heap();
    match memory.allocate(T = u64).made {{
        .Some(value = (at)) {{
            mutable at.dereference = {};
            {seen} = at.dereference;
            (got = {moved}) = take(at);
            memory.deallocate(at);
            close_heap();
            match {seen} == {value} {{ .Yes {{ }} .No {{ puts(text = \"case {first}\"); }} }};
            match {moved} == {value} {{ .Yes {{ }} .No {{ puts(text = \"case {}\"); }} }};
        }}
        .None {{ close_heap(); }}
    }};",
            cells[0],
            first + 1
        );
    }

    /// A cell of static memory, read, written through a function, and read
    /// again. The case takes the access to the cell, which `main` holds
    /// (`lang.md` 4.2), and gives it back with what it wrote: the binders
    /// it takes for it and the one it gives back.
    fn static_case(&mut self) -> (String, String) {
        let ty = INTS[self.rng.index(4)];
        let ty_name = ty.name();
        let cell = self.fresh("st");
        let store = self.fresh("store");
        let start = ty.operand(&mut self.rng);
        let _ = writeln!(
            self.top,
            "public {cell} = memory.static(T = {ty_name}, value = {start});

{store} = function (value: ghost {ty_name} = _, access: Access({cell}, value) = _, x: {ty_name}) -> (access: Access({cell}, x) = _) {{
    mutable {cell}.dereference = x;
}};
"
        );
        self.compare(&format!("{cell}.dereference"), ty, start);
        let value = ty.value(&mut self.rng);
        let cells = self.inputs(ty, &[value]);
        let _ = writeln!(self.main, "    {store}(x = {});", cells[0]);
        self.compare(&format!("{cell}.dereference"), ty, value);
        (
            format!("before: ghost {ty_name} = _, access: Access({cell}, before) = _"),
            format!("access: Access({cell}, {}) = _", cells[0]),
        )
    }

    /// A sequential cell: a local shared, a chain of its instructions, and
    /// the access given back with what the last one left (`lang.md` 4.10).
    /// Each instruction is the target's at `seq_cst`, with the barriers of
    /// section 5. The case takes the `Mask` of the first thread, for the
    /// `Mask` the instructions ask, and gives it back.
    fn seq_case(&mut self) -> (String, String) {
        let cell = self.fresh("sc");
        let start = U64.value(&mut self.rng);
        let first = self.inputs(U64, &[start]);
        let _ = writeln!(self.main, "    {cell}: u64 = {};", first[0]);
        let _ = writeln!(
            self.main,
            "    atomic.sequential_share(at = {cell}.pointer);"
        );
        // What the cell holds, and whether the checker knows it as a number,
        // which an add and a subtract owe a proof of.
        let mut value = start;
        let mut known = false;
        let steps = self.rng.between(2, 7);
        for _ in 0..steps {
            let (saw, lent, here) = (self.fresh("saw"), self.fresh("lent"), self.fresh("here"));
            let _ = writeln!(self.main, "    (saw = {saw}) = atomic.in_none();");
            let kind = self.rng.below(6);
            match kind {
                0 => {
                    let literal = U64.operand(&mut self.rng);
                    let _ = writeln!(
                        self.main,
                        "    (seen = {lent}, saw = {here}) = atomic.sequential_store(at = {cell}.pointer, value = {literal}, saw = {saw});"
                    );
                    value = literal;
                    known = true;
                }
                1 => {
                    let stored = U64.value(&mut self.rng);
                    let given = self.inputs(U64, &[stored]);
                    let _ = writeln!(
                        self.main,
                        "    (seen = {lent}, saw = {here}) = atomic.sequential_store(at = {cell}.pointer, value = {}, saw = {saw});",
                        given[0]
                    );
                    value = stored;
                    known = false;
                }
                2 => {
                    let got = self.fresh("load");
                    let _ = writeln!(
                        self.main,
                        "    (got = {got}, seen = {lent}, saw = {here}) = atomic.sequential_load(at = {cell}.pointer, saw = {saw});"
                    );
                    self.compare(&got, U64, value);
                }
                3 => {
                    let expected = if self.rng.chance(1, 2) {
                        value
                    } else {
                        U64.value(&mut self.rng)
                    };
                    let desired = U64.value(&mut self.rng);
                    let given = self.inputs(U64, &[expected, desired]);
                    let found = self.fresh("found");
                    let _ = writeln!(
                        self.main,
                        "    (found = {found}, seen = {lent}, saw = {here}) = atomic.sequential_compare_exchange(at = {cell}.pointer, expected = {}, desired = {}, saw = {saw});",
                        given[0], given[1]
                    );
                    self.compare(&found, U64, value);
                    if value == expected {
                        value = desired;
                    }
                    known = false;
                }
                4 if known => {
                    let room = i128::from(u64::MAX) - value;
                    let by = self.rng.between(0, room.min(1000));
                    let (old, new, added) =
                        (self.fresh("old"), self.fresh("new"), self.fresh("added"));
                    let _ = writeln!(
                        self.main,
                        "    (old = {old}, new = {new}, updated = {added}, seen = {lent}, saw = {here}) = atomic.sequential_read_modify_write(at = {cell}.pointer, by = {by}, operation = .Sum, saw = {saw});"
                    );
                    self.compare(&old, U64, value);
                    value += by;
                }
                5 if known => {
                    let by = self.rng.between(0, value.min(1000));
                    let (old, new, taken) =
                        (self.fresh("old"), self.fresh("new"), self.fresh("taken"));
                    let _ = writeln!(
                        self.main,
                        "    (old = {old}, new = {new}, updated = {taken}, seen = {lent}, saw = {here}) = atomic.sequential_read_modify_write(at = {cell}.pointer, by = {by}, operation = .Difference, saw = {saw});"
                    );
                    self.compare(&old, U64, value);
                    value -= by;
                }
                _ => {
                    let got = self.fresh("load");
                    let _ = writeln!(
                        self.main,
                        "    (got = {got}, seen = {lent}, saw = {here}) = atomic.sequential_load(at = {cell}.pointer, saw = {saw});"
                    );
                    self.compare(&got, U64, value);
                }
            }
            let _ = writeln!(
                self.main,
                "    atomic.at_elimination(saw = {here}, kept = {lent});"
            );
        }
        let _ = writeln!(
            self.main,
            "    atomic.sequential_unshare(at = {cell}.pointer);"
        );
        self.compare(&cell, U64, value);
        (
            "root: Mask(first, .Top) = _".to_string(),
            "root: Mask(first, .Top) = _".to_string(),
        )
    }

    /// The bytes of a word of the frame: its address seen as eight `Byte`s,
    /// frozen to numbers, and read one by one, the lowest first (`lang.md`
    /// 2.10, 3.5). The word is read again after.
    fn bytes_case(&mut self) {
        let value = U64.value(&mut self.rng);
        let given = self.inputs(U64, &[value]);
        let (word, raw, numbers) = (self.fresh("word"), self.fresh("raw"), self.fresh("numbers"));
        let _ = writeln!(self.main, "    {word}: u64 = {};", given[0]);
        let _ = writeln!(
            self.main,
            "    {raw} = bytes.bytes_of(at = {word}.pointer);"
        );
        let _ = writeln!(
            self.main,
            "    (values = {numbers}) = bytes.freeze_bytes(count = 8, at = {raw});"
        );
        for _ in 0..self.rng.between(1, 4) {
            let at = self.rng.between(0, 7);
            let byte = self.fresh("byte");
            let _ = writeln!(self.main, "    {byte} = bytes.value(b = {raw}[{at}]);");
            let pattern = U64.pattern(value);
            let expected = i128::try_from((pattern >> (8 * at)) & 0xff).unwrap_or(0);
            self.compare(&byte, U8, expected);
        }
        let back = self.fresh("back");
        let _ = writeln!(self.main, "    {back} = {word};");
        self.compare(&back, U64, value);
    }

    /// A function that calls itself in tail position, which is a jump
    /// (`lang.md` 5): a count of turns down to zero, and a value each turn
    /// changes.
    fn tail_case(&mut self) {
        let ty = INTS[self.rng.index(INTS.len())];
        let ty_name = ty.name();
        let name = self.fresh("tail");
        let by = ty.operand(&mut self.rng);
        let kind = self.rng.below(3);
        let step = match kind {
            0 => format!("(sum = next) = wrapping_sum(a = accessible, b = {by});"),
            1 => format!("next: {ty_name} = xor(a = accessible, b = {by}).result;"),
            _ => format!("next: {ty_name} = or(a = accessible, b = {by}).result;"),
        };
        let _ = writeln!(
            self.top,
            "{name} = function (n: u64, accessible: {ty_name}) -> {ty_name} {{
    match n == 0 {{
        .Yes {{ accessible }}
        .No {{
            {step}
            self(n = n - 1, accessible = next)
        }}
    }}
}};
"
        );
        let turns = self.rng.between(0, 60);
        let start = ty.value(&mut self.rng);
        let mut acc = start;
        for _ in 0..turns {
            acc = match kind {
                0 => Arith::Add.wrapped(ty, acc, by),
                1 => Bitwise::Xor.apply(ty, acc, by),
                _ => Bitwise::Or.apply(ty, acc, by),
            };
        }
        let count = self.inputs(U64, &[turns]);
        let first = self.inputs(ty, &[start]);
        let got = format!("{name}(n = {}, accessible = {})", count[0], first[0]);
        self.compare(&got, ty, acc);
    }

    /// An array constant read in place, in read-only static data, through
    /// its `Frozen` (`lang.md` 2.10, 5), at an index that arrives when the
    /// program runs.
    fn constant_case(&mut self) {
        let name = self.fresh("table");
        let length = self.rng.between(1, 16);
        let items: Vec<i128> = (0..length).map(|_| U64.operand(&mut self.rng)).collect();
        let list: Vec<String> = items.iter().map(ToString::to_string).collect();
        let _ = writeln!(
            self.top,
            "{name}: Array(u64, {length}) = [{}];\n",
            list.join(", ")
        );
        let index = self.rng.between(0, length - 1);
        let given = self.inputs(U64, &[index]);
        let got = self.fresh("item");
        // The constant itself, or a local bound to its address, read in the
        // branch that knows the index is in bounds.
        let read = if self.rng.chance(1, 2) {
            name
        } else {
            let entry = self.fresh("entry");
            let _ = writeln!(self.main, "    {entry} = {name}.pointer;");
            entry
        };
        let _ = writeln!(
            self.main,
            "    {got}: u64 = match {} < {length} {{ .Yes {{ {read}[{}] }} .No {{ 0 }} }};",
            given[0], given[0]
        );
        let at = usize::try_from(index).unwrap_or(0);
        self.compare(&got, U64, items.get(at).copied().unwrap_or(0));
    }

    /// A cell of the frame whose length arrives when the program runs:
    /// `alloca`, written at its two ends and read there (`lang.md` 4.2, 5).
    fn alloca_case(&mut self) {
        let name = self.fresh("va");
        let _ = writeln!(
            self.top,
            "{name} = function (n: u64, some: 0 < natural(n) = _, x: u64, y: u64) -> u64 {{
    (at, access) = alloca(T = u64, count = n);
    mutable at[0] = y;
    mutable at[n - 1] = x;
    a = at[0];
    b = at[n - 1];
    xor(a, b).result
}};
"
        );
        let n = self.rng.between(1, 64);
        let (x, y) = (U64.value(&mut self.rng), U64.value(&mut self.rng));
        let given = self.inputs(U64, &[n, x, y]);
        let got = self.fresh("ends");
        let _ = writeln!(
            self.main,
            "    {got}: u64 = match {} == 0 {{ .Yes {{ 0 }} .No {{ {name}(n = {}, x = {}, y = {}) }} }};",
            given[0], given[0], given[1], given[2]
        );
        let first = if n == 1 { x } else { y };
        self.compare(&got, U64, Bitwise::Xor.apply(U64, first, x));
    }

    /// The address of a cell exposed, kept as a number, and given back from
    /// it, and the cell read through what came back (`lang.md` 2.10).
    fn exposed_case(&mut self) {
        let value = U64.value(&mut self.rng);
        let given = self.inputs(U64, &[value]);
        let (cell, number, back, got) = (
            self.fresh("home"),
            self.fresh("number"),
            self.fresh("back"),
            self.fresh("read"),
        );
        let _ = writeln!(self.main, "    {cell}: u64 = {};", given[0]);
        let _ = writeln!(
            self.main,
            "    (number = {number}) = memory.expose(at = {cell}.pointer);"
        );
        let _ = writeln!(
            self.main,
            "    (back = {back}) = memory.from_exposed(a = {number}, at = {cell}.pointer);"
        );
        let _ = writeln!(self.main, "    {got} = {back}.dereference;");
        self.compare(&got, U64, value);
    }

    /// A function value: a function of one argument given to one that calls
    /// it twice.
    fn apply_case(&mut self) {
        let ty = INTS[self.rng.index(INTS.len())];
        let index = self.int_function(vec![ty], ty, Some(ty));
        let Some(func) = self.funcs.get(index) else {
            return;
        };
        let unary = func.name.clone();
        let ty_name = ty.name();
        let apply = self.fresh("ap");
        let _ = writeln!(
            self.top,
            "{apply} = function (f: function (x0: {ty_name}) -> {ty_name}, v: {ty_name}) -> {ty_name} {{
    f(x0 = f(x0 = v))
}};
"
        );
        let value = ty.value(&mut self.rng);
        let once = eval(&self.funcs, index, &[value]);
        let twice = eval(&self.funcs, index, &[once]);
        let cells = self.inputs(ty, &[value]);
        let got = format!("{apply}(f = {unary}, v = {})", cells[0]);
        self.compare(&got, ty, twice);
    }

    /// An array of the frame filled with `[e; n]`: a loop of stores, or
    /// `memset` where `e` is a literal of one byte repeated (`lang.md` 5).
    fn fill_case(&mut self) {
        let ty = INTS[self.rng.index(INTS.len())];
        // Above 4096 leaves an array value is held in memory (`lang.md` 5).
        let count = if self.rng.chance(1, 4) {
            self.rng.between(4097, 6000)
        } else {
            self.rng.between(17, 300)
        };
        let (item, value) = match self.rng.below(3) {
            0 => {
                let value = ty.value(&mut self.rng);
                (self.inputs(ty, &[value]).join(""), value)
            }
            1 => {
                // One byte below 128, in every byte of the type.
                let byte = self.rng.between(0, 127);
                let value = (1..ty.bits / 8).fold(byte, |word, _| (word << 8) | byte);
                (value.to_string(), value)
            }
            _ => {
                let value = ty.operand(&mut self.rng);
                (value.to_string(), value)
            }
        };
        let cells = self.fresh("cells");
        let _ = writeln!(
            self.main,
            "    {cells}: Array({}, {count}) = [{item}; {count}];",
            ty.name()
        );
        let at = self.rng.between(0, count - 1);
        self.compare(&format!("{cells}[{at}]"), ty, value);
    }

    /// A key: the larger of two values by the order of their type, a call
    /// the instance compiles to a compare (`lang.md` 2.15).
    fn key_case(&mut self) {
        let ty = INTS[self.rng.index(INTS.len())];
        let (a, b) = (ty.value(&mut self.rng), ty.value(&mut self.rng));
        let cells = self.inputs(ty, &[a, b]);
        let got = format!("larger(a = {}, b = {})", cells[0], cells[1]);
        self.compare(&got, ty, a.max(b));
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_seed_gives_one_program() {
        assert_eq!(program(7), program(7));
        assert_ne!(program(7).text, program(8).text);
    }

    #[test]
    fn a_value_wraps_to_its_type() {
        let i8 = Int {
            signed: true,
            bits: 8,
        };
        assert_eq!(i8.wrap(128), -128);
        assert_eq!(i8.wrap(-129), 127);
        assert_eq!(U64.wrap(-1), i128::from(u64::MAX));
        assert_eq!(
            Arith::Mul.wrapped(U64, i128::from(u64::MAX), 2),
            i128::from(u64::MAX - 1)
        );
    }
}
