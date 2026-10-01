//! Erasure does not change what runs (`lang.md` 5): closed programs written
//! as source text are checked, lowered to the runtime IR and run by its
//! interpreter with every fact a proof gave checked, and what they print is
//! compared with what evaluation of the checked core gives for the same
//! `main`.
//!
//! The programs come from a generator over `u64` literals, `+`, `-`, `/ 2`,
//! `<` and `==`, `Dec` and `Option(u64)` taken apart by `match`, records of
//! two and three `u64` fields passed to and returned from functions, tuples,
//! `loop`s that go around by `self`, and lambdas with one capture passed to
//! a named function. A program is its helpers, a function
//! `answer = function (start: u64) -> u64`, and a `main` that prints one of
//! four words by the value of `answer` on a literal of the program. Two
//! things are compared: what `main` prints, and the number `answer` gives,
//! which the runtime IR computes by running that one function. Every program
//! is checked; one the checker refuses is a defect of the generator, and the
//! test fails with it.
//!
//! The batch is fixed: `SEED` and `COUNT`. The environment variables
//! `LUS_SEED` (a number, decimal or `0x` hexadecimal) and `LUS_COUNT` run
//! another batch. Program `k` of a batch is made from the seed plus `k`, so
//! `LUS_SEED=<that sum> LUS_COUNT=1` runs one failing program again.
//!
//! The core's evaluator computes the `Nat` functions of the prelude but not
//! the externs of `machine.lus` and `effects.lus`: a call of one is a stuck
//! value. So the evaluation here is `lus_core::eval` driven from outside. A
//! value is forced; when it is stuck on one of the externs of `Op` applied
//! to closed numbers, the extern is computed as `lang.md` 2.12 and 6 say, and
//! what waited on it (a call, a field, a `match`) is run on the answer with
//! the core's own `apply`, `project` and `match_value`. The one other stuck
//! value that is taken further is the fuel of a measure: a `match` whose
//! one branch is `acc` on a stuck proof takes that branch, as the lowering
//! does under rule 5 of `lang.md` 1.3, since the proofs that `below` is
//! applied to are decided holes and nothing computes on them. What a binding
//! of a call that is no term names is the answer of that call, computed once
//! (rule 6 of `lang.md` 1.3).
//!
//! `answer` takes `start` rather than nothing, so that its body has a value
//! to work on; a call with no argument computes like any other (`lang.md`
//! 2.3), and one test below runs one.
//!
//! The file also runs every program of `compiler/tests/build/` with its facts
//! checked, and holds the programs the checker must refuse so that erasure
//! never meets them (`lang.md` 1.3, rule 5, and 2.3).

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::rc::Rc;

use lus_backend::layout::Target;
use lus_backend::lower::{LowerError, lower};
use lus_backend::rir::interp::{Steps, Strict, Value as RirValue, run_function, run_with};
use lus_backend::rir::print::print_program;
use lus_backend::rir::{FuncId, Program};
use lus_core::eval::{Cx, apply, eval, force, match_value, project};
use lus_core::ids::{CtorId, DecidedId, GlobalId, Ix, Name};
use lus_core::value::{Elim, Env, Head, Lazy, Spine, Value};
use lus_elab::files::{DiskFiles, Files, ReadError};
use lus_elab::{collect, load, passes, top};
use lus_testkit::{repo_root, with_big_stack};

/// The seed of the batch the suite runs.
const SEED: u64 = 0x5eed_1a7e_c0de_0001;

/// How many programs the suite runs. Each one is checked with the library
/// beside it, which is most of the time a program takes: a thousand take
/// about seven seconds.
const COUNT: u64 = 1000;

/// The steps the interpreter may take on one program. The largest loop the
/// generator writes turns twelve times, so this is room enough.
const RUN_STEPS: Steps = Steps(1_000_000);

/// The steps the driver of the core's evaluator may take on one program: each
/// is one extern computed or one fuel taken apart.
const EVAL_STEPS: u64 = 100_000;

/// The words `main` prints, by the value of `answer(start)`.
const WORDS: [&str; 4] = ["small even", "small odd", "large even", "large odd"];

// ---- the generator ----------------------------------------------------------

/// A linear congruential generator with the constants of Knuth's MMIX. The
/// high half of the state is what it hands out, since the low bits of such a
/// generator have short periods.
struct Lcg(u64);

impl Lcg {
    fn next(&mut self) -> u64 {
        self.0 = self
            .0
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        self.0 >> 32
    }

    /// A number in `0..count`, or 0 when `count` is 0.
    fn below(&mut self, count: u64) -> u64 {
        if count == 0 {
            return 0;
        }
        self.next() % count
    }

    /// True `percent` times in a hundred.
    fn chance(&mut self, percent: u64) -> bool {
        self.below(100) < percent
    }

    /// An index into a list of `len` things.
    fn index(&mut self, len: usize) -> usize {
        usize::try_from(self.below(len as u64)).unwrap_or(0)
    }
}

/// A `u64` variable, and what the checker can prove about it: `nat(name)` is
/// at most `bound`. `None` when the checker knows nothing of it.
#[derive(Clone, Debug)]
struct Num {
    name: String,
    bound: Option<u64>,
}

/// The two records a program may use.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Shape {
    Pair,
    Triple,
}

impl Shape {
    fn type_name(self) -> &'static str {
        match self {
            Shape::Pair => "Pair",
            Shape::Triple => "Triple",
        }
    }

    /// The one constructor, `.Pair(a = x, b = y)`: a record is a runtime
    /// callee, so every field is written by name.
    fn construct(self, values: &[String]) -> String {
        let entries: Vec<String> = self
            .fields()
            .iter()
            .zip(values)
            .map(|(field, value)| format!("{field} = {value}"))
            .collect();
        format!(".{}({})", self.type_name(), entries.join(", "))
    }

    fn fields(self) -> &'static [&'static str] {
        match self {
            Shape::Pair => &["a", "b"],
            Shape::Triple => &["a", "b", "c"],
        }
    }

    fn declaration(self) -> String {
        let fields: Vec<String> = self.fields().iter().map(|f| format!("{f}: u64")).collect();
        format!(
            "{} = type {{\n    {}({}),\n}};\n",
            self.type_name(),
            self.type_name(),
            fields.join(", ")
        )
    }
}

/// A variable that holds a record.
#[derive(Clone, Debug)]
struct Rec {
    name: String,
    shape: Shape,
}

/// What a block may use, and how it is left early.
#[derive(Clone, Debug)]
struct Scope {
    nums: Vec<Num>,
    recs: Vec<Rec>,
    /// The value an `else` branch of a binding with exits gives: it has the
    /// type of the block.
    exit: String,
    indent: usize,
    /// Whether a `loop`, a lambda or a call of a record function may be
    /// written here. Inside a loop, a lambda or a helper they are not, which
    /// keeps a program short.
    nested: bool,
}

/// What the generator writes: the body of `answer`, and the helpers it asked
/// for on the way.
struct Gen {
    rng: Lcg,
    fresh: u32,
    /// The record functions written so far, by name.
    record_fns: Vec<(String, Shape)>,
    /// Their text, in the order they were written.
    helpers: Vec<String>,
    /// Whether `apply` is needed.
    apply: bool,
    /// Which records are used.
    shapes: Vec<Shape>,
    /// Lines written so far, helpers included.
    lines: usize,
}

/// The largest bound an operand of `+` may have: two of them and a third
/// still fit in a `u64` with room to spare.
const ADD_LIMIT: u64 = 1 << 40;

impl Gen {
    fn new(seed: u64) -> Gen {
        Gen {
            rng: Lcg(seed),
            fresh: 0,
            record_fns: Vec::new(),
            helpers: Vec::new(),
            apply: false,
            shapes: Vec::new(),
            lines: 0,
        }
    }

    fn name(&mut self, prefix: &str) -> String {
        self.fresh += 1;
        format!("{prefix}{}", self.fresh)
    }

    /// A literal: most small, some near 2^32, a few near 2^64 so that the
    /// checked paths and the guards that fail are taken.
    fn literal(&mut self) -> u64 {
        match self.rng.below(20) {
            0..=13 => self.rng.below(1000),
            14..=17 => (1 << 32) - self.rng.below(1000),
            _ => u64::MAX - self.rng.below(1000),
        }
    }

    fn small_literal(&mut self) -> u64 {
        self.rng.below(100)
    }

    /// The value of a `u64` binding the checker sees through. It is kept
    /// small: the checker refuses `v: u64 = 2000; w = v + 1; x = v + w;` as
    /// too deep (LUS9002), so large values reach `answer` through `start`
    /// and the fallbacks of a `match`, which the checker does not see
    /// through.
    fn let_literal(&mut self) -> u64 {
        self.rng.below(200)
    }

    fn push(&mut self, out: &mut Vec<String>, scope: &Scope, line: &str) {
        out.push(format!("{}{line}", "    ".repeat(scope.indent)));
        self.lines += 1;
    }

    fn remember(scope: &mut Scope, name: &str, bound: Option<u64>) {
        scope.nums.push(Num {
            name: name.to_string(),
            bound,
        });
    }

    /// Some `u64` variable of the scope, the later ones more often, since
    /// they depend on more.
    fn any_num(&mut self, scope: &Scope) -> Option<Num> {
        let len = scope.nums.len();
        if len == 0 {
            return None;
        }
        let late = self.rng.chance(60);
        let index = if late && len > 2 {
            len - 1 - self.rng.index(2)
        } else {
            self.rng.index(len)
        };
        scope.nums.get(index).cloned()
    }

    /// A variable the checker knows to be at most `ADD_LIMIT`. When the one
    /// picked has no such bound, a binding with exits that tests it is
    /// written first, and from there on the test is a hypothesis.
    fn bounded(&mut self, scope: &mut Scope, out: &mut Vec<String>) -> Option<Num> {
        let num = self.any_num(scope)?;
        if num.bound.is_some_and(|bound| bound <= ADD_LIMIT) {
            return Some(num);
        }
        let limit = match self.rng.below(3) {
            0 => 1 + self.rng.below(1000),
            1 => 1 << 20,
            _ => 1 << 33,
        };
        let exit = scope.exit.clone();
        self.push(
            out,
            scope,
            &format!(".Yes = {} < {limit} else {{", num.name),
        );
        self.push(out, scope, &format!("    .No {{ {exit} }}"));
        self.push(out, scope, "};");
        let bound = Some(limit - 1);
        for known in scope.nums.iter_mut().filter(|known| known.name == num.name) {
            known.bound = bound;
        }
        Some(Num {
            name: num.name,
            bound,
        })
    }

    /// A variable or a literal, with what the checker knows of it.
    fn atom(&mut self, scope: &Scope) -> (String, Option<u64>) {
        match self.any_num(scope) {
            Some(num) if self.rng.chance(70) => (num.name, num.bound),
            _ => {
                let value = self.small_literal();
                (value.to_string(), Some(value))
            }
        }
    }

    /// One statement that binds something new. Returns whether the kind it
    /// drew could be written here; a record it needed may have been written
    /// on the way even when it could not.
    fn statement(&mut self, scope: &mut Scope, out: &mut Vec<String>) -> bool {
        let kind = self.rng.below(16);
        match kind {
            0 => {
                let name = self.name("v");
                let value = self.let_literal();
                self.push(out, scope, &format!("{name}: u64 = {value};"));
                Self::remember(scope, &name, Some(value));
            }
            1..=3 => {
                let Some(a) = self.bounded(scope, out) else {
                    return false;
                };
                let (b, b_bound) = if self.rng.chance(60) {
                    match self.bounded(scope, out) {
                        Some(num) => (num.name, num.bound),
                        None => return false,
                    }
                } else {
                    let value = self.small_literal();
                    (value.to_string(), Some(value))
                };
                let name = self.name("v");
                self.push(out, scope, &format!("{name} = {} + {b};", a.name));
                let bound = a.bound.zip(b_bound).map(|(x, y)| x.saturating_add(y));
                Self::remember(scope, &name, bound);
            }
            4 | 5 => {
                let (Some(a), Some(b)) = (self.any_num(scope), self.any_num(scope)) else {
                    return false;
                };
                let name = self.name("v");
                self.push(
                    out,
                    scope,
                    &format!("{name}: u64 = match {} < {} {{", a.name, b.name),
                );
                self.push(
                    out,
                    scope,
                    &format!("    .Yes {{ {} - {} }}", b.name, a.name),
                );
                self.push(
                    out,
                    scope,
                    &format!("    .No {{ {} - {} }}", a.name, b.name),
                );
                self.push(out, scope, "};");
                Self::remember(scope, &name, None);
            }
            6 => {
                let Some(a) = self.any_num(scope) else {
                    return false;
                };
                let name = self.name("v");
                if self.rng.chance(50) {
                    self.push(out, scope, &format!("{name} = {} / 2;", a.name));
                    Self::remember(scope, &name, a.bound.map(|b| b / 2));
                } else {
                    self.push(out, scope, &format!("{name} = {} / 2 / 2;", a.name));
                    Self::remember(scope, &name, a.bound.map(|b| b / 4));
                }
            }
            7 => {
                let (Some(a), Some(b)) = (self.any_num(scope), self.any_num(scope)) else {
                    return false;
                };
                let name = self.name("v");
                let sum = self.name("s");
                let fallback = self.literal();
                self.push(
                    out,
                    scope,
                    &format!(
                        "{name}: u64 = match add_u64_checked(a = {}, b = {}) {{",
                        a.name, b.name
                    ),
                );
                self.push(
                    out,
                    scope,
                    &format!("    .Ok(value = {sum}) {{ {sum}.sum }}"),
                );
                self.push(out, scope, &format!("    .Error {{ {fallback} }}"));
                self.push(out, scope, "};");
                Self::remember(scope, &name, None);
            }
            8 | 9 => return self.select(scope, out),
            10 => {
                let (Some(a), Some(b)) = (self.any_num(scope), self.any_num(scope)) else {
                    return false;
                };
                let (x, _) = self.atom(scope);
                let option = self.name("o");
                let name = self.name("v");
                let got = self.name("w");
                let fallback = self.literal();
                self.push(
                    out,
                    scope,
                    &format!("{option}: Option(u64) = match {} < {} {{", a.name, b.name),
                );
                self.push(out, scope, &format!("    .Yes {{ .Some(value = {x}) }}"));
                self.push(out, scope, "    .No { .None }");
                self.push(out, scope, "};");
                self.push(out, scope, &format!("{name}: u64 = match {option} {{"));
                self.push(out, scope, &format!("    .Some(value = {got}) {{ {got} }}"));
                self.push(out, scope, &format!("    .None {{ {fallback} }}"));
                self.push(out, scope, "};");
                Self::remember(scope, &name, None);
            }
            11 => self.make_record(scope, out),
            12 => {
                if scope.recs.is_empty() {
                    self.make_record(scope, out);
                }
                let index = self.rng.index(scope.recs.len());
                let Some(rec) = scope.recs.get(index).cloned() else {
                    return false;
                };
                let fields = rec.shape.fields();
                let field = fields.get(self.rng.index(fields.len())).copied();
                let name = self.name("v");
                self.push(
                    out,
                    scope,
                    &format!("{name} = {}.{};", rec.name, field.unwrap_or("a")),
                );
                Self::remember(scope, &name, None);
            }
            13 => {
                if !scope.nested {
                    return false;
                }
                if scope.recs.is_empty() {
                    self.make_record(scope, out);
                }
                let only_old = self.record_fns.len() >= 2;
                return self.record_call(scope, out, only_old);
            }
            14 => {
                let (Some(a), Some(b)) = (self.any_num(scope), self.any_num(scope)) else {
                    return false;
                };
                let tuple = self.name("t");
                let (x, y) = (self.name("v"), self.name("v"));
                self.push(
                    out,
                    scope,
                    &format!(
                        "{tuple}: (first: u64, second: u64) = (first = {}, second = {});",
                        a.name, b.name
                    ),
                );
                self.push(
                    out,
                    scope,
                    &format!("(first = {x}, second = {y}) = {tuple};"),
                );
                Self::remember(scope, &x, None);
                Self::remember(scope, &y, None);
            }
            _ => {
                if !scope.nested {
                    return false;
                }
                if self.rng.chance(50) {
                    return self.lambda(scope, out);
                }
                return self.looping(scope, out);
            }
        }
        true
    }

    /// `r: Pair = .Pair(a = x, b = y);` or the same with three fields.
    fn make_record(&mut self, scope: &mut Scope, out: &mut Vec<String>) {
        let shape = if self.rng.chance(50) {
            Shape::Pair
        } else {
            Shape::Triple
        };
        let mut args = Vec::new();
        for _ in shape.fields() {
            args.push(self.atom(scope).0);
        }
        let name = self.name("r");
        self.push(
            out,
            scope,
            &format!(
                "{name}: {} = {};",
                shape.type_name(),
                shape.construct(&args)
            ),
        );
        self.uses(shape);
        scope.recs.push(Rec { name, shape });
    }

    fn uses(&mut self, shape: Shape) {
        if !self.shapes.contains(&shape) {
            self.shapes.push(shape);
        }
    }

    /// `v: u64 = match a < b { .Yes { .. } .No { .. } };`, each branch a
    /// value or statements and a value.
    fn select(&mut self, scope: &mut Scope, out: &mut Vec<String>) -> bool {
        // The left side is a variable: two literals would leave the type of
        // the test unknown.
        let Some(left) = self.any_num(scope) else {
            return false;
        };
        let a = left.name;
        let (b, _) = self.atom(scope);
        let op = if self.rng.chance(50) { "<" } else { "==" };
        let name = self.name("v");
        self.push(out, scope, &format!("{name}: u64 = match {a} {op} {b} {{"));
        for label in [".Yes", ".No"] {
            if self.rng.chance(30) && self.lines < 30 {
                self.push(out, scope, &format!("    {label} {{"));
                let mut inner = scope.clone();
                inner.indent += 2;
                inner.nested = false;
                inner.exit = self.small_literal().to_string();
                for _ in 0..1 + self.rng.below(2) {
                    self.statement(&mut inner, out);
                }
                let (value, _) = self.atom(&inner);
                self.push(out, &inner, &value);
                self.push(out, scope, "    }");
            } else {
                let (value, _) = self.atom(scope);
                self.push(out, scope, &format!("    {label} {{ {value} }}"));
            }
        }
        self.push(out, scope, "};");
        // The checker reads `nat` of a `match` as an atom it knows nothing of.
        Self::remember(scope, &name, None);
        true
    }

    /// `r = f(record = r0, x = v);`, with `f` a function that takes a record and a `u64`
    /// and gives a record back, written the first time it is needed. With
    /// `only_old`, only a function written already is called.
    fn record_call(&mut self, scope: &mut Scope, out: &mut Vec<String>, only_old: bool) -> bool {
        let index = self.rng.index(scope.recs.len());
        let Some(rec) = scope.recs.get(index).cloned() else {
            return false;
        };
        let known: Vec<String> = self
            .record_fns
            .iter()
            .filter(|(_, shape)| *shape == rec.shape)
            .map(|(name, _)| name.clone())
            .collect();
        let function = if let Some(name) = known.first().filter(|_| only_old || self.rng.chance(50))
        {
            name.clone()
        } else if only_old {
            return false;
        } else {
            self.record_fn(rec.shape)
        };
        let (x, _) = self.atom(scope);
        let name = self.name("r");
        self.push(
            out,
            scope,
            &format!("{name} = {function}(record = {}, x = {x});", rec.name),
        );
        scope.recs.push(Rec {
            name,
            shape: rec.shape,
        });
        true
    }

    /// Writes a function from a record and a `u64` to a record of the same
    /// shape, and gives its name.
    fn record_fn(&mut self, shape: Shape) -> String {
        let function = self.name("step");
        // A runtime callee is called with its binders by name, so they keep
        // one name in every record function: `step(record = r, x = v)`.
        let record = "record".to_string();
        let x = "x".to_string();
        let mut scope = Scope {
            nums: vec![Num {
                name: x.clone(),
                bound: None,
            }],
            recs: Vec::new(),
            exit: {
                let values: Vec<String> = shape
                    .fields()
                    .iter()
                    .map(|_| self.small_literal().to_string())
                    .collect();
                shape.construct(&values)
            },
            indent: 1,
            nested: false,
        };
        let mut body = Vec::new();
        for field in shape.fields() {
            if self.rng.chance(60) {
                let name = self.name("v");
                self.push(&mut body, &scope, &format!("{name} = {record}.{field};"));
                Self::remember(&mut scope, &name, None);
            }
        }
        for _ in 0..1 + self.rng.below(3) {
            self.statement(&mut scope, &mut body);
        }
        if self.rng.chance(40) {
            let fields = shape.fields();
            let field = fields.get(self.rng.index(fields.len())).copied();
            // A write may change the type of the path (`lang.md` 2.10), so
            // a literal there has no type to take: the value is a variable.
            let value = self
                .any_num(&scope)
                .map_or_else(|| x.clone(), |num| num.name);
            self.push(
                &mut body,
                &scope,
                &format!("mut {record}.{} = {value};", field.unwrap_or("a")),
            );
            self.push(&mut body, &scope, &record);
        } else {
            let mut values = Vec::new();
            for _ in shape.fields() {
                values.push(self.atom(&scope).0);
            }
            self.push(&mut body, &scope, &shape.construct(&values));
        }
        let ty = shape.type_name();
        let mut text = format!("{function} = function ({record}: {ty}, {x}: u64) -> {ty} {{\n");
        for line in body {
            text.push_str(&line);
            text.push('\n');
        }
        text.push_str("};\n");
        self.lines += 2;
        self.helpers.push(text);
        self.record_fns.push((function.clone(), shape));
        self.uses(shape);
        function
    }

    /// `v = apply(value = a, f = function (x = z) { .. });`, the lambda with
    /// one capture.
    fn lambda(&mut self, scope: &mut Scope, out: &mut Vec<String>) -> bool {
        let (Some(a), Some(c)) = (self.any_num(scope), self.any_num(scope)) else {
            return false;
        };
        self.apply = true;
        let name = self.name("v");
        let z = self.name("z");
        let c = c.name;
        self.push(
            out,
            scope,
            &format!(
                "{name} = apply(value = {}, f = function (x = {z}) {{",
                a.name
            ),
        );
        let inner = Scope {
            indent: scope.indent + 1,
            ..scope.clone()
        };
        match self.rng.below(3) {
            0 => {
                let sum = self.name("s");
                let fallback = self.literal();
                self.push(
                    out,
                    &inner,
                    &format!("match add_u64_checked(a = {z}, b = {c}) {{"),
                );
                self.push(
                    out,
                    &inner,
                    &format!("    .Ok(value = {sum}) {{ {sum}.sum }}"),
                );
                self.push(out, &inner, &format!("    .Error {{ {fallback} }}"));
            }
            1 => {
                self.push(out, &inner, &format!("match {z} < {c} {{"));
                self.push(out, &inner, &format!("    .Yes {{ {c} - {z} }}"));
                self.push(out, &inner, &format!("    .No {{ {z} - {c} }}"));
            }
            _ => {
                let value = self.small_literal();
                self.push(out, &inner, &format!("match {z} == {c} {{"));
                self.push(out, &inner, &format!("    .Yes {{ {value} }}"));
                self.push(out, &inner, &format!("    .No {{ {c} / 2 }}"));
            }
        }
        self.push(out, &inner, "}");
        self.push(out, scope, "});");
        Self::remember(scope, &name, None);
        true
    }

    /// A `loop` over a `u64` state with a literal bound, counting up or down,
    /// with an accumulator. It goes around by `self`, and the checker finds
    /// the measure from the test that leaves (`lang.md` 2.14).
    fn looping(&mut self, scope: &mut Scope, out: &mut Vec<String>) -> bool {
        let Some(start) = self.any_num(scope) else {
            return false;
        };
        let name = self.name("v");
        let label = self.name("turn");
        let counter = self.name("i");
        let total = self.name("acc");
        let bound = 1 + self.rng.below(12);
        let up = self.rng.chance(50);
        // A label is optional: `self` is the call either way.
        let head = if self.rng.chance(50) {
            format!("loop {label} ")
        } else {
            "loop ".to_string()
        };
        let first = if up { 0 } else { bound };
        // A loop has no result type of its own: the binding writes it.
        self.push(
            out,
            scope,
            &format!(
                "{name}: u64 = {head}({counter}: u64 = {first}, {total}: u64 = {}) {{",
                start.name
            ),
        );
        let mut inner = Scope {
            nums: scope.nums.clone(),
            recs: Vec::new(),
            exit: total.clone(),
            indent: scope.indent + 1,
            nested: false,
        };
        let test = if up {
            format!("{counter} < {bound}")
        } else {
            format!("0 < {counter}")
        };
        self.push(out, &inner, &format!(".Yes = {test} else {{"));
        self.push(out, &inner, &format!("    .No {{ {total} }}"));
        self.push(out, &inner, "};");
        // Counting down, the test says only that the counter is not 0.
        Self::remember(&mut inner, &counter, if up { Some(bound) } else { None });
        Self::remember(&mut inner, &total, None);
        // The new total depends on the old one: an operation on it, then maybe
        // one more statement.
        let next = self.name("v");
        match self.rng.below(3) {
            0 => {
                let Some(old) = self.bounded_named(&mut inner, out, &total) else {
                    return false;
                };
                let Some(other) = self.bounded(&mut inner, out) else {
                    return false;
                };
                self.push(out, &inner, &format!("{next} = {} + {};", old, other.name));
            }
            1 => {
                self.push(
                    out,
                    &inner,
                    &format!("{next}: u64 = match {total} < {counter} {{"),
                );
                self.push(out, &inner, &format!("    .Yes {{ {counter} - {total} }}"));
                self.push(out, &inner, &format!("    .No {{ {total} - {counter} }}"));
                self.push(out, &inner, "};");
            }
            _ => {
                let sum = self.name("s");
                self.push(
                    out,
                    &inner,
                    &format!("{next}: u64 = match add_u64_checked(a = {total}, b = {total}) {{"),
                );
                self.push(
                    out,
                    &inner,
                    &format!("    .Ok(value = {sum}) {{ {sum}.sum }}"),
                );
                self.push(out, &inner, &format!("    .Error {{ {total} / 2 }}"));
                self.push(out, &inner, "};");
            }
        }
        Self::remember(&mut inner, &next, None);
        if self.rng.chance(40) {
            // The accumulator is left out of this one: a binding that is never
            // used and mentions it makes the checker infer it `1` and then
            // refuse it (LUS4001).
            let mut rest = inner.clone();
            rest.nums.retain(|num| num.name != total);
            self.statement(&mut rest, out);
        }
        let result = next;
        let step = if up {
            format!("{counter} + 1")
        } else {
            format!("{counter} - 1")
        };
        self.push(
            out,
            &inner,
            &format!("self({counter} = {step}, {total} = {result})"),
        );
        self.push(out, scope, "};");
        Self::remember(scope, &name, None);
        true
    }

    /// The variable of that name, tested against a bound first when the
    /// checker knows none.
    fn bounded_named(
        &mut self,
        scope: &mut Scope,
        out: &mut Vec<String>,
        name: &str,
    ) -> Option<String> {
        let known = scope.nums.iter().find(|num| num.name == name)?.clone();
        if known.bound.is_some_and(|bound| bound <= ADD_LIMIT) {
            return Some(known.name);
        }
        let limit = 1 + self.rng.below(1 << 20);
        let exit = scope.exit.clone();
        self.push(out, scope, &format!(".Yes = {name} < {limit} else {{"));
        self.push(out, scope, &format!("    .No {{ {exit} }}"));
        self.push(out, scope, "};");
        for num in scope.nums.iter_mut().filter(|num| num.name == name) {
            num.bound = Some(limit - 1);
        }
        Some(known.name)
    }

    /// A whole program, and the number `main` hands to `answer`.
    fn program(mut self) -> (String, u64) {
        let start = self.literal();
        let mut scope = Scope {
            nums: vec![Num {
                name: "start".to_string(),
                bound: None,
            }],
            recs: Vec::new(),
            exit: self.small_literal().to_string(),
            indent: 1,
            nested: true,
        };
        let mut body = Vec::new();
        let first = self.name("v");
        let value = self.let_literal();
        self.push(&mut body, &scope, &format!("{first}: u64 = {value};"));
        Self::remember(&mut scope, &first, Some(value));
        let wanted = 4 + self.rng.below(8);
        let mut written = 0;
        let mut tries = 0;
        while written < wanted && self.lines < 34 && tries < 100 {
            tries += 1;
            if self.statement(&mut scope, &mut body) {
                written += 1;
            }
        }
        let last = scope
            .nums
            .last()
            .map_or_else(|| first.clone(), |num| num.name.clone());
        self.push(&mut body, &scope, &last);

        let mut text = String::from("(Host, puts) = std.effects;\n\n");
        let mut shapes = self.shapes.clone();
        shapes.sort_by_key(|shape| shape.type_name());
        for shape in shapes {
            text.push_str(&shape.declaration());
            text.push('\n');
        }
        for helper in &self.helpers {
            text.push_str(helper);
            text.push('\n');
        }
        if self.apply {
            text.push_str(APPLY);
            text.push('\n');
        }
        text.push_str("answer = function (start: u64) -> u64 {\n");
        for line in body {
            text.push_str(&line);
            text.push('\n');
        }
        text.push_str("};\n\n");
        text.push_str(&MAIN.replace("START", &start.to_string()));
        (text, start)
    }
}

/// The named function a lambda is passed to.
const APPLY: &str = "\
apply = function (value: u64, f: function (x: u64) -> u64) -> u64 {
    f(x = value)
};
";

/// The `main` of every program: one of the four words, by the size and the
/// parity of `answer(START)`, where `START` is a literal of the program.
const MAIN: &str = "\
main = function (host: Ref Host) {
    value = answer(start = START);
    half = value / 2;
    match value < 1000 {
        .Yes {
            match half + half == value {
                .Yes { puts(host, text = \"small even\"); }
                .No { puts(host, text = \"small odd\"); }
            }
        }
        .No {
            match half + half == value {
                .Yes { puts(host, text = \"large even\"); }
                .No { puts(host, text = \"large odd\"); }
            }
        }
    };
};
";

/// The word `main` prints for a value of `answer(start)`.
fn word_of(value: u64) -> &'static str {
    let index = usize::from(value >= 1000) * 2 + usize::from(value % 2 == 1);
    WORDS.get(index).copied().unwrap_or("")
}

// ---- checking and lowering -------------------------------------------------

/// The disk, with the one program in memory beside it.
struct WithProgram {
    path: String,
    text: String,
}

impl Files for WithProgram {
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
        DiskFiles.list(dir)
    }
}

/// Where the program is said to be. No file is there: the text is in memory.
fn program_path() -> String {
    repo_root()
        .join("compiler")
        .join("tests")
        .join("differential")
        .join("main.lus")
        .to_string_lossy()
        .into_owned()
}

/// What became of one program.
enum Checked {
    /// The checker refused it, with the code and the text of each diagnostic.
    Refused(Vec<(u16, String)>),
    /// It checked; these are the two answers.
    Ran(Box<Answers>),
}

/// What the core's evaluator and the runtime IR each made of a program.
struct Answers {
    /// `answer(start)` evaluated in the core, or why it could not be.
    core_value: Result<u64, String>,
    /// What `main` printed when evaluated in the core.
    core_output: Result<String, String>,
    /// The lowered program, or why it could not be lowered.
    lowered: Result<Program, Vec<LowerError>>,
}

/// Checks a program as `lus check` does and lowers it for `Arm64Apple`. With
/// a `start`, `answer(start)` and `main` are evaluated in the core as well.
fn check(text: &str, start: Option<u64>) -> Checked {
    let root = repo_root();
    let std = root.join("std").to_string_lossy().into_owned();
    // A program of the suite may import a whole program of `examples/`, as
    // `binary_search` imports the search.
    let examples = root.join("examples").to_string_lossy().into_owned();
    let path = program_path();
    let files = WithProgram {
        path: path.clone(),
        text: text.to_string(),
    };
    let mut session = load(
        &files,
        &[("std".to_string(), std), ("examples".to_string(), examples)],
        &[path],
    );
    collect(&mut session);
    // The fields of a diagnostic are public, so they are read here without
    // naming the crate that declares them.
    let found: Vec<(u16, String)> = session
        .diagnostics()
        .iter()
        .map(|diag| (diag.code.0, format!("{} {}", diag.code, diag.message)))
        .collect();
    if !found.is_empty() {
        return Checked::Refused(found);
    }
    let mut run = top::elaborate(&session);
    let errors = passes::run(&mut run);
    let found: Vec<(u16, String)> = run
        .diagnostics()
        .iter()
        .chain(&errors)
        .map(|diag| {
            (
                diag.code.0,
                format!("{} {}: {:?}", diag.code, diag.message, diag.data),
            )
        })
        .collect();
    if !found.is_empty() {
        return Checked::Refused(found);
    }
    let texts = run.ctx().name_texts().to_vec();
    let count = run.ctx().cx().signature().global_count() as usize;
    let mut qualified = vec![String::new(); count];
    for declared in run.declared() {
        let module = session.name_of(declared.module).to_string();
        for index in declared.globals.0..declared.globals.1 {
            let bare = run
                .ctx()
                .cx()
                .signature()
                .global(GlobalId::new(index))
                .and_then(|decl| texts.get(decl.name.0 as usize).cloned())
                .unwrap_or_default();
            if let Some(slot) = qualified.get_mut(index as usize) {
                *slot = format!("{module}.{bare}");
            }
        }
    }
    let defined = |name: &str| {
        run.definitions()
            .iter()
            .find(|defined| run.ctx().text_of(defined.name) == name)
            .map(|defined| defined.global)
    };
    let Some(main) = defined("main") else {
        return Checked::Refused(vec![(0, "no `main`".to_string())]);
    };
    let info = run.check_info().clone();
    let (core_value, core_output) = match (start, defined("answer")) {
        (Some(start), Some(answer)) => {
            let cx = run.ctx().cx();
            match Machine::new(cx, &texts, &qualified) {
                Ok(machine) => (machine.answer(answer, start), machine.main(main)),
                Err(error) => (Err(error.clone()), Err(error)),
            }
        }
        _ => {
            let none = "not evaluated".to_string();
            (Err(none.clone()), Err(none))
        }
    };
    let (cx, levels) = run.ctx_mut().core_mut();
    let names = move |name: Name| {
        texts
            .get(name.0 as usize)
            .cloned()
            .unwrap_or_else(|| "_".to_string())
    };
    let global_name = move |id: GlobalId| {
        qualified
            .get(id.index() as usize)
            .cloned()
            .unwrap_or_default()
    };
    let lowered = lower(
        cx,
        levels,
        &info,
        &names,
        &global_name,
        main,
        Target::Arm64Apple,
    );
    Checked::Ran(Box::new(Answers {
        core_value,
        core_output,
        lowered,
    }))
}

// ---- the core's evaluator, driven -------------------------------------------

/// The externs the driver computes, by what they stand for.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Op {
    Add,
    Sub,
    Half,
    Less,
    Equal,
    AddChecked,
    Puts,
}

/// The stand-in for a value nothing computes on: a proof an extern gives, the
/// parameters of a type, the `below` of a fuel.
fn proof() -> Value {
    Value::Rigid(Head::Decided(DecidedId::new(u32::MAX - 3)), Spine::new())
}

/// The stand-in for the `World` that `main` takes and `puts` gives back.
fn world() -> Value {
    Value::Rigid(Head::Decided(DecidedId::new(u32::MAX - 2)), Spine::new())
}

fn is_world(value: &Value) -> bool {
    matches!(value, Value::Rigid(Head::Decided(id), spine)
        if *id == DecidedId::new(u32::MAX - 2) && spine.is_empty())
}

/// A value, shown short enough for a message.
fn shown(value: &Value) -> String {
    let text = format!("{value:?}");
    match text.char_indices().nth(400) {
        Some((at, _)) => format!("{}...", text.get(..at).unwrap_or("")),
        None => text,
    }
}

/// The evaluation of one checked program: the core's evaluator, the externs
/// it leaves stuck, and what `puts` printed.
struct Machine<'a> {
    cx: &'a Cx,
    ops: BTreeMap<GlobalId, Op>,
    yes: CtorId,
    no: CtorId,
    some: CtorId,
    none: CtorId,
    acc: CtorId,
    steps: Cell<u64>,
    output: RefCell<Vec<u8>>,
    /// Each stuck value met, by [`identity`], and what it turned out to be.
    memo: RefCell<BTreeMap<Vec<usize>, (Value, Value)>>,
}

/// A key that two stuck values share only when they are the same value: the
/// values they are made of are immutable and shared, so the address of a
/// shared part, while it is alive, names it.
fn identity(head: &Head, spine: &Spine) -> Vec<usize> {
    let env_key = |env: &Env| -> [usize; 2] {
        let top = env
            .lookup(Ix(0))
            .map_or(0, |value| std::ptr::from_ref(value) as usize);
        [top, env.len() as usize]
    };
    let mut key = match head {
        Head::Var(level) => vec![1, level.0 as usize],
        Head::Global(id) => vec![2, id.index() as usize],
        Head::Fix(id, env) => {
            let mut key = vec![3, id.index() as usize];
            key.extend(env_key(env));
            key
        }
        Head::Decided(id) => vec![4, id.index() as usize],
        // A stuck memory operation is shared behind its `Rc`.
        Head::Memory(stuck) => vec![8, std::rc::Rc::as_ptr(stuck) as usize],
        // A binding and the environment it was read in: two bindings are two
        // values, and one binding in two turns of a loop is two too.
        Head::Bound(id, env) => {
            let mut key = vec![9, id.index() as usize];
            key.extend(env_key(env));
            key
        }
        // A stuck form of memory is shared behind its `Rc`.
        Head::Form(form) => vec![10, std::rc::Rc::as_ptr(form) as usize],
    };
    for elim in spine {
        match elim {
            Elim::App(args) => {
                key.extend([5, args.as_ptr() as usize, args.len()]);
            }
            Elim::Proj(field, _) => key.extend([6, *field as usize]),
            Elim::Match(id, env) => {
                key.extend([7, id.index() as usize]);
                key.extend(env_key(env));
            }
        }
    }
    key
}

impl<'a> Machine<'a> {
    fn new(cx: &'a Cx, texts: &[String], qualified: &[String]) -> Result<Machine<'a>, String> {
        let builtins = *cx.signature().builtins();
        let mut ops = BTreeMap::new();
        for (id, op) in [
            (builtins.add_u64, Op::Add),
            (builtins.sub_u64, Op::Sub),
            (builtins.half_u64, Op::Half),
            (builtins.lt_u64, Op::Less),
            (builtins.eq_u64, Op::Equal),
        ] {
            ops.insert(id.ok_or("an operator of machine.lus is not set")?, op);
        }
        for (name, op) in [
            ("machine.add_u64_checked", Op::AddChecked),
            ("effects.puts", Op::Puts),
        ] {
            let index = qualified
                .iter()
                .position(|found| found == name)
                .ok_or(format!("no global is `{name}`"))?;
            let index = u32::try_from(index).map_err(|_| "too many globals")?;
            ops.insert(GlobalId::new(index), op);
        }
        let text = |name: Name| texts.get(name.0 as usize).cloned().unwrap_or_default();
        let ctor = |ty: &str, name: &str| -> Result<CtorId, String> {
            let signature = cx.signature();
            (0..signature.ctor_count())
                .map(CtorId::new)
                .find(|id| {
                    signature.ctor(*id).is_some_and(|decl| {
                        text(decl.name) == name
                            && signature
                                .type_con(decl.type_con)
                                .is_some_and(|former| text(former.name) == ty)
                    })
                })
                .ok_or(format!("no constructor is `{ty}.{name}`"))
        };
        Ok(Machine {
            cx,
            ops,
            yes: ctor("Dec", "yes")?,
            no: ctor("Dec", "no")?,
            some: ctor("Option", "some")?,
            none: ctor("Option", "none")?,
            acc: builtins.acc.ok_or("`acc` is not set")?,
            steps: Cell::new(0),
            output: RefCell::new(Vec::new()),
            memo: RefCell::new(BTreeMap::new()),
        })
    }

    /// The value of a global applied to its arguments, taken as far as it
    /// goes.
    fn call(&self, global: GlobalId, args: Vec<Value>) -> Result<Value, String> {
        let body = self
            .cx
            .signature()
            .global(global)
            .and_then(|decl| decl.body)
            .ok_or("the global has no body")?;
        let function = eval(self.cx, &Env::empty(), body)
            .and_then(|value| force(self.cx, value))
            .map_err(|error| format!("{error:?}"))?;
        let value =
            apply(self.cx, function, Rc::from(args)).map_err(|error| format!("{error:?}"))?;
        self.whnf(value)
    }

    /// `answer(start)`, as a number.
    fn answer(&self, answer: GlobalId, start: u64) -> Result<u64, String> {
        let value = self.call(answer, vec![Value::U64(start)])?;
        match value {
            Value::U64(number) => Ok(number),
            other => Err(format!("`answer(start)` is stuck: {}", shown(&other))),
        }
    }

    /// What `main` prints, on a world of its own.
    fn main(&self, main: GlobalId) -> Result<String, String> {
        self.output.borrow_mut().clear();
        let value = self.call(main, vec![world()])?;
        if !is_world(&value) {
            return Err(format!("`main` is stuck: {}", shown(&value)));
        }
        Ok(String::from_utf8_lossy(&self.output.borrow()).into_owned())
    }

    fn tick(&self) -> Result<(), String> {
        let steps = self.steps.get() + 1;
        self.steps.set(steps);
        if steps > EVAL_STEPS {
            return Err("the evaluation took more steps than its bound".to_string());
        }
        Ok(())
    }

    /// True for the `match` a `decreases` puts on its fuel: `acc` is its one
    /// branch.
    fn is_fuel(&self, elim: &Elim) -> bool {
        let Elim::Match(id, _) = elim else {
            return false;
        };
        self.cx.store().match_data(*id).is_some_and(|data| {
            let branches = self.cx.store().branches(data.branches);
            data.default.is_none()
                && branches.len() == 1
                && branches.first().and_then(|branch| branch.ctor) == Some(self.acc)
        })
    }

    /// The value in weak head normal form, with the externs computed.
    ///
    /// What the driver computes never goes back into the environments of the
    /// evaluator, which hold the stuck value. A loop state is such a value,
    /// and each turn would compute every turn before it again, as often as
    /// it is used. So each stuck value is computed once and kept, by its
    /// identity: the head, and each elimination by the shared parts it holds.
    fn whnf(&self, value: Value) -> Result<Value, String> {
        let mut value = value;
        let mut met: Vec<(Vec<usize>, Value)> = Vec::new();
        let result = loop {
            self.tick()?;
            let forced = force(self.cx, value).map_err(|error| format!("{error:?}"))?;
            let Value::Rigid(head, spine) = forced else {
                break forced;
            };
            let key = identity(&head, &spine);
            if let Some((_, known)) = self.memo.borrow().get(&key) {
                break known.clone();
            }
            met.push((key, Value::Rigid(head.clone(), spine.clone())));
            if let Head::Global(id) = &head
                && let Some(op) = self.ops.get(id).copied()
                && let Some((Elim::App(args), rest)) = spine.split_first()
            {
                let answer = self.compute(op, args)?;
                value = self.resume(answer, rest)?;
                continue;
            }
            // What a binding of a call that is no term names is what that
            // call gives (rule 6 of `lang.md` 1.3). The call is computed
            // once: its answer is kept under the identity of the binding
            // alone, which every field and `match` on it reads.
            if let Head::Bound(id, env) = &head {
                let answer = if spine.is_empty() {
                    let data = self.cx.store().let_data(*id).ok_or("no binding")?;
                    let called =
                        eval(self.cx, env, data.value).map_err(|error| format!("{error:?}"))?;
                    self.whnf(called)?
                } else {
                    self.whnf(Value::Rigid(head.clone(), Spine::new()))?
                };
                value = self.resume(answer, &spine)?;
                continue;
            }
            // The fuel of a `decreases`: `acc` has one branch and no field that
            // exists, so the branch is taken whatever the proof is.
            let Some(at) = spine.iter().position(|elim| self.is_fuel(elim)) else {
                break Value::Rigid(head, spine);
            };
            let Some(Elim::Match(id, env)) = spine.get(at) else {
                break Value::Rigid(head, spine);
            };
            let data = self.cx.store().match_data(*id).ok_or("no match")?;
            let branch = self
                .cx
                .store()
                .branches(data.branches)
                .first()
                .copied()
                .ok_or("no branch")?;
            let taken = eval(self.cx, &env.push(proof()), branch.body)
                .map_err(|error| format!("{error:?}"))?;
            value = self.resume(taken, spine.get(at + 1..).unwrap_or(&[]))?;
        };
        let mut memo = self.memo.borrow_mut();
        for (key, stuck) in met {
            // The stuck value is kept with its answer so that no address in the
            // key is freed and given to another value.
            memo.insert(key, (stuck, result.clone()));
        }
        Ok(result)
    }

    /// Runs what waited on a stuck value on the value it turned out to be.
    fn resume(&self, value: Value, rest: &[Elim]) -> Result<Value, String> {
        let mut value = value;
        for elim in rest {
            value = match elim {
                Elim::App(args) => apply(self.cx, value, args.clone()),
                Elim::Proj(field, name) => project(self.cx, value, *field, *name),
                Elim::Match(id, env) => match_value(self.cx, value, *id, env.clone(), 0),
            }
            .map_err(|error| format!("{error:?}"))?;
        }
        Ok(value)
    }

    /// An argument that has to be a closed number.
    fn number(&self, args: &[Value], index: usize) -> Result<u64, String> {
        let arg = args
            .get(index)
            .cloned()
            .ok_or("an extern is short of an argument")?;
        match self.whnf(arg)? {
            Value::U64(number) => Ok(number),
            other => Err(format!(
                "an argument of an extern is stuck: {}",
                shown(&other)
            )),
        }
    }

    /// A constructor with its fields, the parameters of its type left as
    /// stand-ins: nothing reads them.
    fn ctor(&self, ctor: CtorId, fields: Vec<Value>) -> Result<Value, String> {
        let signature = self.cx.signature();
        let decl = signature.ctor(ctor).ok_or("no constructor")?;
        let former = signature.type_con(decl.type_con).ok_or("no type")?;
        let params = self.cx.store().telescope_len(former.params) as usize;
        let mut args = vec![proof(); params];
        args.extend(fields);
        Ok(Value::Ctor(ctor, Rc::from(args)))
    }

    /// A number with the equation that comes with it, as the operators give.
    fn with_equation(number: u64) -> Value {
        Value::Tuple(
            Lazy::ready(proof()),
            Rc::from(vec![Value::U64(number), proof()]),
        )
    }

    fn decision(&self, holds: bool) -> Result<Value, String> {
        self.ctor(if holds { self.yes } else { self.no }, vec![proof()])
    }

    /// One extern on its arguments, as `machine.lus` and `effects.lus` say.
    fn compute(&self, op: Op, args: &[Value]) -> Result<Value, String> {
        match op {
            Op::Add => {
                let (a, b) = (self.number(args, 0)?, self.number(args, 1)?);
                let sum = a
                    .checked_add(b)
                    .ok_or(format!("the core adds {a} and {b} with `+`, and it wraps"))?;
                Ok(Self::with_equation(sum))
            }
            Op::Sub => {
                let (a, b) = (self.number(args, 0)?, self.number(args, 1)?);
                let difference = a.checked_sub(b).ok_or(format!(
                    "the core takes {b} from {a} with `-`, and it wraps"
                ))?;
                Ok(Self::with_equation(difference))
            }
            Op::Half => Ok(Self::with_equation(self.number(args, 0)? / 2)),
            Op::Less => self.decision(self.number(args, 0)? < self.number(args, 1)?),
            Op::Equal => self.decision(self.number(args, 0)? == self.number(args, 1)?),
            Op::AddChecked => {
                let (a, b) = (self.number(args, 0)?, self.number(args, 1)?);
                match a.checked_add(b) {
                    Some(sum) => self.ctor(self.some, vec![Self::with_equation(sum)]),
                    None => self.ctor(self.none, Vec::new()),
                }
            }
            Op::Puts => {
                let text = args.get(1).cloned().ok_or("`puts` has no text")?;
                let Value::Str(id) = self.whnf(text)? else {
                    return Err("the text of `puts` is stuck".to_string());
                };
                let bytes = self.cx.store().str_bytes(id).ok_or("no string")?;
                let mut output = self.output.borrow_mut();
                output.extend_from_slice(bytes);
                output.push(b'\n');
                Ok(world())
            }
        }
    }
}

// ---- the comparison ---------------------------------------------------------

/// A function of the program by its name.
fn function_named(program: &Program, name: &str) -> Option<FuncId> {
    let index = program.functions.iter().position(|f| f.name == name)?;
    Some(FuncId::new(u32::try_from(index).ok()?))
}

/// The disagreement of one program, or `None` when both sides agree.
fn compare(text: &str, start: u64) -> Option<String> {
    let answers = match check(text, Some(start)) {
        Checked::Refused(found) => {
            let lines: Vec<String> = found.into_iter().map(|(_, line)| line).collect();
            return Some(format!(
                "the generator wrote a program the checker refuses:\n{}",
                lines.join("\n")
            ));
        }
        Checked::Ran(answers) => answers,
    };
    let program = match answers.lowered {
        Ok(program) => program,
        Err(errors) => return Some(format!("the lowering refuses the program: {errors:?}")),
    };
    let rir = print_program(&program);
    let core_value = match answers.core_value {
        Ok(value) => value,
        Err(error) => return Some(format!("the core cannot evaluate `answer(start)`: {error}")),
    };
    let core_output = match answers.core_output {
        Ok(output) => output,
        Err(error) => return Some(format!("the core cannot evaluate `main`: {error}")),
    };
    let expected = format!("{}\n", word_of(core_value));
    if core_output != expected {
        return Some(format!(
            "`main` in the core printed {core_output:?} for `answer(start)` = {core_value}, \
             not {expected:?}"
        ));
    }
    let Some(main) = program.main else {
        return Some(format!("the runtime IR has no `main`\n{rir}"));
    };
    let ran = match run_function(
        &program,
        Target::Arm64Apple,
        main,
        &[],
        RUN_STEPS,
        Strict::Yes,
    ) {
        Ok((_, outcome)) => format!(
            "{}exit {}",
            String::from_utf8_lossy(&outcome.output),
            outcome.exit
        ),
        Err(error) => format!("the interpreter stopped: {error}"),
    };
    let answer = match function_named(&program, "main_danswer") {
        Some(func) => {
            let args = [RirValue::I64(start)];
            match run_function(
                &program,
                Target::Arm64Apple,
                func,
                &args,
                RUN_STEPS,
                Strict::Yes,
            ) {
                Ok((values, _)) => format!("{values:?}"),
                Err(error) => format!("the interpreter stopped: {error}"),
            }
        }
        None => "no function `main_danswer`".to_string(),
    };
    let wanted_run = format!("{core_output}exit 0");
    let wanted_answer = format!("{:?}", vec![RirValue::I64(core_value)]);
    if ran != wanted_run || answer != wanted_answer {
        return Some(format!(
            "the core and the runtime IR disagree\n\
             the core: `answer(start)` = {core_value}, `main` printed {core_output:?}\n\
             the runtime IR: `answer` gave {answer}, `main` gave {ran:?}\n\
             the runtime IR:\n{rir}"
        ));
    }
    None
}

/// A number from the environment, decimal or `0x` hexadecimal.
fn number_from_env(name: &str) -> Option<u64> {
    let text = std::env::var(name).ok()?;
    let text = text.trim().replace('_', "");
    match text.strip_prefix("0x") {
        Some(hex) => u64::from_str_radix(hex, 16).ok(),
        None => text.parse().ok(),
    }
}

#[test]
#[ignore = "waits for lends (lang.md 4.6)"]
fn the_core_and_the_runtime_ir_agree_on_generated_programs() {
    let seed = number_from_env("LUS_SEED").unwrap_or(SEED);
    let count = number_from_env("LUS_COUNT").unwrap_or(COUNT);
    with_big_stack(move || {
        let mut failures = Vec::new();
        for k in 0..count {
            let program_seed = seed.wrapping_add(k);
            let (text, start) = Gen::new(program_seed).program();
            if let Some(failure) = compare(&text, start) {
                failures.push(format!(
                    "the program of seed {program_seed:#x}, number {k} of the batch of seed \
                     {seed:#x}:\n{failure}\nthe program:\n{text}"
                ));
            }
        }
        assert!(
            failures.is_empty(),
            "{} of {count} programs fail:\n\n{}",
            failures.len(),
            failures.join("\n\n")
        );
    });
}

#[test]
fn a_seed_gives_one_program() {
    let first = Gen::new(SEED).program();
    let again = Gen::new(SEED).program();
    let other = Gen::new(SEED.wrapping_add(1)).program();
    assert_eq!(first, again);
    assert_ne!(first, other);
}

/// What loading a program reports: the parse of the program and of the
/// library, and the modules it names, before any checking.
fn load_diagnostics(text: &str) -> Vec<String> {
    let std = repo_root().join("std").to_string_lossy().into_owned();
    let path = program_path();
    let files = WithProgram {
        path: path.clone(),
        text: text.to_string(),
    };
    let session = load(&files, &[("std".to_string(), std)], &[path]);
    session
        .diagnostics()
        .iter()
        .map(|diag| format!("{} {}", diag.code, diag.message))
        .collect()
}

#[test]
fn every_generated_program_parses() {
    let seed = number_from_env("LUS_SEED").unwrap_or(SEED);
    let count = number_from_env("LUS_COUNT").unwrap_or(COUNT);
    with_big_stack(move || {
        let mut failures = Vec::new();
        for k in 0..count {
            let program_seed = seed.wrapping_add(k);
            let (text, _) = Gen::new(program_seed).program();
            let found = load_diagnostics(&text);
            if !found.is_empty() {
                failures.push(format!(
                    "the program of seed {program_seed:#x}: {found:?}\nthe program:\n{text}"
                ));
            }
        }
        assert!(
            failures.is_empty(),
            "{} of {count} programs do not parse:\n\n{}",
            failures.len(),
            failures.join("\n\n")
        );
    });
}

#[test]
fn the_programs_of_the_tests_parse() {
    for text in [
        hole_program(),
        erased_match_program(),
        no_argument_program(),
        sum_program(),
        unused_state_program(),
        no_state_program(),
    ] {
        let found = with_big_stack({
            let text = text.clone();
            move || load_diagnostics(&text)
        });
        assert!(found.is_empty(), "{found:?}\n{text}");
    }
}

#[test]
fn the_words_follow_the_size_and_the_parity() {
    assert_eq!(word_of(0), "small even");
    assert_eq!(word_of(999), "small odd");
    assert_eq!(word_of(1000), "large even");
    assert_eq!(word_of(u64::MAX), "large odd");
}

// ---- the programs of the suite, strict ---------------------------------------

/// Where the programs of the suite are.
fn cases_dir() -> std::path::PathBuf {
    repo_root().join("compiler").join("tests").join("build")
}

#[test]
#[ignore = "waits for lends (lang.md 4.6)"]
fn every_program_of_the_suite_runs_with_its_facts_checked() {
    with_big_stack(|| {
        let mut names: Vec<String> = std::fs::read_dir(cases_dir())
            .map(|entries| {
                entries
                    .filter_map(Result::ok)
                    .filter(|entry| entry.path().join("main.lus").is_file())
                    .map(|entry| entry.file_name().to_string_lossy().into_owned())
                    .collect()
            })
            .unwrap_or_default();
        names.sort();
        assert!(names.len() >= 17, "{names:?}");
        let mut failures = Vec::new();
        for name in names {
            let dir = cases_dir();
            let text =
                std::fs::read_to_string(dir.join(&name).join("main.lus")).unwrap_or_default();
            let expected =
                std::fs::read_to_string(dir.join(format!("{name}.expected"))).unwrap_or_default();
            let program = match check(&text, None) {
                Checked::Ran(answers) => match answers.lowered {
                    Ok(program) => program,
                    Err(errors) => {
                        failures.push(format!("{name} does not lower: {errors:?}"));
                        continue;
                    }
                },
                Checked::Refused(found) => {
                    failures.push(format!("{name} does not check: {found:?}"));
                    continue;
                }
            };
            let got = match run_with(&program, Target::Arm64Apple, Steps::DEFAULT, Strict::Yes) {
                Ok(outcome) => format!(
                    "{}exit {}\n",
                    String::from_utf8_lossy(&outcome.output),
                    outcome.exit
                ),
                Err(error) => format!("the interpreter stopped: {error}\n"),
            };
            if got != expected {
                failures.push(format!("{name} printed\n{got}and not\n{expected}"));
            }
        }
        assert!(failures.is_empty(), "{}", failures.join("\n\n"));
    });
}

// ---- what erasure refuses -----------------------------------------------------

/// The codes of the diagnostics the checker gives for a program, or nothing
/// when it checks.
fn refusals(text: &str) -> Vec<u16> {
    let text = text.to_string();
    with_big_stack(move || match check(&text, None) {
        Checked::Refused(found) => found.into_iter().map(|(code, _)| code).collect(),
        Checked::Ran(_) => Vec::new(),
    })
}

/// A `main` that prints one word, for the programs below that need one.
const PLAIN_MAIN: &str = "
main = function (host: Ref Host) {
    puts(host, text = \"done\");
};
";

/// `same` is called with a hole for its runtime `a`.
fn hole_program() -> String {
    format!(
        "(Host, puts) = std.effects;

same = function (a: u64, proof: Eq(a, a)) -> u64 {{
    a
}};

leak = function (n: 0 u64, other: u64, known: Eq(n, n)) -> u64 {{
    same(a = _, proof = known)
}};
{PLAIN_MAIN}"
    )
}

#[test]
#[ignore = "waits for lends (lang.md 4.6)"]
fn a_hole_at_runtime_solved_with_an_erased_variable_is_refused() {
    // `_` stands for `a`, which runs, and unification gives it `n`, which is
    // erased: a runtime use of an erased name (`lang.md` 1.3, 2.3).
    assert_eq!(refusals(&hole_program()), vec![4001]);
}

/// A runtime `match` on an erased `Dec`.
fn erased_match_program() -> String {
    format!(
        "(Host, puts) = std.effects;

choose = function (a: u64, decided: 0 Dec(Lt(nat(a), 10))) -> u64 {{
    match decided {{
        .Yes {{ 1 }}
        .No {{ 2 }}
    }}
}};
{PLAIN_MAIN}"
    )
}

#[test]
#[ignore = "waits for lends (lang.md 4.6)"]
fn a_runtime_match_on_an_erased_value_of_two_constructors_is_refused() {
    // `Dec` has two constructors, so the match is not one rule 5 of `lang.md`
    // 1.3 allows, and there is no tag to jump on.
    assert_eq!(refusals(&erased_match_program()), vec![4003]);
}

// ---- what the generated programs found -----------------------------------------

/// A proof that computes a call with no argument.
fn no_argument_program() -> String {
    format!(
        "(Host, puts) = std.effects;

three = function () -> Nat {{
    3
}};

same: Eq(three(), 3) = .Refl;
{PLAIN_MAIN}"
    )
}

#[test]
#[ignore = "waits for lends (lang.md 4.6)"]
fn a_call_with_no_argument_is_a_call_in_the_core() {
    // `three()` is a call of a function of no parameter, and the core runs
    // its body: it is 3, so `.Refl` proves the equation (`lang.md` 2.3).
    // `three` alone is the function, which is no number.
    assert_eq!(refusals(&no_argument_program()), Vec::<u16>::new());
}

/// A sum over a binding of 2000.
fn sum_program() -> String {
    format!(
        "(Host, puts) = std.effects;

sum = function (start: u64) -> u64 {{
    first: u64 = 2000;
    second = first + 1;
    first + second
}};
{PLAIN_MAIN}"
    )
}

#[test]
#[ignore = "waits for lends (lang.md 4.6)"]
fn a_sum_over_a_binding_of_two_thousand_checks() {
    // A closed `Nat` is binary (`lang.md` 2.11), so the size of the literal
    // costs nothing: the hole of `first + second` checks at 2000 as it does
    // at 2, and nothing unfolds `add` one `.Succ` at a time.
    assert_eq!(refusals(&sum_program()), Vec::<u16>::new());
}

/// A loop whose state is mentioned by a binding nothing uses.
fn unused_state_program() -> String {
    format!(
        "(Host, puts) = std.effects;

count = function (start: u64) -> u64 {{
    loop turn (i: u64 = 0, total: u64 = start) {{
        .Yes = i < 4 else {{
            .No {{ total }}
        }};
        unused: u64 = match total < i {{
            .Yes {{ i }}
            .No {{ i }}
        }};
        self(i = i + 1, total = 161)
    }}
}};
{PLAIN_MAIN}"
    )
}

#[test]
#[ignore = "waits for lends (lang.md 4.6)"]
fn a_loop_state_mentioned_by_an_unused_binding_checks() {
    // `unused` is never read, so what it mentions is not a use at runtime,
    // and `total` is used on the way out and never on the way back to the
    // top. The program checks.
    assert_eq!(refusals(&unused_state_program()), Vec::<u16>::new());
}

/// A loop with no state that goes around forever.
fn no_state_program() -> String {
    String::from(
        "(Host, puts) = std.effects;

spin = function (n: Nat) -> u64 {
    loop forever () unbounded {
        self()
    }
};

say = function (host: Ref Host, number: u64) {
    puts(host, text = \"spun\");
};

main = function (host: Ref Host) {
    match 1 < 2 {
        .Yes { puts(host, text = \"done\"); }
        .No { say(host, number = spin(n = 0)); }
    };
};
",
    )
}

#[test]
#[ignore = "waits for lends (lang.md 4.6)"]
fn a_loop_with_no_state_lowers() {
    // A loop of no state is called where it is written; the lowering once
    // reported `Internal` for it.
    let text = no_state_program();
    let lowered = with_big_stack(move || match check(&text, None) {
        Checked::Ran(answers) => answers.lowered.map(|_| ()).map_err(|e| format!("{e:?}")),
        Checked::Refused(found) => Err(format!("{found:?}")),
    });
    assert_eq!(lowered, Ok(()));
}
