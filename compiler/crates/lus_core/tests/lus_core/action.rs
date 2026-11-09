//! Actions (rule 6 of `lang.md` 1.3), on terms and signatures made by hand
//! with `lus_core::testing`.
//!
//! The fixture is the one of the four classes: `Heap` is a token, `Thread` a
//! resource, `u64` bytes and `Fact` a fact. On top of it stand `fixed_integer_sum`,
//! which computes on literals, `successor` and `twice` of `lang.md` 1.3, and a
//! few functions that take or give a token.
//!
//! Each test declares its globals, works out the table of actions and the
//! kind of each global in the order they were declared, and reads what came
//! back: the table, what a term evaluates to, and the errors of a body.

use lus_core::check::action::{action_by_type, binds_a_new_value, call_in_erased, fill_actions};
use lus_core::check::erased::{NoSize, check_group};
use lus_core::check::nosize::SizeReason;
use lus_core::check::order::Orders;
use lus_core::check::typing::{Locals, type_of};
use lus_core::check::{CheckCode, CheckError, Datum};
use lus_core::conv::{ConvAt, ConvMode, NoSolving, convert};
use lus_core::eval::{Cx, call_is_term, eval, force};
use lus_core::level::LevelGraph;
use lus_core::quote::{QuoteMode, quote};
use lus_core::region::Region;
use lus_core::testing::Tokens;
use lus_core::value::{Env, Head, Value};
use lus_term::check::{CheckInfo, Kind};
use lus_term::error::CoreError;
use lus_term::ids::{CtorId, GlobalId, Ix, Lvl, Mark, Origin, TermId};
use lus_term::integer::{IntegerType, Operation};
use lus_term::library::{Found, Known};
use lus_term::term::{Binder, FixKind, PiClass, SortClass, Term, Unfold, Written};

/// The value, or a test that fails saying why.
fn ok<T>(result: Result<T, CoreError>) -> T {
    match result {
        Ok(value) => value,
        Err(error) => panic!("the core said: {error}"),
    }
}

// ---- the fixture ---------------------------------------------------------------

/// The fixture of tokens with what the rule is about.
struct World {
    t: Tokens,
    /// `external fixed_integer_sum: function (ghost sign: Sign, ghost width: Width, a: u64, b:
    /// u64) -> (sum: u64, same: Eq(u64, sum, sum))`, the operation of `+`,
    /// which computes on literals (`lang.md` 2.12 and 2.15).
    add_exact: GlobalId,
    /// `.Unsigned` and `.Bits64`, the keys of `u64`.
    keys: [CtorId; 2],
    /// `successor = function (x: u64) -> u64 { pair = fixed_integer_sum(.Unsigned, .Bits64,
    /// x, 1); pair.sum }`, no action.
    succ: GlobalId,
    /// `twice = function (f: function (x: u64) -> u64, n: u64) -> u64 {
    /// f(f(n)) }`.
    twice: GlobalId,
    /// `external Wrap: function (n: ghost u64) -> ghost Type`, a type that holds a
    /// term.
    wrap: GlobalId,
    /// `external mint: function (x: u64) -> Heap`: it gives a token.
    mint: GlobalId,
    /// `external freeze: tracked function (heap: Heap) -> Fact`: it takes a
    /// token and gives a fact.
    freeze: GlobalId,
    /// `external prove: function (x: u64) -> Fact`, a lemma.
    prove: GlobalId,
}

impl World {
    fn new() -> World {
        let mut t = Tokens::new();
        // Eq = type (T: Type, left: T, right: T) { Reflexivity: Self(left, left) };
        let sort = t.b.sort();
        let param = t.b.erased("T", sort);
        let under_t = t.b.var(0);
        let left = t.b.written(Written::None, "left", under_t);
        let under_left = t.b.var(1);
        let right = t.b.written(Written::None, "right", under_left);
        let eq = t.b.declare_type("Equal", &[param, left], &[right]);
        let same = t.b.var(0);
        t.b.declare_ctor(eq, "Reflexivity", &[], &[same]);
        t.b.signature
            .builtins_mut()
            .set(Known::PreludeEqual, Found::Type(eq));

        // Sign = type { Unsigned }; Width = type { Bits64 }: the keys of `u64`.
        let sign = t.b.declare_type("Sign", &[], &[]);
        let unsigned = t.b.declare_ctor(sign, "Unsigned", &[], &[]);
        let width = t.b.declare_type("Width", &[], &[]);
        let w64 = t.b.declare_ctor(width, "Bits64", &[], &[]);

        // The equation of the extern is what makes it compute; what it
        // says of the sum, and what the operation owes, are not read here.
        let sign_ty = t.b.type_con(sign);
        let sign_binder = t.b.erased("sign", sign_ty);
        let width_ty = t.b.type_con(width);
        let width_binder = t.b.erased("width", width_ty);
        let a = t.b.written(Written::None, "a", t.u64_ty);
        let b = t.b.written(Written::None, "b", t.u64_ty);
        let sum = t.b.written(Written::None, "sum", t.u64_ty);
        let head = t.b.type_con(eq);
        let (one, other) = (t.b.var(0), t.b.var(0));
        let equation = t.b.app(head, &[t.u64_ty, one, other]);
        let same = t.b.written(Written::None, "same", equation);
        let result = t.b.tuple_ty(&[sum, same]);
        let ty = t.b.pi(&[sign_binder, width_binder, a, b], result);
        let add_exact = t.b.declare("fixed_integer_sum", ty);
        t.b.signature
            .builtins_mut()
            .set(Operation::Add.known(), Found::Global(add_exact));

        let x = t.b.written(Written::None, "x", t.u64_ty);
        let ty = t.b.pi(&[x], t.u64_ty);
        // A field is read off a name: pair = fixed_integer_sum(.Unsigned, .Bits64, x,
        // 1); pair.sum.
        let (sign_key, width_key) = (t.b.ctor(unsigned), t.b.ctor(w64));
        let arg = t.b.var(0);
        let one = t.b.u64_lit(1);
        let pair = t.call(add_exact, &[sign_key, width_key, arg, one]);
        let bound = t.b.var(0);
        let sum = t.b.proj(bound, 0, "sum");
        let body = t.b.let_in("pair", result, pair, sum);
        let body = t.b.lam(&[x], body);
        let succ = t.b.define("successor", ty, body);

        let f = function_binder(&mut t, "f");
        let n = t.b.written(Written::None, "n", t.u64_ty);
        let ty = t.b.pi(&[f, n], t.u64_ty);
        // Under [f, n]: f(f(n)).
        let (inner_f, inner_n) = (t.b.var(1), t.b.var(0));
        let inner = t.b.app(inner_f, &[inner_n]);
        let outer_f = t.b.var(1);
        let body = t.b.app(outer_f, &[inner]);
        let body = t.b.lam(&[f, n], body);
        let twice = t.b.define("twice", ty, body);

        let n = t.b.written(Written::Ghost, "n", t.u64_ty);
        let sort = t.b.sort_of(SortClass::Zero);
        let ty = t.b.pi(&[n], sort);
        let wrap = t.b.declare("Wrap", ty);

        let x = t.b.written(Written::None, "x", t.u64_ty);
        let ty = t.b.pi(&[x], t.heap_ty);
        let mint = t.b.declare("mint", ty);

        let heap = t.b.written(Written::None, "heap", t.heap_ty);
        let ty = t.b.tracked_pi(&[heap], t.fact_ty);
        let freeze = t.b.declare("freeze", ty);

        let x = t.b.written(Written::None, "x", t.u64_ty);
        let ty = t.b.pi(&[x], t.fact_ty);
        let prove = t.b.declare("prove", ty);

        World {
            t,
            add_exact,
            keys: [unsigned, w64],
            succ,
            twice,
            wrap,
            mint,
            freeze,
            prove,
        }
    }

    /// `Wrap(term)`.
    fn wrap_of(&mut self, term: TermId) -> TermId {
        self.t.call(self.wrap, &[term])
    }

    /// A call that stands at a place of its own.
    fn call_at(&mut self, origin: u32, id: GlobalId, args: &[TermId]) -> TermId {
        let head = self.t.b.global(id);
        let range = self.t.b.store.add_terms(args);
        self.t.b.add_at(Term::App(head, range), Origin(origin))
    }

    /// Works out the table of actions and the kind of every global, in the
    /// order they were declared, each a group of its own.
    fn check(self, region: &Region) -> Checked<'_> {
        let count = self.t.b.signature.global_count();
        let ids: Vec<GlobalId> = (0..count).map(GlobalId::new).collect();
        self.check_groups(region, &ids.iter().map(|id| vec![*id]).collect::<Vec<_>>())
    }

    /// The same, group by group as they are given.
    fn check_groups<'r>(mut self, region: &'r Region, groups: &[Vec<GlobalId>]) -> Checked<'r> {
        let mut levels = self.t.b.level_graph();
        let mut cx = self.t.b.take_cx(region);
        let mut info = CheckInfo::default();
        let mut errors = Vec::new();
        let no_size: &NoSize<'_, 'r> = &|_, _, _, _, _| Ok(None::<SizeReason>);
        for group in groups {
            ok(fill_actions(&mut cx, &mut info, group));
            errors.extend(ok(check_group(
                &mut cx,
                &mut levels,
                &mut info,
                &mut Orders::default(),
                group,
                no_size,
            )));
        }
        Checked {
            w: self,
            cx,
            levels,
            info,
            errors,
        }
    }
}

/// `name: function (x: u64) -> u64`, a binder that holds a code address.
fn function_binder(t: &mut Tokens, name: &str) -> lus_term::term::Binder {
    let x = t.b.written(Written::None, "x", t.u64_ty);
    let ty = t.b.pi(&[x], t.u64_ty);
    t.b.written(Written::None, name, ty)
}

/// A world whose tables are worked out.
struct Checked<'r> {
    w: World,
    cx: Cx<'r>,
    levels: LevelGraph,
    info: CheckInfo,
    errors: Vec<(GlobalId, Vec<CheckError>)>,
}

impl<'r> Checked<'r> {
    fn is_action(&self, id: GlobalId) -> bool {
        self.cx.signature().is_action(id)
    }

    fn kind(&self, id: GlobalId) -> Kind {
        self.info
            .erased
            .get(id.index() as usize)
            .copied()
            .unwrap_or_default()
    }

    /// The errors of one global.
    fn errors_of(&self, id: GlobalId) -> &[CheckError] {
        match self.errors.iter().find(|(had, _)| *had == id) {
            Some((_, errors)) => errors,
            None => panic!("no such global was checked"),
        }
    }

    /// The one error of one global.
    fn only(&self, id: GlobalId) -> &CheckError {
        match self.errors_of(id) {
            [one] => one,
            other => panic!("expected one error, got {}: {other:#?}", other.len()),
        }
    }

    /// Adds a node to the store the context holds.
    fn add(&mut self, term: Term) -> TermId {
        self.cx.store_mut().add(term, Origin::CHECKER)
    }

    /// A call of a global with every argument.
    fn call(&mut self, id: GlobalId, args: &[TermId]) -> TermId {
        let head = self.add(Term::own_global(id));
        let range = self.cx.store_mut().add_terms(args);
        self.add(Term::App(head, range))
    }

    /// Whether two closed terms convert.
    fn same(&mut self, left: TermId, right: TermId) -> bool {
        let left = ok(eval(&self.cx, &Env::empty(), left));
        let right = ok(eval(&self.cx, &Env::empty(), right));
        self.same_values(Lvl(0), &left, &right)
    }

    /// Whether two values convert under that many variables.
    fn same_values(&mut self, depth: Lvl, left: &Value<'r>, right: &Value<'r>) -> bool {
        let at = ConvAt {
            depth,
            mode: ConvMode::Full,
            origin: Origin::CHECKER,
        };
        ok(convert(
            &mut self.cx,
            &mut self.levels,
            at,
            left,
            right,
            &mut NoSolving,
        ))
        .is_equal()
    }

    /// A term written back from a value, in the surface syntax.
    fn show(&mut self, depth: Lvl, value: &Value<'r>) -> String {
        let term = ok(quote(&mut self.cx, depth, value, QuoteMode::Folded));
        self.w.t.b.print_in(&self.cx, term)
    }
}

/// The error is LUS4021 at that place, about that definition when it names
/// one.
fn not_in_code(error: &CheckError, origin: u32, callee: Option<GlobalId>) {
    assert_eq!(error.code, CheckCode::ActionNotInCode);
    assert_eq!(error.code.number(), 4021);
    assert_eq!(error.origin, Origin(origin));
    let named = error.data.iter().find_map(|(_, datum)| match datum {
        Datum::Global(id) => Some(*id),
        _ => None,
    });
    assert_eq!(named, callee);
    assert_eq!(error.notes.len(), 1);
}

// ---- the table -----------------------------------------------------------------

/// A declared function is an action by its type alone: it runs or is
/// tracked, and a binder or the result is declared used once.
#[test]
fn a_declared_function_is_an_action_by_its_type() {
    let region = Region::new();
    let mut w = World::new();
    // extern shadow: ghost function (heap: ghost Heap) -> u64, which counts nothing.
    let heap = w.t.b.written(Written::Ghost, "heap", w.t.heap_ty);
    let ty = w.t.b.pi_of(&[heap], w.t.u64_ty, PiClass::Zero);
    let shadow = w.t.b.declare("shadow", ty);
    // extern stamp: function (owned: tracked u64) -> u64, by its mark.
    let owned = w.t.b.tracked("owned", w.t.u64_ty);
    let ty = w.t.b.pi(&[owned], w.t.u64_ty);
    let stamp = w.t.b.declare("stamp", ty);
    // extern peek: function (heap: ghost Heap, x: u64) -> u64: the token is
    // only mentioned.
    let heap = w.t.b.written(Written::Ghost, "heap", w.t.heap_ty);
    let x = w.t.b.written(Written::None, "x", w.t.u64_ty);
    let ty = w.t.b.pi(&[heap, x], w.t.u64_ty);
    let peek = w.t.b.declare("peek", ty);
    // extern later: function (x: u64) -> function (heap: Heap) -> u64,
    // curried: the token is taken by the function it gives.
    let heap = w.t.b.written(Written::None, "heap", w.t.heap_ty);
    let inner = w.t.b.pi(&[heap], w.t.u64_ty);
    let x = w.t.b.written(Written::None, "x", w.t.u64_ty);
    let ty = w.t.b.pi(&[x], inner);
    let later = w.t.b.declare("later", ty);
    let expected = [
        (w.t.spend, true),
        (w.t.renew, true),
        (w.t.join, true),
        (w.mint, true),
        (w.freeze, true),
        (stamp, true),
        (later, true),
        (w.t.plus, false),
        (w.add_exact, false),
        (w.prove, false),
        (w.wrap, false),
        (shadow, false),
        (peek, false),
    ];
    let checked = w.check(&region);
    for (id, action) in expected {
        assert_eq!(checked.is_action(id), action, "{id:?}");
    }
}

/// A function that runs and neither takes nor gives a value used once is no
/// action: it is a function of its arguments.
#[test]
fn a_definition_that_takes_and_gives_nothing_used_once_and_calls_no_action_is_none() {
    let region = Region::new();
    let w = World::new();
    let (succ, twice) = (w.succ, w.twice);
    let checked = w.check(&region);
    assert!(!checked.is_action(succ));
    assert!(!checked.is_action(twice));
    assert_eq!(checked.kind(succ), Kind::Runs);
    assert!(checked.errors_of(twice).is_empty());
}

/// A definition whose body calls an action is one, though its type takes
/// and gives nothing used once.
#[test]
fn a_definition_whose_body_calls_an_action_is_one() {
    let region = Region::new();
    let mut w = World::new();
    // burn = function (x: u64) -> u64 { spend(mint(x)) }
    let x = w.t.b.written(Written::None, "x", w.t.u64_ty);
    let ty = w.t.b.pi(&[x], w.t.u64_ty);
    let arg = w.t.b.var(0);
    let minted = w.t.call(w.mint, &[arg]);
    let body = w.t.call(w.t.spend, &[minted]);
    let body = w.t.b.lam(&[x], body);
    let burn = w.t.b.define("burn", ty, body);
    // again = function (x: u64) -> u64 { burn(x) }: it calls one in turn.
    let x = w.t.b.written(Written::None, "x", w.t.u64_ty);
    let ty = w.t.b.pi(&[x], w.t.u64_ty);
    let arg = w.t.b.var(0);
    let body = w.t.call(burn, &[arg]);
    let body = w.t.b.lam(&[x], body);
    let again = w.t.b.define("again", ty, body);
    let checked = w.check(&region);
    assert!(checked.is_action(burn));
    assert!(checked.is_action(again));
}

/// A mention is enough, as for what may not end: `twice(burn, 1)` hands the
/// action to someone who calls it.
#[test]
fn a_definition_that_hands_an_action_on_is_one() {
    let region = Region::new();
    let mut w = World::new();
    let x = w.t.b.written(Written::None, "x", w.t.u64_ty);
    let ty = w.t.b.pi(&[x], w.t.u64_ty);
    let arg = w.t.b.var(0);
    let minted = w.t.call(w.mint, &[arg]);
    let body = w.t.call(w.t.spend, &[minted]);
    let body = w.t.b.lam(&[x], body);
    let burn = w.t.b.define("burn", ty, body);
    // hand = function (x: u64) -> u64 { twice(burn, x) }
    let x = w.t.b.written(Written::None, "x", w.t.u64_ty);
    let ty = w.t.b.pi(&[x], w.t.u64_ty);
    let handed = w.t.b.global(burn);
    let arg = w.t.b.var(0);
    let body = w.t.call(w.twice, &[handed, arg]);
    let body = w.t.b.lam(&[x], body);
    let hand = w.t.b.define("hand", ty, body);
    let checked = w.check(&region);
    assert!(checked.is_action(hand));
}

/// A call through a parameter or a field of a key is a mention of an action
/// when the type of its callee gives a value used once (rule 6 of `lang.md`
/// 1.3): `via(make, n) { h = make(n); n }` is one, as the same body with
/// `mint` in place of `make` is. A call through a type that takes and gives
/// nothing used once is none.
#[test]
fn a_call_through_a_function_value_that_gives_a_token_makes_an_action() {
    let region = Region::new();
    let mut w = World::new();
    // Ops = type { Ops(make: function (x: u64) -> Heap) }
    let x = w.t.b.written(Written::None, "x", w.t.u64_ty);
    let make_ty = w.t.b.pi(&[x], w.t.heap_ty);
    let field = w.t.b.written(Written::None, "make", make_ty);
    let ops = w.t.b.declare_type("Ops", &[], &[]);
    w.t.b.declare_ctor(ops, "Ops", &[field], &[]);
    let ops_ty = w.t.b.type_con(ops);
    // `h: Heap = <call>; n`, under [first, n].
    let drop_after = |w: &mut World, call: TermId| {
        let n = w.t.b.var(1);
        let heap = w.t.heap_ty;
        w.t.b.let_in("h", heap, call, n)
    };
    let define = |w: &mut World, name: &str, first: Binder, body: TermId| {
        let n = w.t.b.written(Written::None, "n", w.t.u64_ty);
        let ty = w.t.b.pi(&[first, n], w.t.u64_ty);
        let body = w.t.b.lam(&[first, n], body);
        w.t.b.define(name, ty, body)
    };

    // Through a parameter, under [make, n].
    let first = w.t.b.written(Written::None, "make", make_ty);
    let (make, n) = (w.t.b.var(1), w.t.b.var(0));
    let call = w.t.b.app(make, &[n]);
    let body = drop_after(&mut w, call);
    let parameter = define(&mut w, "parameter", first, body);

    // Through a field of a key, under [ops, n].
    let name = w.t.b.name("ops");
    let first = Binder::new(name, ops_ty, Written::None, true);
    let base = w.t.b.var(1);
    let make = w.t.b.proj(base, 0, "make");
    let n = w.t.b.var(0);
    let call = w.t.b.app(make, &[n]);
    let body = drop_after(&mut w, call);
    let key = define(&mut w, "key", first, body);

    // `f(n)` with `f: function (x: u64) -> u64`, under [f, n].
    let first = function_binder(&mut w.t, "f");
    let (f, n) = (w.t.b.var(1), w.t.b.var(0));
    let body = w.t.b.app(f, &[n]);
    let plain = define(&mut w, "plain", first, body);

    let checked = w.check(&region);
    assert!(checked.is_action(parameter));
    assert!(checked.is_action(key));
    assert!(!checked.is_action(plain));
}

/// A mention in an erased position runs nothing: an argument for a binder
/// held at `ghost` and the value of a binding written `ghost` only speak of the
/// action they name.
#[test]
fn a_definition_that_only_speaks_of_an_action_is_none() {
    let region = Region::new();
    let mut w = World::new();
    let x = w.t.b.written(Written::None, "x", w.t.u64_ty);
    let ty = w.t.b.pi(&[x], w.t.u64_ty);
    let arg = w.t.b.var(0);
    let minted = w.t.call(w.mint, &[arg]);
    let body = w.t.call(w.t.spend, &[minted]);
    let body = w.t.b.lam(&[x], body);
    let burn = w.t.b.define("burn", ty, body);
    // extern note: function (f: ghost function (x: u64) -> u64, n: u64) -> u64
    let x = w.t.b.written(Written::None, "x", w.t.u64_ty);
    let f_ty = w.t.b.pi(&[x], w.t.u64_ty);
    let f = w.t.b.written(Written::Ghost, "f", f_ty);
    let n = w.t.b.written(Written::None, "n", w.t.u64_ty);
    let ty = w.t.b.pi(&[f, n], w.t.u64_ty);
    let note = w.t.b.declare("note", ty);
    // noted = function (x: u64) -> u64 { note(burn, x) }
    let x = w.t.b.written(Written::None, "x", w.t.u64_ty);
    let ty = w.t.b.pi(&[x], w.t.u64_ty);
    let named = w.t.b.global(burn);
    let arg = w.t.b.var(0);
    let body = w.t.call(note, &[named, arg]);
    let body = w.t.b.lam(&[x], body);
    let noted = w.t.b.define("noted", ty, body);
    // kept = function (x: u64) -> u64 { g: ghost function (x: u64) -> u64 =
    // burn; x }
    let x = w.t.b.written(Written::None, "x", w.t.u64_ty);
    let ty = w.t.b.pi(&[x], w.t.u64_ty);
    let named = w.t.b.global(burn);
    let rest = w.t.b.var(1);
    let body = w.t.b.let_written(Written::Ghost, "g", f_ty, named, rest);
    let body = w.t.b.lam(&[x], body);
    let kept = w.t.b.define("kept", ty, body);
    let checked = w.check(&region);
    assert!(checked.is_action(burn));
    assert!(!checked.is_action(noted));
    assert!(!checked.is_action(kept));
}

/// A cycle of forward declarations is worked out as a whole.
#[test]
fn a_cycle_that_reaches_an_action_is_made_of_actions() {
    let region = Region::new();
    let mut w = World::new();
    let x = w.t.b.written(Written::None, "x", w.t.u64_ty);
    let ty = w.t.b.pi(&[x], w.t.u64_ty);
    let forward = |w: &mut World, name: &str| {
        w.t.b.declare_global(
            name,
            ty,
            None,
            lus_term::term::Unfold::Transparent,
            lus_term::signature::GlobalKind::Def,
        )
    };
    let ping = forward(&mut w, "ping");
    let pong = forward(&mut w, "pong");
    // ping = function (x) { pong(x) }; pong = function (x) { spend(mint(ping(x))) }
    let arg = w.t.b.var(0);
    let body = w.t.call(pong, &[arg]);
    let body = w.t.b.lam(&[x], body);
    assert_eq!(w.t.b.signature.set_global_body(ping, body), Ok(()));
    let arg = w.t.b.var(0);
    let back = w.t.call(ping, &[arg]);
    let minted = w.t.call(w.mint, &[back]);
    let body = w.t.call(w.t.spend, &[minted]);
    let body = w.t.b.lam(&[x], body);
    assert_eq!(w.t.b.signature.set_global_body(pong, body), Ok(()));
    // A cycle with no action in it stays none: quiet = function (x) { quiet(x) }.
    let quiet = forward(&mut w, "quiet");
    let arg = w.t.b.var(0);
    let body = w.t.call(quiet, &[arg]);
    let body = w.t.b.lam(&[x], body);
    assert_eq!(w.t.b.signature.set_global_body(quiet, body), Ok(()));
    let mut groups: Vec<Vec<GlobalId>> = (0..ping.index())
        .map(|index| vec![GlobalId::new(index)])
        .collect();
    groups.push(vec![ping, pong]);
    groups.push(vec![quiet]);
    let mut cx = w.t.b.take_cx(&region);
    let mut info = CheckInfo::default();
    for group in &groups {
        ok(fill_actions(&mut cx, &mut info, group));
    }
    assert!(cx.signature().is_action(ping));
    assert!(cx.signature().is_action(pong));
    assert!(!cx.signature().is_action(quiet));
}

/// A binder or a result declared `linear` makes an action, and so does one
/// declared `tracked` (`lang.md` 1.3, rule 6).
#[test]
fn a_resource_makes_an_action() {
    let region = Region::new();
    let mut w = World::new();
    // extern stop: function (thread: Thread) -> u64;
    let thread = w.t.b.written(Written::None, "thread", w.t.thread_ty);
    let ty = w.t.b.pi(&[thread], w.t.u64_ty);
    let stop = w.t.b.declare("stop", ty);
    // extern start: function (x: u64) -> Thread;
    let x = w.t.b.written(Written::None, "x", w.t.u64_ty);
    let ty = w.t.b.pi(&[x], w.t.thread_ty);
    let start = w.t.b.declare("start", ty);
    // extern once: function (n: linear u64) -> u64;
    let n = w.t.b.written(Written::Once, "n", w.t.u64_ty);
    let ty = w.t.b.pi(&[n], w.t.u64_ty);
    let once = w.t.b.declare("once", ty);
    let spend = w.t.spend;
    let checked = w.check(&region);
    assert!(checked.is_action(stop));
    assert!(checked.is_action(start));
    assert!(checked.is_action(once));
    assert!(checked.is_action(spend));
}

/// "Declared of class `linear` or `tracked`" is a class that is known: a binder
/// or a result of type `T` with `T: Type` or `T: linear Type` makes no action. So
/// `absurd`, `cast` and an identity generic in such a `T` are no actions.
/// A `T: tracked Type` counts as `tracked`, and is read as known to be used
/// once where a binder makes an action (`lang.md` 1.3, rules 2 and 6): the
/// identity at such a `T` takes a token, and is one.
#[test]
fn a_binder_or_a_result_of_a_class_that_is_not_known_makes_no_action() {
    let region = Region::new();
    let mut w = World::new();
    let empty = w.t.b.declare_type("Empty", &[], &[]);
    let empty_ty = w.t.b.type_con(empty);
    // extern absurd: function (T: Type, e: Empty) -> T;
    let sort = w.t.b.sort();
    let param = w.t.b.erased("T", sort);
    let e = w.t.b.written(Written::None, "e", empty_ty);
    let result = w.t.b.var(1);
    let ty = w.t.b.pi(&[param, e], result);
    let absurd = w.t.b.declare("absurd", ty);
    let mut generic = Vec::new();
    for class in [SortClass::Any, SortClass::One, SortClass::Tracked] {
        // extern same: function (T: <sort>, x: T) -> T;
        let sort = w.t.b.sort_of(class);
        let param = w.t.b.erased("T", sort);
        let t_var = w.t.b.var(0);
        let x = w.t.b.written(Written::None, "x", t_var);
        let result = w.t.b.var(1);
        let ty = w.t.b.pi(&[param, x], result);
        generic.push((class, w.t.b.declare("same", ty)));
    }
    let checked = w.check(&region);
    assert!(!checked.is_action(absurd));
    for (class, id) in generic {
        assert_eq!(
            checked.is_action(id),
            class == SortClass::Tracked,
            "{class:?}"
        );
    }
}

/// A function with a binder of type `Heap` and a fact for a result runs, and
/// is an action.
#[test]
fn a_function_that_takes_a_token_for_a_fact_runs_and_is_an_action() {
    let region = Region::new();
    let mut w = World::new();
    // pin = function (heap: Heap) -> Fact { freeze(heap) }
    let heap = w.t.b.written(Written::None, "heap", w.t.heap_ty);
    let ty = w.t.b.pi(&[heap], w.t.fact_ty);
    let taken = w.t.b.var(0);
    let body = w.t.call(w.freeze, &[taken]);
    let body = w.t.b.lam(&[heap], body);
    let pin = w.t.b.define("pin", ty, body);
    let checked = w.check(&region);
    assert_eq!(checked.kind(pin), Kind::Runs);
    assert!(checked.is_action(pin));
    assert!(checked.errors_of(pin).is_empty());
    assert!(ok(action_by_type(
        &checked.cx,
        checked
            .cx
            .signature()
            .global(pin)
            .map(|decl| decl.ty)
            .expect("pin")
    )));
}

/// A function whose result is a type is erased whatever its binders are
/// (`lang.md` 1.2): with a binder of type `Heap` it is no action, and a call
/// of it is a term.
#[test]
fn a_function_that_takes_a_token_for_a_type_is_no_action() {
    let region = Region::new();
    let mut w = World::new();
    // Read = function (heap: Heap) -> Type { u64 }
    let heap = w.t.b.written(Written::None, "heap", w.t.heap_ty);
    let sort = w.t.b.sort();
    let ty = w.t.b.pi(&[heap], sort);
    let body = w.t.b.lam(&[heap], w.t.u64_ty);
    let read = w.t.b.define("Read", ty, body);
    let checked = w.check(&region);
    assert_eq!(checked.kind(read), Kind::Erased);
    assert!(!checked.is_action(read));
    assert!(checked.errors_of(read).is_empty());
    assert!(!ok(action_by_type(&checked.cx, ty)));
}

/// An erased definition is no action whatever its body holds, and a call
/// that is no term in it is LUS4021: nothing runs there.
#[test]
fn a_call_of_an_action_in_an_erased_function_is_refused() {
    let region = Region::new();
    let mut w = World::new();
    // lemma = function (x: u64) -> Fact { n = spend(mint(x)); prove(n) }
    let x = w.t.b.written(Written::None, "x", w.t.u64_ty);
    let ty = w.t.b.pi(&[x], w.t.fact_ty);
    let arg = w.t.b.var(0);
    let minted = w.t.call(w.mint, &[arg]);
    let spent = w.call_at(7, w.t.spend, &[minted]);
    let bound = w.t.b.var(0);
    let rest = w.t.call(w.prove, &[bound]);
    let num = w.t.u64_ty;
    let body = w.t.b.let_in("n", num, spent, rest);
    let body = w.t.b.lam(&[x], body);
    let lemma = w.t.b.define("lemma", ty, body);
    let spend = w.t.spend;
    let checked = w.check(&region);
    assert_eq!(checked.kind(lemma), Kind::Erased);
    assert!(!checked.is_action(lemma));
    not_in_code(checked.only(lemma), 7, Some(spend));
}

// ---- what a call evaluates to ----------------------------------------------------

/// `twice(successor, 1)` is `3` in a type: `successor` is a definition that is no
/// action, so the call is a term and reduces.
#[test]
fn twice_of_a_known_function_reduces_in_a_type() {
    let region = Region::new();
    let w = World::new();
    let mut checked = w.check(&region);
    let succ = checked.w.succ;
    let twice = checked.w.twice;
    let wrap = checked.w.wrap;
    let handed = checked.add(Term::own_global(succ));
    let one = checked.add(Term::Integer(IntegerType::U64, 1));
    let call = checked.call(twice, &[handed, one]);
    let written = checked.call(wrap, &[call]);
    let three = checked.add(Term::Integer(IntegerType::U64, 3));
    let expected = checked.call(wrap, &[three]);
    assert!(checked.same(written, expected));
    // And the call stands in a type: nothing is refused.
    let found = ok(call_in_erased(
        &checked.cx,
        &Locals::new(&region),
        written,
        0,
    ));
    assert_eq!(found, None);
}

/// A lambda is a code address that is closed: `twice(function (x) {
/// fixed_integer_sum(.Unsigned, .Bits64, x, 1).sum }, 1)` is `3` too.
#[test]
fn twice_of_a_lambda_that_runs_no_action_reduces() {
    let region = Region::new();
    let w = World::new();
    let mut checked = w.check(&region);
    let (twice, add_exact, num) = (checked.w.twice, checked.w.add_exact, checked.w.t.u64_ty);
    let [unsigned, w64] = checked.w.keys;
    let sign = checked.add(Term::own_ctor(unsigned));
    let width = checked.add(Term::own_ctor(w64));
    let arg = checked.add(Term::Var(Ix(0)));
    let one = checked.add(Term::Integer(IntegerType::U64, 1));
    let pair = checked.call(add_exact, &[sign, width, arg, one]);
    let sum = checked.w.t.b.name("sum");
    let body = checked.add(Term::Proj(pair, 0, sum));
    let name = checked.w.t.b.name("x");
    let binder = lus_term::term::Binder::new(name, num, Written::None, false);
    let telescope = checked.cx.store_mut().add_telescope(&[binder]);
    let lambda = checked.add(Term::Lam(telescope, body));
    let one = checked.add(Term::Integer(IntegerType::U64, 1));
    let call = checked.call(twice, &[lambda, one]);
    let three = checked.add(Term::Integer(IntegerType::U64, 3));
    assert!(checked.same(call, three));
}

/// The value of `twice(g, 1)` under `g`, a variable at level 0, unfolded as
/// far as it goes, and whether the call is a term there.
fn twice_of_a_variable<'r>(checked: &mut Checked<'r>) -> (Value<'r>, bool) {
    let twice = checked.w.twice;
    let g = checked.add(Term::Var(Ix(0)));
    let one = checked.add(Term::Integer(IntegerType::U64, 1));
    let call = checked.call(twice, &[g, one]);
    let env = Env::empty().push(checked.cx.region(), Value::var(Lvl(0)));
    let value = ok(eval(&checked.cx, &env, call));
    let value = ok(force(&checked.cx, value));
    let args = [Value::var(Lvl(0)), Value::integer(IntegerType::U64, 1)];
    let term = ok(call_is_term(&checked.cx, twice, &args, 0));
    (value, term)
}

/// `twice(g, 1)` with `g` a parameter does not reduce: a function value the
/// program holds is not known, so the call is no term.
#[test]
fn twice_of_a_parameter_does_not_reduce() {
    let region = Region::new();
    let w = World::new();
    let mut checked = w.check(&region);
    let twice = checked.w.twice;
    // `g` is a variable of the program: a parameter held at `free`.
    checked.cx.hold_in_program(Lvl(0));
    let (value, term) = twice_of_a_variable(&mut checked);
    assert!(!term);
    assert!(matches!(&value, Value::Rigid(Head::Global(id, ..), _) if *id == twice));
    checked.cx.leave_program(Lvl(0));
}

/// A variable held at `ghost` is no variable of the program (`lang.md` 2.15): a
/// term that mentions it is closed, so the call is a term and reduces to
/// `g(g(1))`. A lemma about `twice(f, n)` for every `f` rests on that.
#[test]
fn twice_of_an_erased_variable_reduces() {
    let region = Region::new();
    let w = World::new();
    let mut checked = w.check(&region);
    let (value, term) = twice_of_a_variable(&mut checked);
    assert!(term);
    assert!(matches!(&value, Value::Rigid(Head::Var(Lvl(0)), _)));
}

/// An argument that holds an action makes the call no term: `twice(burn, 1)`
/// never reduces.
#[test]
fn a_call_that_is_given_an_action_never_reduces() {
    let region = Region::new();
    let mut w = World::new();
    let x = w.t.b.written(Written::None, "x", w.t.u64_ty);
    let ty = w.t.b.pi(&[x], w.t.u64_ty);
    let arg = w.t.b.var(0);
    let minted = w.t.call(w.mint, &[arg]);
    let body = w.t.call(w.t.spend, &[minted]);
    let body = w.t.b.lam(&[x], body);
    let burn = w.t.b.define("burn", ty, body);
    let mut checked = w.check(&region);
    let twice = checked.w.twice;
    let handed = checked.add(Term::own_global(burn));
    let one = checked.add(Term::Integer(IntegerType::U64, 1));
    let call = checked.call(twice, &[handed, one]);
    let value = ok(eval(&checked.cx, &Env::empty(), call));
    let value = ok(force(&checked.cx, value));
    assert!(matches!(&value, Value::Rigid(Head::Global(id, ..), _) if *id == twice));
    // A lambda whose body runs an action is one too.
    let (mint, spend, num) = (checked.w.mint, checked.w.t.spend, checked.w.t.u64_ty);
    let arg = checked.add(Term::Var(Ix(0)));
    let minted = checked.call(mint, &[arg]);
    let body = checked.call(spend, &[minted]);
    let name = checked.w.t.b.name("x");
    let binder = lus_term::term::Binder::new(name, num, Written::None, false);
    let telescope = checked.cx.store_mut().add_telescope(&[binder]);
    let lambda = checked.add(Term::Lam(telescope, body));
    let one = checked.add(Term::Integer(IntegerType::U64, 1));
    let call = checked.call(twice, &[lambda, one]);
    let value = ok(eval(&checked.cx, &Env::empty(), call));
    assert!(matches!(&value, Value::Rigid(Head::Global(id, ..), _) if *id == twice));
    // And the action itself never unfolds, though it has a body.
    let one = checked.add(Term::Integer(IntegerType::U64, 1));
    let call = checked.call(burn, &[one]);
    let value = ok(eval(&checked.cx, &Env::empty(), call));
    assert!(matches!(&value, Value::Rigid(Head::Global(id, ..), _) if *id == burn));
}

/// `cast`-shaped and `absurd`-shaped functions are no actions, so a call of
/// one is a term: it reduces, and it stands in a type.
#[test]
fn a_cast_and_an_absurd_reduce_in_a_type() {
    let region = Region::new();
    let mut w = World::new();
    // cast = function (T: Type, x: T) -> T { x }
    let sort = w.t.b.sort();
    let param = w.t.b.erased("T", sort);
    let t_var = w.t.b.var(0);
    let x = w.t.b.written(Written::None, "x", t_var);
    let result = w.t.b.var(1);
    let ty = w.t.b.pi(&[param, x], result);
    let body = w.t.b.var(0);
    let body = w.t.b.lam(&[param, x], body);
    let cast = w.t.b.define("cast", ty, body);
    // extern absurd: function (T: Type, e: Empty) -> T;
    let empty = w.t.b.declare_type("Empty", &[], &[]);
    let empty_ty = w.t.b.type_con(empty);
    let sort = w.t.b.sort();
    let param = w.t.b.erased("T", sort);
    let e = w.t.b.written(Written::None, "e", empty_ty);
    let result = w.t.b.var(1);
    let ty = w.t.b.pi(&[param, e], result);
    let absurd = w.t.b.declare("absurd", ty);
    let mut checked = w.check(&region);
    assert!(!checked.is_action(cast));
    assert!(!checked.is_action(absurd));
    let (wrap, num) = (checked.w.wrap, checked.w.t.u64_ty);
    // Wrap(cast(u64, 3)) is Wrap(3).
    let three = checked.add(Term::Integer(IntegerType::U64, 3));
    let call = checked.call(cast, &[num, three]);
    let written = checked.call(wrap, &[call]);
    let three = checked.add(Term::Integer(IntegerType::U64, 3));
    let expected = checked.call(wrap, &[three]);
    assert!(checked.same(written, expected));
    assert_eq!(
        ok(call_in_erased(
            &checked.cx,
            &Locals::new(&region),
            written,
            0
        )),
        None
    );
    // Wrap(absurd(u64, e)) under `e: Empty` is a type like any other.
    let e = checked.add(Term::Var(Ix(0)));
    let call = checked.call(absurd, &[num, e]);
    let written = checked.call(wrap, &[call]);
    let mut locals = Locals::new(&region);
    let empty_value = ok(eval(&checked.cx, &Env::empty(), empty_ty));
    locals.push_bound(empty_value);
    assert_eq!(ok(call_in_erased(&checked.cx, &locals, written, 0)), None);
}

// ---- a binding with no definition -------------------------------------------------

/// `function (x: u64) -> u64 { a = <first>; b = <second>; b }`, and the
/// values the two names stand for where the body stands.
fn two_bindings<'r>(
    checked: &mut Checked<'r>,
    first: (GlobalId, TermId),
    second: (GlobalId, TermId),
) -> (Value<'r>, Value<'r>) {
    let num = checked.w.t.u64_ty;
    let heap = checked.w.t.heap_ty;
    let mut locals = Locals::new(checked.cx.region());
    let num_value = ok(eval(&checked.cx, &Env::empty(), num));
    locals.push_bound(num_value);
    let heap_value = ok(eval(&checked.cx, &Env::empty(), heap));
    let mut values = Vec::new();
    for (callee, arg) in [first, second] {
        let call = checked.call(callee, &[arg]);
        let bound = (heap_value, Written::None, call);
        let here = locals.len();
        ok(lus_core::check::typing::push_let(
            &mut checked.cx,
            &mut locals,
            bound,
            0,
        ));
        let env = *locals.env();
        let name = checked.add(Term::Var(Ix(0)));
        values.push(ok(eval(&checked.cx, &env, name)));
        assert_eq!(locals.len(), here + 1);
    }
    let second = values.pop().expect("two bindings");
    let first = values.pop().expect("two bindings");
    checked.cx.leave_program(Lvl(0));
    (first, second)
}

/// Two calls of one action with equal arguments are two calls, and what they
/// give are two values: `a = mint(x); b = mint(x);` does not make `a` and
/// `b` one token.
#[test]
fn two_calls_of_one_action_with_equal_arguments_are_two_values() {
    let region = Region::new();
    let w = World::new();
    let mut checked = w.check(&region);
    let mint = checked.w.mint;
    let first = checked.add(Term::Var(Ix(0)));
    // Under [x, a]: `x` is one binder further.
    let second = checked.add(Term::Var(Ix(1)));
    let (a, b) = two_bindings(&mut checked, (mint, first), (mint, second));
    // Each name is a variable of its own, with no definition.
    assert!(matches!(&a, Value::Rigid(Head::Var(Lvl(1)), _)));
    assert!(matches!(&b, Value::Rigid(Head::Var(Lvl(2)), _)));
    assert!(!checked.same_values(Lvl(3), &a, &b));
}

/// The same two bindings of a call that is a term are one value: a binding
/// is transparent (`lang.md` 2.7).
#[test]
fn two_calls_of_a_term_with_equal_arguments_are_one_value() {
    let region = Region::new();
    let w = World::new();
    let mut checked = w.check(&region);
    let succ = checked.w.succ;
    let first = checked.add(Term::Var(Ix(0)));
    let second = checked.add(Term::Var(Ix(1)));
    let (a, b) = two_bindings(&mut checked, (succ, first), (succ, second));
    assert!(checked.same_values(Lvl(3), &a, &b));
}

/// The block as a whole, evaluated: `{ a = mint(x); b = mint(x); (a, b) }`
/// holds two values that only their binding names, and they do not convert.
#[test]
fn a_binding_of_an_action_is_a_new_value_wherever_it_is_evaluated() {
    let region = Region::new();
    let w = World::new();
    let mut checked = w.check(&region);
    let (mint, heap) = (checked.w.mint, checked.w.t.heap_ty);
    // Under [x]: a = mint(x); under [x, a]: b = mint(x); under [x, a, b]: (a, b).
    let left = checked.w.t.b.name("left");
    let right = checked.w.t.b.name("right");
    let fields = [
        lus_term::term::Binder::new(left, heap, Written::None, false),
        lus_term::term::Binder::new(right, heap, Written::None, false),
    ];
    let telescope = checked.cx.store_mut().add_telescope(&fields);
    let pair_ty = checked.add(Term::TupleTy(telescope, None));
    let (a, b) = (checked.add(Term::Var(Ix(1))), checked.add(Term::Var(Ix(0))));
    let range = checked.cx.store_mut().add_terms(&[a, b]);
    let pair = checked.add(Term::Tuple(pair_ty, range));
    let name_a = checked.w.t.b.name("a");
    let name_b = checked.w.t.b.name("b");
    let arg = checked.add(Term::Var(Ix(1)));
    let second = checked.call(mint, &[arg]);
    let inner = checked.cx.store_mut().add_let(lus_term::term::LetData {
        name: name_b,
        ty: heap,
        written: Written::None,
        value: second,
        body: pair,
    });
    let inner = checked.add(Term::Let(inner));
    let arg = checked.add(Term::Var(Ix(0)));
    let first = checked.call(mint, &[arg]);
    let outer = checked.cx.store_mut().add_let(lus_term::term::LetData {
        name: name_a,
        ty: heap,
        written: Written::None,
        value: first,
        body: inner,
    });
    let block = checked.add(Term::Let(outer));
    let env = Env::empty().push(&region, Value::var(Lvl(0)));
    let Value::Tuple(_, fields) = ok(eval(&checked.cx, &env, block)) else {
        panic!("the block gives a tuple");
    };
    let (a, b) = (fields[0], fields[1]);
    assert!(matches!(&a, Value::Rigid(Head::Bound(..), _)));
    assert!(matches!(&b, Value::Rigid(Head::Bound(..), _)));
    assert!(!checked.same_values(Lvl(1), &a, &b));
    // Each is itself, and is written back as the binding it is.
    assert!(checked.same_values(Lvl(1), &a, &a));
    assert!(checked.show(Lvl(1), &a).contains("mint("));
}

/// A call through a function value that is not known is bound, and its name
/// is a new value: `y = g(1)` with `g` a parameter.
#[test]
fn a_call_through_a_parameter_is_bound() {
    let region = Region::new();
    for (in_program, new) in [
        (true, true),
        // A variable held at `ghost` only mentions a function.
        (false, false),
    ] {
        let w = World::new();
        let mut checked = w.check(&region);
        let twice = checked.w.twice;
        let g = checked.add(Term::Var(Ix(0)));
        let one = checked.add(Term::Integer(IntegerType::U64, 1));
        let range = checked.cx.store_mut().add_terms(&[one]);
        let through = checked.add(Term::App(g, range));
        let g = checked.add(Term::Var(Ix(0)));
        let one = checked.add(Term::Integer(IntegerType::U64, 1));
        let given = checked.call(twice, &[g, one]);
        let mut locals = Locals::new(&region);
        let function = {
            let x = checked.w.t.b.name("x");
            let num = checked.w.t.u64_ty;
            let binder = lus_term::term::Binder::new(x, num, Written::None, false);
            let telescope = checked.cx.store_mut().add_telescope(&[binder]);
            let ty = checked.add(Term::Pi(telescope, num, PiClass::Computed));
            ok(eval(&checked.cx, &Env::empty(), ty))
        };
        locals.push_bound(function);
        if in_program {
            checked.cx.hold_in_program(Lvl(0));
        }
        for value in [through, given] {
            assert_eq!(
                ok(binds_a_new_value(&checked.cx, &locals, value, 0)),
                new,
                "in the program: {in_program}"
            );
        }
        checked.cx.leave_program(Lvl(0));
    }
}

// ---- where a call that is no term stands --------------------------------------------

/// `function (heap: Heap, x: u64) -> u64 { <body> }`, checked, with the
/// body built under `[heap, x]`.
fn with_a_heap(
    region: &Region,
    build: impl FnOnce(&mut World) -> TermId,
) -> (Checked<'_>, GlobalId) {
    let mut w = World::new();
    let heap = w.t.b.written(Written::None, "heap", w.t.heap_ty);
    let x = w.t.b.written(Written::None, "x", w.t.u64_ty);
    let ty = w.t.b.pi(&[heap, x], w.t.u64_ty);
    let body = build(&mut w);
    let body = w.t.b.lam(&[heap, x], body);
    let subject = w.t.b.define("subject", ty, body);
    (w.check(region), subject)
}

/// A call of an action in a type is refused: the type of a binder is an
/// erased position, and no code runs there.
#[test]
fn a_call_of_an_action_in_a_type_is_refused() {
    let region = Region::new();
    let (checked, subject) = with_a_heap(&region, |w| {
        // w: Wrap(spend(heap)) = 0; spend(heap). The pass compares no
        // type, so any value stands for one of that type.
        let heap = w.t.b.var(1);
        let spent = w.call_at(7, w.t.spend, &[heap]);
        let ty = w.wrap_of(spent);
        let value = w.t.b.u64_lit(0);
        let held = w.t.b.var(2);
        let rest = w.t.call(w.t.spend, &[held]);
        w.t.b.let_in("w", ty, value, rest)
    });
    let spend = checked.w.t.spend;
    not_in_code(checked.only(subject), 7, Some(spend));
}

/// A call of an action in a binding written `ghost` is refused: the binding is
/// an erased position.
#[test]
fn a_call_of_an_action_in_a_binding_held_at_zero_is_refused() {
    let region = Region::new();
    let (checked, subject) = with_a_heap(&region, |w| {
        // n: ghost u64 = spend(heap); spend(heap)
        let heap = w.t.b.var(1);
        let value = w.call_at(7, w.t.spend, &[heap]);
        let heap = w.t.b.var(2);
        let rest = w.t.call(w.t.spend, &[heap]);
        let num = w.t.u64_ty;
        w.t.b.let_written(Written::Ghost, "n", num, value, rest)
    });
    let spend = checked.w.t.spend;
    not_in_code(checked.only(subject), 7, Some(spend));
}

/// An argument for a binder held at `ghost` is an erased position too.
#[test]
fn a_call_of_an_action_as_an_erased_argument_is_refused() {
    let region = Region::new();
    let (checked, subject) = with_a_heap(&region, |w| {
        // extern ignore: function (n: ghost u64, x: u64) -> u64;
        // m = spend(heap); ignore(spend(heap), m)
        let n = w.t.b.written(Written::Ghost, "n", w.t.u64_ty);
        let x = w.t.b.written(Written::None, "x", w.t.u64_ty);
        let ty = w.t.b.pi(&[n, x], w.t.u64_ty);
        let ignore = w.t.b.declare("ignore", ty);
        let heap = w.t.b.var(1);
        let value = w.t.call(w.t.spend, &[heap]);
        let heap = w.t.b.var(2);
        let erased = w.call_at(7, w.t.spend, &[heap]);
        let bound = w.t.b.var(0);
        let rest = w.t.call(ignore, &[erased, bound]);
        let num = w.t.u64_ty;
        w.t.b.let_in("m", num, value, rest)
    });
    let spend = checked.w.t.spend;
    not_in_code(checked.only(subject), 7, Some(spend));
}

/// A binding with no mark whose value is a call that is no term is a call in
/// code, whatever the class of what it gives: `pinned = freeze(heap);` uses
/// the token once, and `pinned` is a fact held at `ghost`.
#[test]
fn a_binding_of_a_call_that_gives_a_fact_is_a_call_in_code() {
    let region = Region::new();
    let (checked, subject) = with_a_heap(&region, |w| {
        // pinned = freeze(heap); x
        let heap = w.t.b.var(1);
        let value = w.t.call(w.freeze, &[heap]);
        let rest = w.t.b.var(1);
        let fact = w.t.fact_ty;
        w.t.b.let_in("pinned", fact, value, rest)
    });
    assert!(checked.errors_of(subject).is_empty());
    // The binding is erased: only its result is held, at the class of its
    // type.
    assert_eq!(checked.info.let_marks.last(), Some(&Mark::Erased));
}

/// The call is counted: the token it takes is taken. Used again after it,
/// the token is used twice.
#[test]
fn a_binding_of_a_call_that_gives_a_fact_takes_its_token() {
    let region = Region::new();
    let (checked, subject) = with_a_heap(&region, |w| {
        // pinned = freeze(heap); spend(heap)
        let heap = w.t.b.add_at(Term::Var(Ix(1)), Origin(5));
        let value = w.t.call(w.freeze, &[heap]);
        let heap = w.t.b.add_at(Term::Var(Ix(2)), Origin(6));
        let rest = w.t.call(w.t.spend, &[heap]);
        let fact = w.t.fact_ty;
        w.t.b.let_in("pinned", fact, value, rest)
    });
    let error = checked.only(subject);
    assert_eq!(error.code, CheckCode::Usage);
    assert_eq!(error.origin, Origin(6));
    assert!(error.data.contains(&("mark", Datum::Mark(Mark::Tracked))));
    assert!(
        error
            .data
            .contains(&("count", Datum::Text("more than once")))
    );
    assert_eq!(error.related, vec![(Origin(5), "first use")]);
}

/// The same call under a written `ghost` is refused: there the binding is an
/// erased position, and the call is no call in code.
#[test]
fn the_same_binding_written_zero_is_refused() {
    let region = Region::new();
    let (checked, subject) = with_a_heap(&region, |w| {
        // pinned: ghost Fact = freeze(heap); spend(heap)
        let heap = w.t.b.var(1);
        let value = w.call_at(7, w.freeze, &[heap]);
        let heap = w.t.b.var(2);
        let rest = w.t.call(w.t.spend, &[heap]);
        let fact = w.t.fact_ty;
        w.t.b
            .let_written(Written::Ghost, "pinned", fact, value, rest)
    });
    let freeze = checked.w.freeze;
    not_in_code(checked.only(subject), 7, Some(freeze));
}

/// A binding whose value is a term and whose type is of class `ghost` is an
/// erased position: its value counts nothing.
#[test]
fn a_binding_of_a_term_that_gives_a_fact_is_erased() {
    let region = Region::new();
    let (checked, subject) = with_a_heap(&region, |w| {
        // known = prove(x); spend(heap)
        let x = w.t.b.var(0);
        let value = w.t.call(w.prove, &[x]);
        let heap = w.t.b.var(2);
        let rest = w.t.call(w.t.spend, &[heap]);
        let fact = w.t.fact_ty;
        w.t.b.let_in("known", fact, value, rest)
    });
    assert!(checked.errors_of(subject).is_empty());
}

/// A tracked function emits no code, so an action that runs has nowhere to
/// run in it: it calls tracked functions only.
#[test]
fn a_call_of_an_action_that_runs_in_a_tracked_function_is_refused() {
    let region = Region::new();
    let mut w = World::new();
    // tracked function (heap: Heap, other: Heap) -> Heap { n = spend(heap); other }
    let heap = w.t.b.written(Written::None, "heap", w.t.heap_ty);
    let other = w.t.b.written(Written::None, "other", w.t.heap_ty);
    let ty = w.t.b.tracked_pi(&[heap, other], w.t.heap_ty);
    let taken = w.t.b.var(1);
    let head = w.t.b.add_at(Term::own_global(w.t.spend), Origin(7));
    let value = w.t.b.app(head, &[taken]);
    let rest = w.t.b.var(1);
    let num = w.t.u64_ty;
    let body = w.t.b.let_in("n", num, value, rest);
    let body = w.t.b.lam(&[heap, other], body);
    let subject = w.t.b.define("subject", ty, body);
    let spend = w.t.spend;
    let checked = w.check(&region);
    assert_eq!(checked.kind(subject), Kind::Tracked);
    not_in_code(checked.only(subject), 7, Some(spend));
}

/// A call of a tracked function from a tracked function is nothing at
/// runtime, and is accepted.
#[test]
fn a_call_of_a_tracked_function_in_a_tracked_function_is_accepted() {
    let region = Region::new();
    let mut w = World::new();
    // tracked function (heap: Heap, other: Heap) -> Heap { both = join(heap, other); both }
    let heap = w.t.b.written(Written::None, "heap", w.t.heap_ty);
    let other = w.t.b.written(Written::None, "other", w.t.heap_ty);
    let ty = w.t.b.tracked_pi(&[heap, other], w.t.heap_ty);
    let (left, right) = (w.t.b.var(1), w.t.b.var(0));
    let value = w.t.call(w.t.join, &[left, right]);
    let rest = w.t.b.var(0);
    let heap_ty = w.t.heap_ty;
    let body = w.t.b.let_in("both", heap_ty, value, rest);
    let body = w.t.b.lam(&[heap, other], body);
    let subject = w.t.b.define("subject", ty, body);
    let checked = w.check(&region);
    assert_eq!(checked.kind(subject), Kind::Tracked);
    assert!(checked.is_action(subject));
    assert!(checked.errors_of(subject).is_empty());
}

/// `function (g: function (x: u64) -> u64, x: u64) -> u64 { <body> }`,
/// checked, with the body built under `[g, x]`.
fn with_a_function(
    region: &Region,
    build: impl FnOnce(&mut World) -> TermId,
) -> (Checked<'_>, GlobalId) {
    let mut w = World::new();
    let g = function_binder(&mut w.t, "g");
    let x = w.t.b.written(Written::None, "x", w.t.u64_ty);
    let ty = w.t.b.pi(&[g, x], w.t.u64_ty);
    let body = build(&mut w);
    let body = w.t.b.lam(&[g, x], body);
    let subject = w.t.b.define("subject", ty, body);
    (w.check(region), subject)
}

/// `twice(g, 1)` with `g` a parameter is bound in code, and accepted: the
/// call runs where it stands.
#[test]
fn twice_of_a_parameter_is_bound_in_code() {
    let region = Region::new();
    let (checked, subject) = with_a_function(&region, |w| {
        // y = twice(g, 1); y
        let g = w.t.b.var(1);
        let one = w.t.b.u64_lit(1);
        let value = w.t.call(w.twice, &[g, one]);
        let rest = w.t.b.var(0);
        let num = w.t.u64_ty;
        w.t.b.let_in("y", num, value, rest)
    });
    assert!(checked.errors_of(subject).is_empty());
    // It calls no action, so it is none itself.
    assert!(!checked.is_action(subject));
}

/// The same call in a type is no term, and is refused (`lang.md` 1.3,
/// rule 6).
#[test]
fn twice_of_a_parameter_in_a_type_is_refused() {
    let region = Region::new();
    let (checked, subject) = with_a_function(&region, |w| {
        // w: Wrap(twice(g, 1)) = any; x
        let g = w.t.b.var(1);
        let one = w.t.b.u64_lit(1);
        let call = w.call_at(7, w.twice, &[g, one]);
        let ty = w.wrap_of(call);
        let value = w.t.b.u64_lit(0);
        let rest = w.t.b.var(1);
        w.t.b.let_in("w", ty, value, rest)
    });
    let twice = checked.w.twice;
    not_in_code(checked.only(subject), 7, Some(twice));
}

/// A call through the parameter itself in a type is no term either, and the
/// error names no definition.
#[test]
fn a_call_through_a_parameter_in_a_type_is_refused() {
    let region = Region::new();
    let (checked, subject) = with_a_function(&region, |w| {
        // w: Wrap(g(1)) = any; x
        let g = w.t.b.var(1);
        let one = w.t.b.u64_lit(1);
        let range = w.t.b.store.add_terms(&[one]);
        let call = w.t.b.add_at(Term::App(g, range), Origin(7));
        let ty = w.wrap_of(call);
        let value = w.t.b.u64_lit(0);
        let rest = w.t.b.var(1);
        w.t.b.let_in("w", ty, value, rest)
    });
    not_in_code(checked.only(subject), 7, None);
}

/// A function held at `ghost` only mentions a code address, as the `f` of
/// `congruence` does: a call through it in a type is a term.
#[test]
fn a_call_through_an_erased_parameter_in_a_type_is_a_term() {
    let region = Region::new();
    let mut w = World::new();
    // function (g: ghost function (x: u64) -> u64, x: u64) -> u64 {
    //     w: Wrap(twice(g, g(1))) = any; x
    // }
    let g = function_binder(&mut w.t, "g");
    let g = lus_term::term::Binder {
        written: Written::Ghost,
        ..g
    };
    let x = w.t.b.written(Written::None, "x", w.t.u64_ty);
    let ty = w.t.b.pi(&[g, x], w.t.u64_ty);
    let callee = w.t.b.var(1);
    let one = w.t.b.u64_lit(1);
    let through = w.t.b.app(callee, &[one]);
    let handed = w.t.b.var(1);
    let call = w.t.call(w.twice, &[handed, through]);
    let wrapped = w.wrap_of(call);
    let value = w.t.b.u64_lit(0);
    let rest = w.t.b.var(1);
    let body = w.t.b.let_in("w", wrapped, value, rest);
    let body = w.t.b.lam(&[g, x], body);
    let subject = w.t.b.define("subject", ty, body);
    let checked = w.check(&region);
    assert!(checked.errors_of(subject).is_empty());
}

/// The type of a term is found with the binding of a call that is no term
/// as a variable: nothing unfolds it.
#[test]
fn typing_does_not_unfold_a_binding_of_an_action() {
    let region = Region::new();
    let w = World::new();
    let mut checked = w.check(&region);
    let (mint, heap) = (checked.w.mint, checked.w.t.heap_ty);
    // { a = mint(1); a }: a `Heap`.
    let one = checked.add(Term::Integer(IntegerType::U64, 1));
    let value = checked.call(mint, &[one]);
    let body = checked.add(Term::Var(Ix(0)));
    let name = checked.w.t.b.name("a");
    let bound = checked.cx.store_mut().add_let(lus_term::term::LetData {
        name,
        ty: heap,
        written: Written::None,
        value,
        body,
    });
    let block = checked.add(Term::Let(bound));
    let mut locals = Locals::new(&region);
    let found = ok(type_of(
        &mut checked.cx,
        &mut checked.levels,
        &mut locals,
        block,
    ));
    let expected = ok(eval(&checked.cx, &Env::empty(), heap));
    assert!(checked.same_values(Lvl(0), &found, &expected));
    assert!(locals.is_empty());
}

// ---- a loop ----------------------------------------------------------------------

/// A `loop` as the core writes it, at a place of its own: a local function
/// that may call itself, applied where it stands to the start values of its
/// states, or standing bare when it has none (`lang.md` 2.14). The body
/// stands under the states and then the loop itself.
fn a_loop(
    t: &mut Tokens,
    origin: u32,
    states: &[Binder],
    result: TermId,
    body: TermId,
    starts: &[TermId],
) -> TermId {
    let fix = t.b.fix_of_kind(
        "again",
        FixKind::Loop,
        states,
        result,
        body,
        Unfold::Transparent,
    );
    let Some(node) = t.b.store.term(fix) else {
        panic!("the loop is in the store");
    };
    let fix = t.b.add_at(node, Origin(origin));
    match starts.is_empty() {
        true => fix,
        false => t.b.app(fix, starts),
    }
}

/// `loop (i: u64 = <i>, heap: <mark> Heap = <heap>) { i }`: a loop that
/// carries a `Heap` as a state and gives a number.
fn counting_loop(t: &mut Tokens, origin: u32, mark: Written, i: TermId, heap: TermId) -> TermId {
    let count = t.b.written(Written::None, "i", t.u64_ty);
    let carried = t.b.written(mark, "heap", t.heap_ty);
    // Under [i, heap, again]: i.
    let body = t.b.var(2);
    let result = t.u64_ty;
    a_loop(t, origin, &[count, carried], result, body, &[i, heap])
}

/// A loop is a function called where it is written, so one that carries a
/// token as a state is an action there, as a call of a function of its type
/// is, and the definition that runs it is one: its own type takes and gives
/// nothing used once (`lang.md` 2.14 and rule 6 of 1.3). A state held at `ghost`
/// only mentions the token.
#[test]
fn a_loop_that_carries_a_token_makes_an_action() {
    let region = Region::new();
    for (mark, action) in [
        (Written::None, true),
        (Written::Tracked, true),
        (Written::Ghost, false),
    ] {
        let mut w = World::new();
        // function (heap: ghost Heap, x: u64) -> u64 {
        //     loop (i: u64 = x, heap: <mark> Heap = heap) { i }
        // }
        // The table reads the body as it is written; what it counts is
        // not read here.
        let heap = w.t.b.written(Written::Ghost, "heap", w.t.heap_ty);
        let x = w.t.b.written(Written::None, "x", w.t.u64_ty);
        let ty = w.t.b.pi(&[heap, x], w.t.u64_ty);
        let (start, held) = (w.t.b.var(0), w.t.b.var(1));
        let body = counting_loop(&mut w.t, 7, mark, start, held);
        let body = w.t.b.lam(&[heap, x], body);
        let subject = w.t.b.define("subject", ty, body);
        let checked = w.check(&region);
        assert_eq!(checked.is_action(subject), action, "{mark:?}");
    }
}

/// A binding of a loop that carries a token, or whose value holds one, has
/// no definition: its name is a new value, as the name of a call of an
/// action is, inside a block as at the head. A loop that takes and gives no
/// value used once is a term, and its binding is transparent.
#[test]
fn a_binding_of_a_loop_that_takes_or_gives_a_token_is_a_new_value() {
    let region = Region::new();
    let mut w = World::new();
    let (u64_ty, heap_ty) = (w.t.u64_ty, w.t.heap_ty);
    // All under [heap: Heap, x: u64].
    // loop (i: u64 = x, heap = heap) { i }
    let (x, heap) = (w.t.b.var(0), w.t.b.var(1));
    let carries = counting_loop(&mut w.t, 0, Written::None, x, heap);
    // { j = x; loop (i: u64 = j, heap = heap) { i } }
    let (j, heap) = (w.t.b.var(0), w.t.b.var(2));
    let inner = counting_loop(&mut w.t, 0, Written::None, j, heap);
    let x = w.t.b.var(0);
    let in_a_block = w.t.b.let_in("j", u64_ty, x, inner);
    // loop (i: u64 = x) -> Heap { heap }: the value holds the token.
    let count = w.t.b.written(Written::None, "i", u64_ty);
    let (x, held) = (w.t.b.var(0), w.t.b.var(3));
    let gives = a_loop(&mut w.t, 0, &[count], heap_ty, held, &[x]);
    // loop () -> Heap { heap }: one of no state is read by its value.
    let held = w.t.b.var(2);
    let bare = a_loop(&mut w.t, 0, &[], heap_ty, held, &[]);
    // loop (i: u64 = x) -> u64 { i }: a term.
    let count = w.t.b.written(Written::None, "i", u64_ty);
    let (x, i) = (w.t.b.var(0), w.t.b.var(1));
    let counts = a_loop(&mut w.t, 0, &[count], u64_ty, i, &[x]);
    // loop (i: u64 = x, heap: ghost Heap = heap) { i }: a term too.
    let (x, heap) = (w.t.b.var(0), w.t.b.var(1));
    let mentions = counting_loop(&mut w.t, 0, Written::Ghost, x, heap);
    let mut checked = w.check(&region);
    let mut locals = Locals::new(&region);
    let heap = ok(eval(&checked.cx, &Env::empty(), heap_ty));
    let num = ok(eval(&checked.cx, &Env::empty(), u64_ty));
    locals.push_bound(heap);
    locals.push_bound(num);
    for (value, new) in [
        (carries, true),
        (in_a_block, true),
        (gives, true),
        (bare, true),
        (counts, false),
        (mentions, false),
    ] {
        assert_eq!(
            ok(binds_a_new_value(&checked.cx, &locals, value, 0)),
            new,
            "{value:?}"
        );
    }
    // done = { j = x; loop (...) { i } }; done: the name is the binding,
    // and the loop is never run in its place.
    let body = checked.add(Term::Var(Ix(0)));
    let name = checked.w.t.b.name("done");
    let bound = checked.cx.store_mut().add_let(lus_term::term::LetData {
        name,
        ty: u64_ty,
        written: Written::None,
        value: in_a_block,
        body,
    });
    let block = checked.add(Term::Let(bound));
    let found = ok(eval(&checked.cx, locals.env(), block));
    assert!(
        matches!(&found, Value::Rigid(Head::Bound(..), _)),
        "{found:?}"
    );
}

/// A loop that carries a token is a call that is no term, so in a type it
/// is refused, and the error names no definition (`lang.md` 1.3, rule 6). A
/// loop whose state holds the token at `ghost` stands there.
#[test]
fn a_loop_that_carries_a_token_in_a_type_is_refused() {
    let region = Region::new();
    for (mark, refused) in [(Written::None, true), (Written::Ghost, false)] {
        let (checked, subject) = with_a_heap(&region, |w| {
            // w: Wrap(loop (i: u64 = x, heap: <mark> Heap = heap) { i }) = 0;
            // spend(heap). The type only mentions the token.
            let (x, heap) = (w.t.b.var(0), w.t.b.var(1));
            let counted = counting_loop(&mut w.t, 7, mark, x, heap);
            let ty = w.wrap_of(counted);
            let value = w.t.b.u64_lit(0);
            let held = w.t.b.var(2);
            let rest = w.t.call(w.t.spend, &[held]);
            w.t.b.let_in("w", ty, value, rest)
        });
        match refused {
            true => not_in_code(checked.only(subject), 7, None),
            false => assert!(
                checked.errors_of(subject).is_empty(),
                "{:#?}",
                checked.errors_of(subject)
            ),
        }
    }
}
