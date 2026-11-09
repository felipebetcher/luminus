//! A vector literal whose items are all closed is a value form, a vector
//! constant, read as it is written: `splat(x).v`, then `insert(v, i, x,
//! inside).result` for each other item, on integer literals (`lang.md`
//! 2.10, 2.15). On such operands `splat` and `insert` each give that form in
//! one step, and on any other they are externs with no equation.

use crate::fixture;
use fixture::{Fx, HERE};
use lus_kernel::eval::{eval, whnf};
use lus_kernel::strict::{self, Outcome, Stuck};
use lus_kernel::typing::{Context, Forms, Local, is_value_form};
use lus_kernel::value::{Elim, Env, Value, ValueKind};
use lus_kernel::vectors;
use lus_kernel::{Kernel, Refusal, Why};
use lus_term::ids::{Class, CtorId, GlobalId, Lvl, Mark, Origin, TermId};
use lus_term::integer::IntegerType;
use lus_term::library::{Found, Known};
use lus_term::signature::GlobalKind;
use lus_term::term::{Binder, SortClass};

/// The pieces of `simd.lus` and `fixed_integers.lus` a vector constant is made
/// of, typed as the library types them, over the fixture's integer types.
/// Every lane here is unsigned, so `pattern` is `natural` of the lane.
struct Simd {
    fx: Fx,
    unsigned: CtorId,
    widths: [CtorId; 4],
    counts: [CtorId; 6],
    vector: GlobalId,
    lane: GlobalId,
    splat: GlobalId,
    insert: GlobalId,
    /// `same = function (x: u64) -> u64 { x }`: an item that is closed and
    /// no literal.
    same: GlobalId,
    /// `external opaque: u64`: an item that is no value form.
    opaque: GlobalId,
}

/// The four steps of a chain of calls, from the keys in.
const KEYS: usize = 3;

impl Simd {
    fn new() -> Simd {
        let mut fx = Fx::new();
        let known = *fx.b.signature.builtins();
        let missing = "the fixture declares the integer types";
        let integer = known
            .global(Known::FixedIntegersFixedInteger)
            .expect(missing);
        let sign_type = known.type_con(Known::FixedIntegersSign).expect(missing);
        let width_type = known.type_con(Known::FixedIntegersWidth).expect(missing);
        let unsigned = known.ctor(Known::FixedIntegersSignUnsigned).expect(missing);
        let widths = known
            .ctors(Known::WIDTHS)
            .map(|width| width.expect(missing));
        let nat = fx.nat_ty();

        // extern nat: function (width: Width, x: FixedInteger(.Unsigned, width)) -> Natural;
        let width_ty = fx.b.type_con(width_type);
        let width = fx.erased("width", width_ty);
        let unsigned_key = fx.ctor(unsigned);
        let width_var = fx.var(0);
        let x_ty = fx.call(integer, &[unsigned_key, width_var]);
        let x = fx.many("x", x_ty);
        let nat_fn = fx.b.pi(&[width, x], nat);
        let nat_of = fx.declare("natural", nat_fn, None, GlobalKind::Extern, true);

        // pattern = function (sign: Sign, width: Width,
        //     x: FixedInteger(.Unsigned, width)) -> Natural { nat(width, x) };
        let binders = |fx: &mut Fx| {
            let sign_ty = fx.b.type_con(sign_type);
            let sign = fx.erased("sign", sign_ty);
            let width_ty = fx.b.type_con(width_type);
            let width = fx.erased("width", width_ty);
            let unsigned_key = fx.ctor(unsigned);
            let width_var = fx.var(0);
            let x_ty = fx.call(integer, &[unsigned_key, width_var]);
            let x = fx.many("x", x_ty);
            [sign, width, x]
        };
        let (width_var, x_var) = (fx.var(1), fx.var(0));
        let body = fx.call(nat_of, &[width_var, x_var]);
        let params = binders(&mut fx);
        let lam = fx.b.lam(&params, body);
        let params = binders(&mut fx);
        let nat = fx.nat_ty();
        let pattern_ty = fx.b.pi(&params, nat);
        let pattern = fx.define("pattern", pattern_ty, lam, true);

        // Lanes = ghost type { X2, X4, X8, X16, X32, X64 };
        let lanes_type = fx.b.declare_type_of("Lanes", &[], &[], Some(Class::Zero));
        let counts = ["X2", "X4", "X8", "X16", "X32", "X64"]
            .map(|name| fx.b.declare_ctor(lanes_type, name, &[], &[]));

        // The keys `sign: constant Sign, width: constant Width, lanes: constant
        // Lanes`, each a binder of the given mark.
        let keys = |fx: &mut Fx, mark: Mark, key: bool| -> [Binder; KEYS] {
            let sign_ty = fx.b.type_con(sign_type);
            let width_ty = fx.b.type_con(width_type);
            let lanes_ty = fx.b.type_con(lanes_type);
            [("sign", sign_ty), ("width", width_ty), ("lanes", lanes_ty)].map(|(name, ty)| {
                let mut binder = fx.b.binder(mark, name, ty);
                binder.key = key;
                binder
            })
        };

        // extern Vector: function (sign: Sign, width: Width, lanes: Lanes) -> free Type;
        let params = keys(&mut fx, Mark::Many, false);
        let many = fx.b.sort_of(SortClass::Many);
        let vector_ty = fx.b.pi(&params, many);
        let vector = fx.declare("Vector", vector_ty, None, GlobalKind::Extern, true);
        // `Vector(sign, width, lanes)` with the keys at those indices.
        let vector_at = |fx: &mut Fx, sign: u32, width: u32, lanes: u32| {
            let args = [fx.var(sign), fx.var(width), fx.var(lanes)];
            fx.call(vector, &args)
        };

        // extern lane: function (sign: Sign, width: Width, lanes: Lanes,
        //     v: Vector(sign, width, lanes), i: Natural) -> Natural;
        let [sign, width, lanes] = keys(&mut fx, Mark::Erased, false);
        let v_ty = vector_at(&mut fx, 2, 1, 0);
        let v = fx.erased("v", v_ty);
        let nat = fx.nat_ty();
        let i = fx.erased("i", nat);
        let nat = fx.nat_ty();
        let lane_ty = fx.b.pi(&[sign, width, lanes, v, i], nat);
        let lane = fx.declare("lane", lane_ty, None, GlobalKind::Extern, true);

        // extern splat: function (sign: const Sign, width: const Width,
        //     lanes: const Lanes, x: FixedInteger(sign, width))
        //     -> (v: Vector(sign, width, lanes));
        let [sign, width, lanes] = keys(&mut fx, Mark::Many, true);
        let (sign_var, width_var) = (fx.var(2), fx.var(1));
        let x_ty = fx.call(integer, &[sign_var, width_var]);
        let x = fx.many("x", x_ty);
        let v_ty = vector_at(&mut fx, 3, 2, 1);
        let v = fx.many("v", v_ty);
        let result = fx.b.tuple_ty(&[v]);
        let splat_ty = fx.b.pi(&[sign, width, lanes, x], result);
        let splat = fx.declare("splat", splat_ty, None, GlobalKind::Extern, false);

        // extern insert: function (sign: const Sign, width: const Width,
        //     lanes: const Lanes, v: Vector(sign, width, lanes), i: usize,
        //     x: FixedInteger(sign, width), 0 inside: Natural)
        //     -> (result: Vector(sign, width, lanes));
        // The proof `inside` is never read by the rule, so it is of any type.
        let [sign, width, lanes] = keys(&mut fx, Mark::Many, true);
        let v_ty = vector_at(&mut fx, 2, 1, 0);
        let v = fx.many("v", v_ty);
        let usize_ty = fx.u64_ty();
        let i = fx.many("i", usize_ty);
        let (sign_var, width_var) = (fx.var(4), fx.var(3));
        let x_ty = fx.call(integer, &[sign_var, width_var]);
        let x = fx.many("x", x_ty);
        let nat = fx.nat_ty();
        let inside = fx.erased("inside", nat);
        let result_ty = vector_at(&mut fx, 6, 5, 4);
        let result = fx.many("result", result_ty);
        let result = fx.b.tuple_ty(&[result]);
        let insert_ty = fx.b.pi(&[sign, width, lanes, v, i, x, inside], result);
        let insert = fx.declare("insert", insert_ty, None, GlobalKind::Extern, false);

        // same = function (x: u64) -> u64 { x };
        let word = fx.u64_ty();
        let x = fx.many("x", word);
        let body = fx.var(0);
        let lam = fx.b.lam(&[x], body);
        let word = fx.u64_ty();
        let x = fx.many("x", word);
        let word = fx.u64_ty();
        let same_ty = fx.b.pi(&[x], word);
        let same = fx.define("same", same_ty, lam, false);

        let word = fx.u64_ty();
        let opaque = fx.declare("opaque", word, None, GlobalKind::Extern, false);

        let builtins = fx.b.signature.builtins_mut();
        builtins.set(Known::FixedIntegersNatural, Found::Global(nat_of));
        builtins.set(Known::FixedIntegersPattern, Found::Global(pattern));
        builtins.set(Known::SimdVector, Found::Global(vector));
        builtins.set(Known::SimdLanes, Found::Type(lanes_type));
        builtins.set_all(Known::LANES, counts.map(Found::Ctor));
        builtins.set(Known::SimdLane, Found::Global(lane));
        builtins.set(Known::SimdSplat, Found::Global(splat));
        builtins.set(Known::SimdInsert, Found::Global(insert));
        Simd {
            fx,
            unsigned,
            widths,
            counts,
            vector,
            lane,
            splat,
            insert,
            same,
            opaque,
        }
    }

    /// The constructor of `Lanes` of `count` lanes.
    fn lanes(&mut self, count: u32) -> TermId {
        let at = count.trailing_zeros() as usize - 1;
        self.fx.ctor(self.counts[at])
    }

    /// The keys `.Unsigned`, `.Bits64` and `lanes`.
    fn keys(&mut self, lanes: TermId) -> [TermId; KEYS] {
        [
            self.fx.ctor(self.unsigned),
            self.fx.ctor(self.widths[3]),
            lanes,
        ]
    }

    /// `Vector(.Unsigned, .Bits64, lanes)`.
    fn vector_ty(&mut self, lanes: TermId) -> TermId {
        let keys = self.keys(lanes);
        self.fx.call(self.vector, &keys)
    }

    /// The call `splat(keys, x)`, with the keys given.
    fn splat_call_at(&mut self, keys: [TermId; KEYS], x: TermId) -> TermId {
        let [sign, width, lanes] = keys;
        self.fx.call(self.splat, &[sign, width, lanes, x])
    }

    /// The call `insert(keys, v, k, x, inside)`. The proof `inside` is a
    /// `Natural` literal: no rule reads it.
    fn insert_call_at(
        &mut self,
        keys: [TermId; KEYS],
        v: TermId,
        k: TermId,
        x: TermId,
        inside: u64,
    ) -> TermId {
        let [sign, width, lanes] = keys;
        let inside = self.fx.lit(inside);
        self.fx
            .call(self.insert, &[sign, width, lanes, v, k, x, inside])
    }

    /// The vector literal of `items`, each item a term, as `lang.md` 2.10
    /// builds it: `splat` of item 0, then `insert` of item `i` at lane `i`.
    fn chain(&mut self, lanes: TermId, items: &[TermId]) -> TermId {
        let keys = self.keys(lanes);
        let call = self.splat_call_at(keys, items[0]);
        let mut v = self.fx.b.proj(call, 0, "v");
        for (at, &item) in items.iter().enumerate().skip(1) {
            let keys = self.keys(lanes);
            let k = self.fx.u64_lit(at as u64);
            let call = self.insert_call_at(keys, v, k, item, 0);
            v = self.fx.b.proj(call, 0, "result");
        }
        v
    }

    /// The vector literal of `items` where an item is not a literal, as
    /// the elaborator writes it: each call bound, and its field read off
    /// the name, `{ _: R = splat(keys, x); _.v }`.
    fn bound(&mut self, lanes: TermId, items: &[TermId]) -> TermId {
        let keys = self.keys(lanes);
        let call = self.splat_call_at(keys, items[0]);
        let mut v = self.read_bound(lanes, "v", call);
        for (at, &item) in items.iter().enumerate().skip(1) {
            let keys = self.keys(lanes);
            let k = self.fx.u64_lit(at as u64);
            let call = self.insert_call_at(keys, v, k, item, 0);
            v = self.read_bound(lanes, "result", call);
        }
        v
    }

    /// `{ _: (field: Vector(keys)) = call; _.field }`.
    fn read_bound(&mut self, lanes: TermId, field: &str, call: TermId) -> TermId {
        let vector = self.vector_ty(lanes);
        let binder = self.fx.many(field, vector);
        let ty = self.fx.b.tuple_ty(&[binder]);
        let name = self.fx.var(0);
        let body = self.fx.b.proj(name, 0, field);
        self.fx.b.let_in("_", ty, call, body)
    }

    /// The vector literal of integer literals.
    fn literal(&mut self, lanes: TermId, items: &[u64]) -> TermId {
        let items: Vec<TermId> = items.iter().map(|&x| self.fx.u64_lit(x)).collect();
        self.chain(lanes, &items)
    }

    /// `same(x)`.
    fn same_of(&mut self, x: u64) -> TermId {
        let x = self.fx.u64_lit(x);
        self.fx.call(self.same, &[x])
    }

    fn kernel<'a>(&'a self, info: &'a lus_term::check::CheckInfo) -> Kernel<'a> {
        Kernel::new(&self.fx.b.store, &self.fx.b.signature, info)
    }

    /// True when the closed term is a value form as it is written.
    fn is_form(&self, term: TermId) -> bool {
        let info = self.fx.info();
        let mut kernel = self.kernel(&info);
        is_value_form(&mut kernel, &Context::new(), term, Forms::Written)
            .unwrap_or_else(|refusal| panic!("the kernel refused with {refusal:?}"))
    }

    /// The value of a closed type term.
    fn type_value(&self, kernel: &mut Kernel, ty: TermId) -> Value {
        eval(kernel, &Env::new(), ty).unwrap_or_else(|refusal| panic!("{refusal:?}"))
    }

    /// The strict evaluation of the closed term `term` of type `ty` within
    /// `limit` steps, in `cx`.
    fn run_in(
        &self,
        cx: &Context,
        term: TermId,
        ty: TermId,
        limit: u64,
    ) -> Result<Outcome, Refusal> {
        let info = self.fx.info();
        let mut kernel = self.kernel(&info);
        let ty = self.type_value(&mut kernel, ty);
        strict::normalize_within(&mut kernel, cx, term, &ty, limit)
    }

    fn run(&self, term: TermId, ty: TermId, limit: u64) -> Result<Outcome, Refusal> {
        self.run_in(&Context::new(), term, ty, limit)
    }

    /// True when `term`, run, is the value form `form`.
    fn agrees(&self, term: TermId, form: TermId, ty: TermId) -> bool {
        let info = self.fx.info();
        let mut kernel = self.kernel(&info);
        let ty = self.type_value(&mut kernel, ty);
        strict::agrees(&mut kernel, &Context::new(), term, form, &ty)
            .unwrap_or_else(|refusal| panic!("the kernel refused with {refusal:?}"))
    }

    /// The vector constant `value` is, read by the kernel.
    fn constant(&self, value: &Value) -> Option<vectors::Constant> {
        let info = self.fx.info();
        let mut kernel = self.kernel(&info);
        vectors::constant(&mut kernel, value)
            .unwrap_or_else(|refusal| panic!("the kernel refused with {refusal:?}"))
    }

    /// `lane(keys, v, i)` of a vector value, in weak head normal form: the
    /// number it computes to, when it computes to one.
    fn lane_of(&self, lanes: CtorId, v: &Value, i: u64) -> Option<u64> {
        let info = self.fx.info();
        let mut kernel = self.kernel(&info);
        let ctor = |id| Value::new(ValueKind::ctor(id, Default::default()));
        let args = vec![
            ctor(self.unsigned),
            ctor(self.widths[3]),
            ctor(lanes),
            v.clone(),
            Value::new(ValueKind::Nat(i.into())),
        ];
        let call = Value::new(ValueKind::Global(
            self.lane,
            vec![Elim::App(args.into())].into(),
            None,
        ));
        let normal = whnf(&mut kernel, &call)
            .unwrap_or_else(|refusal| panic!("the kernel refused with {refusal:?}"));
        match normal.kind() {
            ValueKind::Nat(n) => u64::try_from(n).ok(),
            _ => None,
        }
    }
}

/// The value a strict evaluation ended with, or a panic with the outcome.
fn value_of(outcome: Result<Outcome, Refusal>) -> Value {
    match outcome {
        Ok(Outcome::Value(value)) => value,
        other => panic!("no value: {other:?}"),
    }
}

fn why<T: std::fmt::Debug>(result: Result<T, Refusal>) -> Option<Why> {
    result.err().map(|refusal| refusal.why)
}

// ---- the value form as it is written --------------------------------------

#[test]
fn a_chain_of_integer_literals_is_a_value_form_as_written() {
    let mut s = Simd::new();
    let x4 = s.lanes(4);
    let literal = s.literal(x4, &[10, 20, 30, 40]);
    assert!(s.is_form(literal));
    let splat = s.literal(x4, &[7]);
    assert!(s.is_form(splat));
    // The call is a value form too, as `from_bits(p, n)` is.
    let Some(lus_term::term::Term::Proj(call, ..)) = s.fx.b.store.term(literal) else {
        panic!("a projection");
    };
    assert!(s.is_form(call));
    // A literal of 64 lanes: 63 `insert`s over a `splat`.
    let x64 = s.lanes(64);
    let items: Vec<u64> = (0..64).collect();
    let wide = s.literal(x64, &items);
    assert!(s.is_form(wide));
}

#[test]
fn a_chain_with_an_item_or_a_lane_of_no_value_form_is_none() {
    let mut s = Simd::new();
    let x4 = s.lanes(4);
    // An item that is closed and no literal.
    let ten = s.fx.u64_lit(10);
    let twenty = s.same_of(20);
    let computed = s.chain(x4, &[ten, twenty]);
    assert!(!s.is_form(computed));
    // An item that is a declared value with no body.
    let opaque = s.fx.b.global(s.opaque);
    let ten = s.fx.u64_lit(10);
    let named = s.chain(x4, &[ten, opaque]);
    assert!(!s.is_form(named));
    // A lane at the count, and a lane of `Natural`.
    let base = s.literal(x4, &[10]);
    let keys = s.keys(x4);
    let (four, nine) = (s.fx.u64_lit(4), s.fx.u64_lit(9));
    let call = s.insert_call_at(keys, base, four, nine, 0);
    let past = s.fx.b.proj(call, 0, "result");
    assert!(!s.is_form(past));
    let keys = s.keys(x4);
    let (one, nine) = (s.fx.lit(1), s.fx.u64_lit(9));
    let call = s.insert_call_at(keys, base, one, nine, 0);
    let of_nat = s.fx.b.proj(call, 0, "result");
    assert!(!s.is_form(of_nat));
    // An item of another lane type: a `u64` literal under `.Bits32`.
    let w32 = s.fx.ctor(s.widths[2]);
    let unsigned = s.fx.ctor(s.unsigned);
    let seven = s.fx.u64_lit(7);
    let call = s.splat_call_at([unsigned, w32, x4], seven);
    let narrow = s.fx.b.proj(call, 0, "v");
    assert!(!s.is_form(narrow));
    // An `insert` over a vector of other keys.
    let x2 = s.lanes(2);
    let inner = s.literal(x2, &[10]);
    let keys = s.keys(x4);
    let (one, nine) = (s.fx.u64_lit(1), s.fx.u64_lit(9));
    let call = s.insert_call_at(keys, inner, one, nine, 0);
    let mixed = s.fx.b.proj(call, 0, "result");
    assert!(!s.is_form(mixed));
    // An `insert` over the call of `splat` and not its field.
    let keys = s.keys(x4);
    let ten = s.fx.u64_lit(10);
    let bare = s.splat_call_at(keys, ten);
    let keys = s.keys(x4);
    let (one, nine) = (s.fx.u64_lit(1), s.fx.u64_lit(9));
    let call = s.insert_call_at(keys, bare, one, nine, 0);
    let unread = s.fx.b.proj(call, 0, "result");
    assert!(!s.is_form(unread));
}

// ---- strict evaluation ----------------------------------------------------

#[test]
fn a_chain_of_literals_runs_to_itself_in_two_steps_a_call() {
    // Each call of `splat` or `insert` that gives a value form is one step,
    // and its field is one more: [10, 20, 30, 40] is four calls, eight steps.
    let mut s = Simd::new();
    let x4 = s.lanes(4);
    let literal = s.literal(x4, &[10, 20, 30, 40]);
    let ty = s.vector_ty(x4);
    let value = value_of(s.run(literal, ty, 8));
    let read = s.constant(&value).expect("a vector constant");
    assert_eq!(read.ty, IntegerType::U64);
    assert_eq!(read.count, 4);
    assert!(read.projected);
    assert_eq!(
        read.items,
        vec![(Some(3), 40), (Some(2), 30), (Some(1), 20), (None, 10)]
    );
    assert_eq!(why(s.run(literal, ty, 7)), Some(Why::Limit));
    // A `splat` alone is two steps.
    let splat = s.literal(x4, &[7]);
    assert!(matches!(s.run(splat, ty, 2), Ok(Outcome::Value(_))));
    assert_eq!(why(s.run(splat, ty, 1)), Some(Why::Limit));
}

#[test]
fn a_chain_of_literals_agrees_with_itself_whatever_proof_inside_holds() {
    let mut s = Simd::new();
    let x4 = s.lanes(4);
    let literal = s.literal(x4, &[10, 20, 30, 40]);
    let ty = s.vector_ty(x4);
    assert!(s.agrees(literal, literal, ty));
    let other = s.literal(x4, &[10, 20, 30, 41]);
    assert!(!s.agrees(literal, other, ty));
    // The same items under another proof `inside`.
    let base = s.literal(x4, &[10]);
    let keys = s.keys(x4);
    let (one, twenty) = (s.fx.u64_lit(1), s.fx.u64_lit(20));
    let call = s.insert_call_at(keys, base, one, twenty, 5);
    let proved = s.fx.b.proj(call, 0, "result");
    let plain = s.literal(x4, &[10, 20]);
    assert!(s.agrees(plain, proved, ty));
    assert!(s.agrees(proved, plain, ty));
    // The same lanes written by other calls are another value form.
    let reordered = {
        let base = s.literal(x4, &[10]);
        let keys = s.keys(x4);
        let (two, thirty) = (s.fx.u64_lit(2), s.fx.u64_lit(30));
        let call = s.insert_call_at(keys, base, two, thirty, 0);
        let inner = s.fx.b.proj(call, 0, "result");
        let keys = s.keys(x4);
        let (one, twenty) = (s.fx.u64_lit(1), s.fx.u64_lit(20));
        let call = s.insert_call_at(keys, inner, one, twenty, 0);
        s.fx.b.proj(call, 0, "result")
    };
    let in_order = s.literal(x4, &[10, 20, 30]);
    assert!(!s.agrees(in_order, reordered, ty));
}

#[test]
fn a_chain_of_closed_items_computes_to_the_chain_of_their_literals() {
    // [10, same(20), 30, same(40)] runs to [10, 20, 30, 40].
    let mut s = Simd::new();
    let x4 = s.lanes(4);
    let ten = s.fx.u64_lit(10);
    let twenty = s.same_of(20);
    let thirty = s.fx.u64_lit(30);
    let forty = s.same_of(40);
    let computed = s.bound(x4, &[ten, twenty, thirty, forty]);
    let literal = s.literal(x4, &[10, 20, 30, 40]);
    let ty = s.vector_ty(x4);
    assert!(s.agrees(computed, literal, ty));
    let wrong = s.literal(x4, &[10, 20, 30, 41]);
    assert!(!s.agrees(computed, wrong, ty));
}

#[test]
fn a_chain_with_an_item_that_is_not_closed_is_stuck() {
    let mut s = Simd::new();
    let x4 = s.lanes(4);
    let ty = s.vector_ty(x4);
    // An item that is a declared value with no body: `insert` is an extern
    // with no equation on it.
    let ten = s.fx.u64_lit(10);
    let opaque = s.fx.b.global(s.opaque);
    let named = s.bound(x4, &[ten, opaque]);
    let outcome = s.run(named, ty, 1_000);
    assert!(
        matches!(outcome, Ok(Outcome::Stuck(Stuck::Extern(id))) if id == s.insert),
        "{outcome:?}"
    );
    // An item that is a runtime variable is stuck at it.
    let ten = s.fx.u64_lit(10);
    let x = s.fx.var(0);
    let open = s.bound(x4, &[ten, x]);
    let word = s.fx.b.global(s.fx.u64);
    let info = s.fx.info();
    let mut kernel = s.kernel(&info);
    let word = s.type_value(&mut kernel, word);
    drop(kernel);
    let cx = Context::new().push(Local {
        ty: word,
        definition: None,
    });
    let outcome = s.run_in(&cx, open, ty, 1_000);
    assert!(
        matches!(outcome, Ok(Outcome::Stuck(Stuck::Variable(Lvl(0))))),
        "{outcome:?}"
    );
    // A lane at the count is no value form: `insert` is stuck on it.
    let base = s.literal(x4, &[10]);
    let keys = s.keys(x4);
    let (four, nine) = (s.fx.u64_lit(4), s.fx.u64_lit(9));
    let call = s.insert_call_at(keys, base, four, nine, 0);
    let past = s.fx.b.proj(call, 0, "result");
    let outcome = s.run(past, ty, 1_000);
    assert!(
        matches!(outcome, Ok(Outcome::Stuck(Stuck::Extern(id))) if id == s.insert),
        "{outcome:?}"
    );
}

// ---- lanes ----------------------------------------------------------------

#[test]
fn each_lane_of_a_vector_constant_computes_to_its_item() {
    let mut s = Simd::new();
    let x4 = s.lanes(4);
    let ten = s.fx.u64_lit(10);
    let twenty = s.same_of(20);
    let thirty = s.fx.u64_lit(30);
    let forty = s.fx.u64_lit(40);
    let computed = s.bound(x4, &[ten, twenty, thirty, forty]);
    let ty = s.vector_ty(x4);
    let value = value_of(s.run(computed, ty, 1_000));
    let count = s.counts[1];
    for (at, item) in [10, 20, 30, 40].into_iter().enumerate() {
        assert_eq!(s.lane_of(count, &value, at as u64), Some(item), "lane {at}");
    }
    assert_eq!(s.lane_of(count, &value, 4), None);
}

// ---- in a program ---------------------------------------------------------

/// `name: Vector(.Unsigned, .Bits64, .X4) = body`, a definition that runs.
fn vector_definition(s: &mut Simd, name: &str, body: TermId) -> GlobalId {
    let x4 = s.lanes(4);
    let ty = s.vector_ty(x4);
    s.fx.define(name, ty, body, false)
}

#[test]
fn a_vector_constant_stands_in_a_program_and_uses_nothing() {
    // ones = [1, 1, 1, 1]; and a `constant` of closed items with the value form
    // of their literals.
    let mut s = Simd::new();
    let x4 = s.lanes(4);
    let ones = s.literal(x4, &[1, 1, 1, 1]);
    vector_definition(&mut s, "ones", ones);
    let ten = s.fx.u64_lit(10);
    let twenty = s.same_of(20);
    let thirty = s.fx.u64_lit(30);
    let forty = s.fx.u64_lit(40);
    let written = s.bound(x4, &[ten, twenty, thirty, forty]);
    let form = s.literal(x4, &[10, 20, 30, 40]);
    let constant = s.fx.b.const_of(written, form);
    vector_definition(&mut s, "table", constant);
    assert_eq!(s.fx.run(&s.fx.info()), Ok(()));
}

#[test]
fn a_const_whose_form_is_another_vector_or_no_value_form_is_refused() {
    for form in ["other", "computed"] {
        let mut s = Simd::new();
        let x4 = s.lanes(4);
        let ten = s.fx.u64_lit(10);
        let twenty = s.same_of(20);
        let written = s.bound(x4, &[ten, twenty]);
        let form_term = match form {
            "other" => s.literal(x4, &[10, 21]),
            _ => {
                let ten = s.fx.u64_lit(10);
                let twenty = s.same_of(20);
                s.chain(x4, &[ten, twenty])
            }
        };
        let constant = s.fx.b.const_of(written, form_term);
        let constant = s.fx.here(constant);
        let global = vector_definition(&mut s, "table", constant);
        let info = s.fx.info();
        let refusal = Err::<(), _>(s.fx.run(&info).expect_err(form));
        let Err(refusals) = refusal else {
            unreachable!()
        };
        let wanted = Refusal {
            origin: Origin(HERE),
            global,
            why: Why::Const,
            error: None,
        };
        assert!(refusals.contains(&wanted), "{form}: {refusals:?}");
    }
}
