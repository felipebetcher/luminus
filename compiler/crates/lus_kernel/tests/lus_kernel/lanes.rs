//! `lane` of a vector that `splat` and `insert` give computes at a closed
//! index below the count, and is stuck anywhere else (`lang.md` 2.10).

use crate::fixture;
use fixture::Fx;
use lus_core::ids::{Class, CtorId, GlobalId, Lvl, TermId};
use lus_core::library::{Found, Known};
use lus_core::signature::GlobalKind;
use lus_kernel::conv::conv;
use lus_kernel::eval::{eval, whnf};
use lus_kernel::value::{Elim, Env, Value, ValueKind};
use lus_kernel::{Kernel, Refusal};

/// The pieces of `simd.lus` and `fixed_integers.lus` that the rule reads, over the
/// fixture's integer types.
struct Simd {
    fx: Fx,
    unsigned: CtorId,
    w64: CtorId,
    counts: [CtorId; 6],
    lane: GlobalId,
    splat: GlobalId,
    insert: GlobalId,
}

impl Simd {
    fn new() -> Simd {
        let mut fx = Fx::new();
        let known = *fx.b.signature.builtins();
        let missing = "the fixture declares the integer types";
        let integer = known
            .global(Known::FixedIntegersFixedInteger)
            .expect(missing);
        let sign_ty =
            fx.b.type_con(known.type_con(Known::FixedIntegersSign).expect(missing));
        let width_ty =
            fx.b.type_con(known.type_con(Known::FixedIntegersWidth).expect(missing));
        let unsigned = known.ctor(Known::FixedIntegersSignUnsigned).expect(missing);
        let w64 = known.ctors(Known::WIDTHS)[3].expect(missing);
        let nat = fx.nat_ty();

        // extern nat: function (width: Width, x: FixedInteger(.Unsigned, width)) -> Natural;
        let width = fx.erased("width", width_ty);
        let unsigned_key = fx.ctor(unsigned);
        let width_var = fx.var(0);
        let x_ty = fx.call(integer, &[unsigned_key, width_var]);
        let x = fx.many("x", x_ty);
        let nat_fn = fx.b.pi(&[width, x], nat);
        let nat_of = fx.declare("natural", nat_fn, None, GlobalKind::Extern, false);

        // pattern = function (sign: Sign, width: Width, x: FixedInteger(sign, width))
        //     -> Natural { nat(width, x) };
        // On an unsigned type `pattern` is `natural` of the integer, and every
        // lane here is unsigned.
        let binders = |fx: &mut Fx| {
            let sign = fx.erased("sign", sign_ty);
            let width = fx.erased("width", width_ty);
            let (sign_var, width_var) = (fx.var(1), fx.var(0));
            let x_ty = fx.call(integer, &[sign_var, width_var]);
            let x = fx.many("x", x_ty);
            [sign, width, x]
        };
        let (width_var, x_var) = (fx.var(1), fx.var(0));
        let body = fx.call(nat_of, &[width_var, x_var]);
        let params = binders(&mut fx);
        let lam = fx.b.lam(&params, body);
        let params = binders(&mut fx);
        let pattern_ty = fx.b.pi(&params, nat);
        let pattern = fx.define("pattern", pattern_ty, lam, true);

        // Lanes = ghost type { X2, X4, X8, X16, X32, X64 };
        let lanes_type = fx.b.declare_type_of("Lanes", &[], &[], Some(Class::Zero));
        let counts = ["X2", "X4", "X8", "X16", "X32", "X64"]
            .map(|name| fx.b.declare_ctor(lanes_type, name, &[], &[]));

        // `lane`, `splat` and `insert` are read by their names, never by
        // their types: each is declared at a type that only counts its
        // arguments.
        let mut opaque = |name: &str, arity: usize| {
            let params: Vec<_> = (0..arity)
                .map(|at| {
                    let nat = fx.nat_ty();
                    fx.erased(&format!("a{at}"), nat)
                })
                .collect();
            let nat = fx.nat_ty();
            let ty = fx.b.pi(&params, nat);
            fx.declare(name, ty, None, GlobalKind::Extern, true)
        };
        let lane = opaque("lane", 5);
        let splat = opaque("splat", 4);
        let insert = opaque("insert", 7);

        let builtins = fx.b.signature.builtins_mut();
        builtins.set(Known::FixedIntegersNatural, Found::Global(nat_of));
        builtins.set(Known::FixedIntegersPattern, Found::Global(pattern));
        builtins.set(Known::SimdLanes, Found::Type(lanes_type));
        builtins.set_all(Known::LANES, counts.map(Found::Ctor));
        builtins.set(Known::SimdLane, Found::Global(lane));
        builtins.set(Known::SimdSplat, Found::Global(splat));
        builtins.set(Known::SimdInsert, Found::Global(insert));
        Simd {
            fx,
            unsigned,
            w64,
            counts,
            lane,
            splat,
            insert,
        }
    }

    /// The keys `.Unsigned`, `.Bits64` and `lanes`.
    fn keys(&mut self, lanes: TermId) -> [TermId; 3] {
        [self.fx.ctor(self.unsigned), self.fx.ctor(self.w64), lanes]
    }

    /// The constructor of `Lanes` of `count` lanes.
    fn lanes(&mut self, count: u32) -> TermId {
        let at = count.trailing_zeros() as usize - 1;
        self.fx.ctor(self.counts[at])
    }

    /// `splat(x).v`.
    fn splat(&mut self, lanes: TermId, x: u64) -> TermId {
        let [sign, width, lanes] = self.keys(lanes);
        let x = self.fx.u64_lit(x);
        let call = self.fx.call(self.splat, &[sign, width, lanes, x]);
        self.fx.b.proj(call, 0, "v")
    }

    /// `insert(v, k, x, inside).result`. The proof `inside` is never read
    /// by the rule, so it is any term.
    fn insert(&mut self, lanes: TermId, v: TermId, k: TermId, x: u64) -> TermId {
        let [sign, width, lanes] = self.keys(lanes);
        let x = self.fx.u64_lit(x);
        let inside = self.fx.lit(0);
        let call = self
            .fx
            .call(self.insert, &[sign, width, lanes, v, k, x, inside]);
        self.fx.b.proj(call, 0, "result")
    }

    /// The vector literal of `items`, as `lang.md` 2.10 builds it: `splat`
    /// of item 0, then `insert` of item `i` at lane `i` from 1 up.
    fn literal(&mut self, lanes: TermId, items: &[u64]) -> TermId {
        let mut v = self.splat(lanes, items[0]);
        for (at, &item) in items.iter().enumerate().skip(1) {
            let k = self.fx.u64_lit(at as u64);
            v = self.insert(lanes, v, k, item);
        }
        v
    }

    /// `lane(v, i)`.
    fn lane(&mut self, lanes: TermId, v: TermId, i: TermId) -> TermId {
        let [sign, width, lanes] = self.keys(lanes);
        self.fx.call(self.lane, &[sign, width, lanes, v, i])
    }

    /// `lane(v, i)` at a `Natural` literal.
    fn lane_at(&mut self, lanes: TermId, v: TermId, i: u64) -> TermId {
        let i = self.fx.lit(i);
        self.lane(lanes, v, i)
    }

    /// The weak head normal form of a closed term.
    fn normal(&self, term: TermId) -> Value {
        let info = self.fx.info();
        let mut kernel = Kernel::new(&self.fx.b.store, &self.fx.b.signature, &info);
        let found: Result<Value, Refusal> =
            eval(&mut kernel, &Env::new(), term).and_then(|value| whnf(&mut kernel, &value));
        found.unwrap_or_else(|refusal| panic!("the kernel refused with {refusal:?}"))
    }

    /// The number a closed term computes to, when it computes to one.
    fn number(&self, term: TermId) -> Option<u64> {
        match self.normal(term).kind() {
            ValueKind::Nat(n) => u64::try_from(n).ok(),
            _ => None,
        }
    }

    /// The vector a stuck call of `lane` is left on: `None` when the term
    /// computes to no call of `lane`.
    fn stuck_on(&self, term: TermId) -> Option<Value> {
        match self.normal(term).kind() {
            ValueKind::Global(id, spine, ..) if *id == self.lane => match spine.as_slice() {
                [Elim::App(args)] => args.get(3).cloned(),
                _ => None,
            },
            _ => None,
        }
    }

    /// True when two closed terms convert.
    fn converts(&self, one: TermId, other: TermId) -> bool {
        let info = self.fx.info();
        let mut kernel = Kernel::new(&self.fx.b.store, &self.fx.b.signature, &info);
        let one = eval(&mut kernel, &Env::new(), one).unwrap_or_else(|no| panic!("{no:?}"));
        let other = eval(&mut kernel, &Env::new(), other).unwrap_or_else(|no| panic!("{no:?}"));
        conv(&mut kernel, Lvl(0), &one, &other).unwrap_or_else(|no| panic!("{no:?}"))
    }

    /// True when `value` is the declared global `id`, uncalled.
    fn is_global(value: &Value, id: GlobalId) -> bool {
        matches!(value.kind(), ValueKind::Global(at, spine, ..) if *at == id && spine.is_empty())
    }

    /// The head of a projected call, when `value` is one.
    fn call_head(value: &Value) -> Option<GlobalId> {
        match value.kind() {
            ValueKind::Global(id, spine, ..)
                if matches!(spine.as_slice(), [Elim::App(_), Elim::Proj(0)]) =>
            {
                Some(*id)
            }
            _ => None,
        }
    }
}

#[test]
fn each_lane_of_a_vector_literal_is_its_item() {
    // v: u64x4 = [10, 20, 30, 40]; lane(v, i) is item i, and
    // `Equal(lane(v, 2), 30)` holds by conversion.
    let mut s = Simd::new();
    let x4 = s.lanes(4);
    let v = s.literal(x4, &[10, 20, 30, 40]);
    for (at, item) in [10, 20, 30, 40].into_iter().enumerate() {
        let lane = s.lane_at(x4, v, at as u64);
        assert_eq!(s.number(lane), Some(item), "lane {at}");
    }
    let lane = s.lane_at(x4, v, 2);
    let thirty = s.fx.lit(30);
    assert!(s.converts(lane, thirty));
    let forty = s.fx.lit(40);
    assert!(!s.converts(lane, forty));
}

#[test]
fn a_splat_is_its_item_in_every_lane_below_the_count() {
    let mut s = Simd::new();
    let x2 = s.lanes(2);
    let v = s.splat(x2, 7);
    for at in 0..2 {
        let lane = s.lane_at(x2, v, at);
        assert_eq!(s.number(lane), Some(7));
    }
    // At the count no statement speaks of the lane: it is stuck.
    let past = s.lane_at(x2, v, 2);
    assert_eq!(s.number(past), None);
    assert!(s.stuck_on(past).is_some());
}

#[test]
fn a_lane_at_or_past_the_count_is_stuck_on_the_whole_vector() {
    let mut s = Simd::new();
    let x4 = s.lanes(4);
    let v = s.literal(x4, &[10, 20, 30, 40]);
    for at in [4, 5, 100] {
        let lane = s.lane_at(x4, v, at);
        let on = s.stuck_on(lane).expect("a stuck call of lane");
        // The vector is the literal as written: no `insert` was passed.
        assert_eq!(Simd::call_head(&on), Some(s.insert), "lane {at}");
    }
}

#[test]
fn a_lane_at_an_index_that_is_not_closed_is_stuck() {
    let mut s = Simd::new();
    let x4 = s.lanes(4);
    let v = s.literal(x4, &[10, 20, 30, 40]);
    let nat = s.fx.nat_ty();
    let open = s.fx.b.declare("open", nat);
    let i = s.fx.b.global(open);
    let lane = s.lane(x4, v, i);
    let on = s.stuck_on(lane).expect("a stuck call of lane");
    assert_eq!(Simd::call_head(&on), Some(s.insert));
}

#[test]
fn a_count_that_is_no_constructor_of_lanes_is_stuck() {
    let mut s = Simd::new();
    let lanes_type =
        s.fx.b
            .signature
            .builtins()
            .type_con(Known::SimdLanes)
            .expect("the test declares Lanes");
    let lanes_ty = s.fx.b.type_con(lanes_type);
    let some = s.fx.b.declare("some", lanes_ty);
    let lanes = s.fx.b.global(some);
    let v = s.splat(lanes, 7);
    let lane = s.lane_at(lanes, v, 0);
    assert_eq!(s.number(lane), None);
    assert!(s.stuck_on(lane).is_some());
}

#[test]
fn an_insert_over_any_vector_passes_to_it_at_every_other_lane() {
    // lane(insert(w, 3, 9).result, 1) is lane(w, 1), whatever `w` is, and
    // lane(insert(w, 3, 9).result, 3) is 9.
    let mut s = Simd::new();
    let x4 = s.lanes(4);
    let nat = s.fx.nat_ty();
    let w = s.fx.b.declare("w", nat);
    let w_term = s.fx.b.global(w);
    let three = s.fx.u64_lit(3);
    let v = s.insert(x4, w_term, three, 9);
    let at_k = s.lane_at(x4, v, 3);
    assert_eq!(s.number(at_k), Some(9));
    let other = s.lane_at(x4, v, 1);
    let on = s.stuck_on(other).expect("a stuck call of lane");
    assert!(Simd::is_global(&on, w));
    let of_w = s.lane_at(x4, w_term, 1);
    assert!(s.converts(other, of_w));
    // Under the insert, a lane of a literal computes again.
    let base = s.literal(x4, &[10, 20, 30, 40]);
    let over = s.insert(x4, base, three, 9);
    let below = s.lane_at(x4, over, 1);
    assert_eq!(s.number(below), Some(20));
    let at_k = s.lane_at(x4, over, 3);
    assert_eq!(s.number(at_k), Some(9));
}

#[test]
fn an_insert_at_an_index_that_is_not_closed_is_stuck() {
    let mut s = Simd::new();
    let x4 = s.lanes(4);
    let base = s.splat(x4, 7);
    let u64_ty = s.fx.u64_ty();
    let k = s.fx.b.declare("k", u64_ty);
    let k = s.fx.b.global(k);
    let v = s.insert(x4, base, k, 9);
    let lane = s.lane_at(x4, v, 1);
    assert_eq!(s.number(lane), None);
    let on = s.stuck_on(lane).expect("a stuck call of lane");
    assert_eq!(Simd::call_head(&on), Some(s.insert));
    let of_base = s.lane_at(x4, base, 1);
    assert!(!s.converts(lane, of_base));
    // An `insert` passed first is still passed: the call is left on the one
    // whose index is not closed.
    let zero = s.fx.u64_lit(0);
    let outer = s.insert(x4, v, zero, 5);
    let lane = s.lane_at(x4, outer, 1);
    let on = s.stuck_on(lane).expect("a stuck call of lane");
    let ValueKind::Global(_, spine, ..) = on.kind() else {
        panic!("a call of insert");
    };
    let [Elim::App(args), Elim::Proj(0)] = spine.as_slice() else {
        panic!("a call of insert");
    };
    assert!(matches!(args[5].kind(), ValueKind::Integer(_, 9)));
}

#[test]
fn a_literal_of_sixty_four_lanes_computes_at_each_end() {
    // 63 nested `insert`s over a `splat`.
    let mut s = Simd::new();
    let x64 = s.lanes(64);
    let items: Vec<u64> = (0..64).map(|at| at * 3 + 1).collect();
    let v = s.literal(x64, &items);
    for at in [0, 1, 31, 62, 63] {
        let lane = s.lane_at(x64, v, at);
        assert_eq!(s.number(lane), Some(at * 3 + 1), "lane {at}");
    }
    let past = s.lane_at(x64, v, 64);
    assert!(s.stuck_on(past).is_some());
}
