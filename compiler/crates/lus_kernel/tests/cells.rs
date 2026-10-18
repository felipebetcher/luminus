//! Arrays and lists: what a list literal, a repeat and an array type evaluate
//! and convert to, and what has a size (`lang.md` 2.10, 2.11, 3.3).

#[allow(dead_code)]
#[path = "refuse/fixture.rs"]
mod fixture;

use fixture::Fx;
use lus_core::ids::{Class, CtorId, GlobalId, Lvl, Mark, TermId};
use lus_core::signature::GlobalKind;
use lus_core::term::SortClass;
use lus_kernel::conv::conv;
use lus_kernel::eval::eval;
use lus_kernel::size::no_byte;
use lus_kernel::typing::Context;
use lus_kernel::value::Env;
use lus_kernel::{Kernel, Refusal};

/// The fixture and the declarations of `memory.lus` and the prelude that the
/// memory terms are read against.
struct World {
    fx: Fx,
    nil: CtorId,
    cons: CtorId,
    replicate: GlobalId,
    str_ty: GlobalId,
}

impl World {
    fn new() -> World {
        let mut fx = Fx::new();
        // Str is a declared type the kernel knows by name.
        let many = fx.b.sort_of(SortClass::Many);
        let str_ty = fx.declare("Str", many, None, GlobalKind::Extern, false);

        // List = 0 type (T: Type) { Nil; Cons(head: T, tail: List(T)); };
        let sort = fx.sort();
        let t = fx.erased("T", sort);
        let list = fx.b.declare_type_of("List", &[t], &[], Some(Class::Zero));
        let nil = fx.b.declare_ctor(list, "Nil", &[], &[]);
        let head_ty = fx.var(0);
        let head = fx.b.binder(Mark::Many, "head", head_ty);
        let list_head = fx.b.type_con(list);
        let elem = fx.var(1);
        let tail_ty = fx.b.app(list_head, &[elem]);
        let tail = fx.b.binder(Mark::Many, "tail", tail_ty);
        let cons = fx.b.declare_ctor(list, "Cons", &[head, tail], &[]);

        // replicate: function (T: Type, count: Nat, item: T) -> List(T)
        let sort = fx.sort();
        let t = fx.b.implicit(Mark::Erased, "T", sort);
        let nat = fx.nat_ty();
        let count = fx.b.binder(Mark::Many, "count", nat);
        let item_ty = fx.var(1);
        let item = fx.b.binder(Mark::Many, "item", item_ty);
        let list_head = fx.b.type_con(list);
        let elem = fx.var(2);
        let result = fx.b.app(list_head, &[elem]);
        let replicate_ty = fx.b.pi(&[t, count, item], result);
        let replicate = fx.declare("replicate", replicate_ty, None, GlobalKind::Extern, false);

        let builtins = fx.b.signature.builtins_mut();
        builtins.str_type = Some(str_ty);
        builtins.list = Some(list);
        builtins.nil = Some(nil);
        builtins.cons = Some(cons);
        builtins.replicate = Some(replicate);
        World {
            fx,
            nil,
            cons,
            replicate,
            str_ty,
        }
    }

    /// `Array(elem, len)`.
    fn array_of(&mut self, elem: TermId, len: TermId) -> TermId {
        self.fx.b.array(elem, len)
    }

    /// `Nat` and `u64` for terms that are types.
    fn word(&mut self) -> TermId {
        self.fx.u64_ty()
    }
}

/// Runs `body` with a kernel over the world.
fn with_kernel<T>(world: &World, body: impl FnOnce(&mut Kernel) -> Result<T, Refusal>) -> T {
    let info = world.fx.info();
    let mut kernel = Kernel::new(&world.fx.b.store, &world.fx.b.signature, &info);
    match body(&mut kernel) {
        Ok(done) => done,
        Err(refusal) => panic!("the kernel refused with {refusal:?}"),
    }
}

/// True when two closed terms are convertible under `env`.
fn same(world: &World, env: &Env, one: TermId, other: TermId) -> bool {
    with_kernel(world, |kernel| {
        let one = eval(kernel, env, one)?;
        let other = eval(kernel, env, other)?;
        conv(kernel, Lvl(env.len()), &one, &other)
    })
}

// ---- evaluation ------------------------------------------------------------------------

#[test]
fn a_list_is_its_constructors() {
    let mut w = World::new();
    let word = w.word();
    let (a, b) = (w.fx.u64_lit(1), w.fx.u64_lit(2));
    let items = w.fx.b.list(word, &[a, b]);
    let (a, b) = (w.fx.u64_lit(1), w.fx.u64_lit(2));
    let nil = w.fx.ctor_app(w.nil, &[word]);
    let tail = w.fx.ctor_app(w.cons, &[word, b, nil]);
    let by_hand = w.fx.ctor_app(w.cons, &[word, a, tail]);
    assert!(same(&w, &Env::new(), items, by_hand));
    let (a, other) = (w.fx.u64_lit(1), w.fx.u64_lit(3));
    let tail = w.fx.ctor_app(w.cons, &[word, other, nil]);
    let wrong = w.fx.ctor_app(w.cons, &[word, a, tail]);
    assert!(!same(&w, &Env::new(), items, wrong));
}

#[test]
fn a_repeat_is_replicate() {
    let mut w = World::new();
    let word = w.word();
    let (item, count) = (w.fx.u64_lit(7), w.fx.lit(3));
    let repeated = w.fx.b.repeat(word, item, count);
    let (item, count) = (w.fx.u64_lit(7), w.fx.lit(3));
    let called = w.fx.call(w.replicate, &[word, count, item]);
    assert!(same(&w, &Env::new(), repeated, called));
    let (item, count) = (w.fx.u64_lit(7), w.fx.lit(4));
    let other = w.fx.b.repeat(word, item, count);
    assert!(!same(&w, &Env::new(), repeated, other));
}

#[test]
fn an_array_type_is_compared_by_its_element_and_its_length() {
    let mut w = World::new();
    let (word, three) = (w.word(), w.fx.lit(3));
    let array = w.array_of(word, three);
    let (word, three) = (w.word(), w.fx.lit(3));
    let same_array = w.array_of(word, three);
    let (word, four) = (w.word(), w.fx.lit(4));
    let longer = w.array_of(word, four);
    let (nat, three) = (w.fx.nat_ty(), w.fx.lit(3));
    let of_nat = w.array_of(nat, three);
    assert!(same(&w, &Env::new(), array, same_array));
    assert!(!same(&w, &Env::new(), array, longer));
    assert!(!same(&w, &Env::new(), array, of_nat));
}

// ---- size ---------------------------------------------------------------------------------

/// True when the closed type `ty` has no byte.
fn flat(world: &World, ty: TermId) -> bool {
    with_kernel(world, |kernel| {
        let ty = eval(kernel, &Env::new(), ty)?;
        no_byte(kernel, &Context::new(), &ty)
    })
}

#[test]
fn an_array_has_no_size_when_its_element_has_none() {
    let mut w = World::new();
    let (token, three) = (w.fx.b.global(w.fx.token), w.fx.lit(3));
    let of_tokens = w.array_of(token, three);
    assert!(flat(&w, of_tokens));
    let (word, three) = (w.word(), w.fx.lit(3));
    let of_words = w.array_of(word, three);
    assert!(!flat(&w, of_words));
}

/// The bytes of a string are held behind a `Ref`, and have no layout of
/// their own: nothing says they have no byte (`lang.md` 2.2, 3.3).
#[test]
fn a_string_has_no_layout() {
    let mut w = World::new();
    let text = w.fx.b.global(w.str_ty);
    assert!(!flat(&w, text));
}
