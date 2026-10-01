//! Whether a type has a size, by the five rules of `lang.md` 3.3.

#[allow(dead_code)]
#[path = "refuse/fixture.rs"]
mod fixture;

#[allow(dead_code)]
#[path = "refuse/tokens.rs"]
mod tokens;

use fixture::Fx;
use lus_core::ids::{Mark, TermId, TypeConId};
use lus_core::signature::GlobalKind;
use lus_core::term::{SortClass, Unfold};
use lus_kernel::eval::eval;
use lus_kernel::size::no_size;
use lus_kernel::typing::{Context, Local};
use lus_kernel::value::{Env, Value};
use lus_kernel::{Kernel, Refusal};

/// Whether the closed type `ty` has no size, with the facts `known`, each a
/// closed type.
fn flat(fx: &Fx, ty: TermId, known: &[TermId]) -> bool {
    let info = fx.info();
    let mut kernel = Kernel::new(&fx.b.store, &fx.b.signature, &info);
    let evaluated: Result<Vec<Value>, Refusal> = known
        .iter()
        .map(|&fact| eval(&mut kernel, &Env::new(), fact))
        .collect();
    let answer = evaluated.and_then(|known| {
        let ty = eval(&mut kernel, &Env::new(), ty)?;
        no_size(&mut kernel, &Context::new(), &ty, &known)
    });
    match answer {
        Ok(answer) => answer,
        Err(refusal) => panic!("the judgment refused with {refusal:?}"),
    }
}

/// A type of no parameter and no index whose constructors have the fields
/// `ctors` lists, each a mark and a type.
fn plain_type(fx: &mut Fx, name: &str, ctors: &[&[(Mark, TermId)]]) -> TypeConId {
    let ty = fx.b.declare_type(name, &[], &[]);
    for (number, fields) in ctors.iter().enumerate() {
        let binders: Vec<_> = fields
            .iter()
            .enumerate()
            .map(|(at, &(mark, field))| fx.marked(mark, &format!("f{at}"), field))
            .collect();
        let _ = fx.b.declare_ctor(ty, &format!("c{number}"), &binders, &[]);
    }
    ty
}

// ---- rule 1: a declared type ------------------------------------------------------

#[test]
fn a_declared_type_has_a_size_only_in_the_backends_table() {
    let mut fx = Fx::new();
    let token = fx.b.global(fx.token);
    let machine = fx.u64_ty();
    assert!(flat(&fx, token, &[]));
    assert!(!flat(&fx, machine, &[]));
    // `Ptr` is in the table, whatever it points to (`lang.md` 3.3).
    let token = fx.b.global(fx.token);
    let pointer = fx.ptr_of(token);
    assert!(!flat(&fx, pointer, &[]));
    // A type declared the way `u64` is, but not in the table, has none: a
    // token and an opaque type are the same thing (`lang.md` 2.2).
    let sort = fx.b.sort_of(SortClass::Many);
    let opaque = fx.b.declare_global(
        "Opaque",
        sort,
        None,
        Unfold::Transparent,
        GlobalKind::Extern,
    );
    let opaque = fx.b.global(opaque);
    assert!(flat(&fx, opaque, &[]));
}

#[test]
fn a_type_stuck_on_a_match_of_a_declaration_is_no_declared_type() {
    // `flag: Nat` is declared, so `match flag { zero => u64, succ(_) => u64 }`
    // stays stuck on it. Either way it is `u64`, which has a size: only a
    // declared type, alone or applied, is read by rule 1.
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let flag = fx.b.declare("flag", nat);
    let scrutinee = fx.b.global(flag);
    // The motive stands under [scrutinee], a branch of `succ` under [pred].
    let motive = fx.sort();
    let on_zero = fx.u64_ty();
    let on_succ = fx.u64_ty();
    let stuck = fx.b.match_on(
        scrutinee,
        fx.nat,
        motive,
        &[(fx.zero, on_zero), (fx.succ, on_succ)],
    );
    assert!(!flat(&fx, stuck, &[]));
    // The same match on a declared token in both branches is still no type
    // so declared: it is read by no rule.
    let token = fx.b.global(fx.token);
    let motive = fx.sort();
    let scrutinee = fx.b.global(flag);
    let stuck_token = fx.b.match_on(
        scrutinee,
        fx.nat,
        motive,
        &[(fx.zero, token), (fx.succ, token)],
    );
    assert!(!flat(&fx, stuck_token, &[]));
    // A declared former applied to arguments is one.
    let sort = fx.sort();
    let t = fx.erased("T", sort);
    let sort = fx.sort();
    let family_ty = fx.b.pi(&[t], sort);
    let family = fx.b.declare("Opaque", family_ty);
    let machine = fx.u64_ty();
    let applied = fx.call(family, &[machine]);
    assert!(flat(&fx, applied, &[]));
}

// ---- rule 2: tuples --------------------------------------------------------------------

#[test]
fn a_field_of_class_zero_is_no_runtime_field() {
    // `tuple (n: Nat)` with nothing written: `Nat` is of class `0`, so the
    // field has no bits at runtime and the tuple none either (`lang.md`
    // 3.3), though `Nat` itself takes a tag.
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    assert!(!flat(&fx, nat, &[]));
    let field = fx.many("n", nat);
    let tuple = fx.b.tuple_ty(&[field]);
    assert!(flat(&fx, tuple, &[]));
}

#[test]
fn a_tuple_has_no_size_when_no_runtime_field_has_one() {
    let mut fx = Fx::new();
    let machine = fx.u64_ty();
    let erased = fx.erased("a", machine);
    let token = fx.b.global(fx.token);
    let owned = fx.many("b", token);
    let flat_tuple = fx.b.tuple_ty(&[erased, owned]);
    assert!(flat(&fx, flat_tuple, &[]));
    let machine = fx.u64_ty();
    let runtime = fx.many("a", machine);
    let sized = fx.b.tuple_ty(&[runtime, owned]);
    assert!(!flat(&fx, sized, &[]));
}

// ---- rule 3: types -----------------------------------------------------------------------

#[test]
fn a_type_with_one_constructor_and_no_runtime_field_has_no_size() {
    let mut fx = Fx::new();
    let machine = fx.u64_ty();
    let proof = plain_type(&mut fx, "Proof", &[&[(Mark::Erased, machine)]]);
    let proof = fx.b.type_con(proof);
    assert!(flat(&fx, proof, &[]));
    let machine = fx.u64_ty();
    let boxed = plain_type(&mut fx, "Boxed", &[&[(Mark::Many, machine)]]);
    let boxed = fx.b.type_con(boxed);
    assert!(!flat(&fx, boxed, &[]));
    let empty = fx.b.type_con(fx.empty);
    assert!(flat(&fx, empty, &[]));
}

#[test]
fn two_constructors_whose_results_unify_take_a_tag() {
    let mut fx = Fx::new();
    // `Dec`-like: two constructors of one result type and no runtime field.
    let token = fx.b.global(fx.token);
    let choice = plain_type(
        &mut fx,
        "Choice",
        &[&[(Mark::Erased, token)], &[(Mark::Erased, token)]],
    );
    let choice = fx.b.type_con(choice);
    assert!(!flat(&fx, choice, &[]));
    let nat = fx.nat_ty();
    assert!(!flat(&fx, nat, &[]));
}

#[test]
fn an_applied_type_reads_its_constructors_at_its_parameters() {
    // `Le(zero, n)`: `le_refl` at `Le(zero, zero)` and `le_step` at
    // `Le(zero, succ(k))` never unify. `Le(m, n)` for a variable `m`: they may.
    let mut fx = Fx::new();
    let zero = fx.ctor(fx.zero);
    let three = fx.lit(3);
    let known_first = fx.le_of(zero, three);
    assert!(flat(&fx, known_first, &[]));
    let m_var = fx.var(0);
    let three = fx.lit(3);
    let body = fx.le_of(m_var, three);
    // Under one variable `m`, the judgment is asked of `Le(m, 3)`.
    let nat = fx.b.type_con(fx.nat);
    let info = fx.info();
    let mut kernel = Kernel::new(&fx.b.store, &fx.b.signature, &info);
    let answer = eval(&mut kernel, &Env::new(), nat).and_then(|nat| {
        let cx = Context::new().push(Local {
            ty: nat,
            definition: None,
        });
        let open_le = eval(&mut kernel, cx.env(), body)?;
        no_size(&mut kernel, &cx, &open_le, &[])
    });
    assert_eq!(answer, Ok(false));
}

#[test]
fn a_field_of_the_type_itself_counts_as_having_no_size() {
    // `Chain = type Chain { link(* next: Chain); }`: its one runtime field is
    // the type itself.
    let mut fx = Fx::new();
    let chain = fx.b.declare_type("Chain", &[], &[]);
    let itself = fx.b.type_con(chain);
    let next = fx.many("next", itself);
    let _ = fx.b.declare_ctor(chain, "link", &[next], &[]);
    let chain_ty = fx.b.type_con(chain);
    assert!(flat(&fx, chain_ty, &[]));
    // `Pack(T) = type { pack(* inner: T); }` at `Pack(Pack(Token))` reads the
    // inner `Pack(Token)` by the rules, and at `Pack(u64)` has a size.
    let sort = fx.sort();
    let t = fx.erased("T", sort);
    let pack = fx.b.declare_type("Pack", &[t], &[]);
    let t_in_inner = fx.var(0);
    let inner = fx.many("inner", t_in_inner);
    let _ = fx.b.declare_ctor(pack, "pack", &[inner], &[]);
    let token = fx.b.global(fx.token);
    let pack_token = fx.type_app(pack, &[token]);
    let twice = fx.type_app(pack, &[pack_token]);
    assert!(flat(&fx, twice, &[]));
    let machine = fx.u64_ty();
    let pack_machine = fx.type_app(pack, &[machine]);
    let twice = fx.type_app(pack, &[pack_machine]);
    assert!(!flat(&fx, twice, &[]));
}

// ---- rule 4: function types --------------------------------------------------------------

#[test]
fn a_function_type_has_a_size() {
    let mut fx = Fx::new();
    let token = fx.b.global(fx.token);
    let x = fx.many("x", token);
    let token = fx.b.global(fx.token);
    let function = fx.b.pi(&[x], token);
    assert!(!flat(&fx, function, &[]));
    // A type of types is erased and occupies nothing.
    let sort = fx.sort();
    assert!(flat(&fx, sort, &[]));
}

// ---- rule 5: facts in scope ----------------------------------------------------------------

#[test]
fn a_fact_in_scope_counts_and_nothing_else_does() {
    // `Opaque` is a definition with no body the judgment can read: only a
    // fact says it has no size.
    let mut fx = Fx::new();
    let sort = fx.sort();
    let opaque = fx.b.declare_global(
        "Opaque",
        sort,
        None,
        lus_core::term::Unfold::Opaque,
        lus_core::signature::GlobalKind::Def,
    );
    let opaque_ty = fx.b.global(opaque);
    assert!(!flat(&fx, opaque_ty, &[]));
    let fact = fx.call(fx.no_size, &[opaque_ty]);
    assert!(flat(&fx, opaque_ty, &[fact]));
    let token = fx.b.global(fx.token);
    let other = fx.call(fx.no_size, &[token]);
    assert!(!flat(&fx, opaque_ty, &[other]));
}

#[test]
fn a_fact_about_a_family_counts_for_the_members_it_matches() {
    // `Family: function (s: Nat) -> Type` is a definition with no body;
    // `function (s: Nat) -> NoSize(Family(s))` covers `Family(3)`, and
    // `function (s: Nat, t: Nat) -> NoSize(Family(s))` covers nothing, since
    // `t` is never bound.
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let s = fx.erased("s", nat);
    let sort = fx.sort();
    let family_ty = fx.b.pi(&[s], sort);
    let family = fx.b.declare_global(
        "Family",
        family_ty,
        None,
        lus_core::term::Unfold::Opaque,
        lus_core::signature::GlobalKind::Def,
    );
    let three = fx.lit(3);
    let member = fx.call(family, &[three]);
    assert!(!flat(&fx, member, &[]));
    let s_var = fx.var(0);
    let any = fx.call(family, &[s_var]);
    let fact = fx.call(fx.no_size, &[any]);
    let covering = fx.b.pi(&[s], fact);
    assert!(flat(&fx, member, &[covering]));
    let nat = fx.nat_ty();
    let t = fx.erased("t", nat);
    let s_var = fx.var(1);
    let any = fx.call(family, &[s_var]);
    let fact = fx.call(fx.no_size, &[any]);
    let loose = fx.b.pi(&[s, t], fact);
    assert!(!flat(&fx, member, &[loose]));
}

// ---- a token has no size ------------------------------------------------------------

/// Whether the type `ty` of the fixture of the four classes has no size,
/// under locals of the types `scope`, the first bound first.
fn token_flat(tk: &tokens::Tk, scope: &[TermId], ty: TermId) -> bool {
    let info = tk.info();
    let mut kernel = Kernel::new(&tk.t.b.store, &tk.t.b.signature, &info);
    let mut cx = Context::new();
    let answer = (|| {
        for &local in scope {
            let ty = eval(&mut kernel, cx.env(), local)?;
            cx = cx.push(Local {
                ty,
                definition: None,
            });
        }
        let ty = eval(&mut kernel, cx.env(), ty)?;
        no_size(&mut kernel, &cx, &ty, &[])
    })();
    match answer {
        Ok(answer) => answer,
        Err(refusal) => panic!("the judgment refused with {refusal:?}"),
    }
}

/// A value of a type of class `tracked` is never present when the program
/// runs: a declared token, a record of a token and a fact, and a `tracked
/// type`, which has no tag whatever its constructors (`lang.md` 2.4, 3.3).
#[test]
fn a_tracked_value_has_no_size() {
    let mut tk = tokens::Tk::new();
    let (heap, holds) = (tk.t.heap_ty, tk.t.holds_ty);
    assert!(token_flat(&tk, &[], heap));
    assert!(token_flat(&tk, &[], holds));
    // Either = tracked type { Left(heap: Heap), Right(heap: Heap) };
    let either =
        tk.t.b
            .declare_type_of("Either", &[], &[], Some(lus_core::ids::Class::Tracked));
    let field = tk.plain("heap", heap);
    let _ = tk.t.b.declare_ctor(either, "Left", &[field], &[]);
    let _ = tk.t.b.declare_ctor(either, "Right", &[field], &[]);
    let either = tk.t.b.type_con(either);
    assert!(token_flat(&tk, &[], either));
    // A tuple of a token and a fact has no field in the program.
    let fact = tk.t.fact_ty;
    let a = tk.plain("a", heap);
    let b = tk.plain("b", fact);
    let pair = tk.t.b.tuple_ty(&[a, b]);
    assert!(token_flat(&tk, &[], pair));
}

/// A token beside bytes is in the program, and so is a token under two
/// constructors that a tag tells apart: `Entry` has the size of its word,
/// and `Option(Heap)` that of its tag.
#[test]
fn a_token_beside_bytes_or_under_a_tag_has_a_size() {
    let mut tk = tokens::Tk::new();
    let (heap, entry) = (tk.t.heap_ty, tk.t.entry_ty);
    assert!(!token_flat(&tk, &[], entry));
    let option = tk.t.option_of(heap);
    assert!(!token_flat(&tk, &[], option));
}

/// A type variable whose sort is `tracked Type` has no size, and one whose
/// sort is `Type`, `1 Type` or `* Type` counts as having one.
#[test]
fn a_type_variable_of_a_tracked_sort_has_no_size() {
    for (sort, flat) in [
        (SortClass::Tracked, true),
        (SortClass::Any, false),
        (SortClass::One, false),
        (SortClass::Many, false),
    ] {
        let mut tk = tokens::Tk::new();
        let sort_term = tk.t.b.sort_of(sort);
        let variable = tk.var(0);
        assert_eq!(token_flat(&tk, &[sort_term], variable), flat, "{sort:?}");
    }
}
