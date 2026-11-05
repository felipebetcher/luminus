//! Whether a type has a size, by the five rules of `lang.md` 3.3, and the
//! layout of a closed type, by section 5.

use crate::fixture;
use crate::tokens;
use fixture::Fx;
use lus_core::arith::problem::Problem;
use lus_core::ids::{Class, CtorId, GlobalId, Mark, TermId, TypeConId};
use lus_core::library::{Found, Known};
use lus_core::signature::{GlobalKind, TypeConDecl};
use lus_core::term::{SortClass, Unfold};
use lus_decide::omega::{Decision, decide};
use lus_kernel::arith::problem_of;
use lus_kernel::eval::eval;
use lus_kernel::size::{Laid, Layout, closed_laid, laid, niche, no_byte};
use lus_kernel::typing::{Context, Local};
use lus_kernel::value::Env;
use lus_kernel::{Kernel, Refusal};
use num_bigint::BigUint;

/// Whether the closed type `ty` has no byte: its layout is of size 0
/// (`lang.md` 3.3).
fn flat(fx: &Fx, ty: TermId) -> bool {
    let info = fx.info();
    let mut kernel = Kernel::new(&fx.b.store, &fx.b.signature, &info);
    let answer: Result<bool, Refusal> = eval(&mut kernel, &Env::new(), ty)
        .and_then(|ty| no_byte(&mut kernel, &Context::new(), &ty));
    match answer {
        Ok(answer) => answer,
        Err(refusal) => panic!("the judgment refused with {refusal:?}"),
    }
}

/// A type of no parameter and no index whose constructors have the fields
/// `constructors` lists, each a mark and a type.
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
    assert!(flat(&fx, token));
    assert!(!flat(&fx, machine));
    // `Pointer` is in the table, whatever it points to (`lang.md` 2.10, 3.3).
    let sort = fx.b.sort();
    let t = fx.b.erased("T", sort);
    let many = fx.b.sort_of(SortClass::Many);
    let ty = fx.b.pi(&[t], many);
    let reference =
        fx.b.declare_global("Pointer", ty, None, Unfold::Transparent, GlobalKind::Extern);
    fx.b.signature
        .builtins_mut()
        .set(Known::MemoryRef, Found::Global(reference));
    let (head, token) = (fx.b.global(reference), fx.b.global(fx.token));
    let address = fx.b.app(head, &[token]);
    assert!(!flat(&fx, address));
    // A type declared the way `u64` is, but not in the table, has no layout,
    // and its declaration is refused (LUS6009): nothing says it has no byte.
    let sort = fx.b.sort_of(SortClass::Many);
    let opaque = fx.b.declare_global(
        "Opaque",
        sort,
        None,
        Unfold::Transparent,
        GlobalKind::Extern,
    );
    let opaque = fx.b.global(opaque);
    assert!(!flat(&fx, opaque));
}

#[test]
fn a_type_stuck_on_a_match_of_a_declaration_is_no_declared_type() {
    // `flag: Natural` is declared, so `match flag { zero => u64, successor(_) => u64 }`
    // stays stuck on it. Either way it is `u64`, which has a size: only a
    // declared type, alone or applied, is read by rule 1.
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    let flag = fx.b.declare("flag", nat);
    let scrutinee = fx.b.global(flag);
    // The motive stands under [scrutinee], a branch of `successor` under [pred].
    let motive = fx.sort();
    let on_zero = fx.u64_ty();
    let on_succ = fx.u64_ty();
    let stuck = fx.b.match_on(
        scrutinee,
        fx.nat,
        motive,
        &[(fx.zero, on_zero), (fx.succ, on_succ)],
    );
    assert!(!flat(&fx, stuck));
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
    assert!(!flat(&fx, stuck_token));
    // A declared former applied to arguments is read by its class: of a sort
    // that says nothing of it, it has no layout.
    let sort = fx.sort();
    let t = fx.erased("T", sort);
    let sort = fx.sort();
    let family_ty = fx.b.pi(&[t], sort);
    let family = fx.b.declare("Opaque", family_ty);
    let machine = fx.u64_ty();
    let applied = fx.call(family, &[machine]);
    assert!(!flat(&fx, applied));
}

// ---- rule 2: tuples --------------------------------------------------------------------

#[test]
fn a_field_of_class_zero_is_no_runtime_field() {
    // `tuple (n: Natural)` with nothing written: `Natural` is of class `ghost`, so the
    // field has no bits at runtime and the tuple none either, and neither
    // has `Natural`: a type not in the program has no byte (`lang.md` 3.3).
    let mut fx = Fx::new();
    let nat = fx.nat_ty();
    assert!(flat(&fx, nat));
    let field = fx.many("n", nat);
    let tuple = fx.b.tuple_ty(&[field]);
    assert!(flat(&fx, tuple));
}

#[test]
fn a_tuple_has_no_size_when_no_runtime_field_has_one() {
    let mut fx = Fx::new();
    let machine = fx.u64_ty();
    let erased = fx.erased("a", machine);
    let token = fx.b.global(fx.token);
    let owned = fx.many("b", token);
    let flat_tuple = fx.b.tuple_ty(&[erased, owned]);
    assert!(flat(&fx, flat_tuple));
    let machine = fx.u64_ty();
    let runtime = fx.many("a", machine);
    let sized = fx.b.tuple_ty(&[runtime, owned]);
    assert!(!flat(&fx, sized));
}

// ---- rule 3: types -----------------------------------------------------------------------

#[test]
fn a_type_with_one_constructor_and_no_runtime_field_has_no_size() {
    let mut fx = Fx::new();
    let machine = fx.u64_ty();
    let proof = plain_type(&mut fx, "Proof", &[&[(Mark::Erased, machine)]]);
    let proof = fx.b.type_con(proof);
    assert!(flat(&fx, proof));
    let machine = fx.u64_ty();
    let boxed = plain_type(&mut fx, "Boxed", &[&[(Mark::Many, machine)]]);
    let boxed = fx.b.type_con(boxed);
    assert!(!flat(&fx, boxed));
    let empty = fx.b.type_con(fx.empty);
    assert!(flat(&fx, empty));
}

#[test]
fn two_constructors_whose_results_unify_take_a_tag() {
    let mut fx = Fx::new();
    // `Decision`-like: a `free type` of two constructors of one result type and no
    // runtime field is its tag.
    let token = fx.b.global(fx.token);
    let choice =
        fx.b.declare_type_of("Choice", &[], &[], Some(lus_core::ids::Class::Many));
    for name in ["yes", "no"] {
        let field = fx.marked(Mark::Erased, "proof", token);
        let _ = fx.b.declare_ctor(choice, name, &[field], &[]);
    }
    let choice = fx.b.type_con(choice);
    assert!(!flat(&fx, choice));
    // Not in the program, the same type has no byte, and no tag.
    let token = fx.b.global(fx.token);
    let quiet = plain_type(
        &mut fx,
        "Quiet",
        &[&[(Mark::Erased, token)], &[(Mark::Erased, token)]],
    );
    let quiet = fx.b.type_con(quiet);
    assert!(flat(&fx, quiet));
}

#[test]
fn an_applied_type_reads_its_constructors_at_its_parameters() {
    // `AtMost(zero, n)` and `AtMost(m, n)`, for a variable `m`, are not in the
    // program, so neither has a byte, whether its constructors unify or not.
    let mut fx = Fx::new();
    let zero = fx.ctor(fx.zero);
    let three = fx.lit(3);
    let known_first = fx.at_most_of(zero, three);
    assert!(flat(&fx, known_first));
    let m_var = fx.var(0);
    let three = fx.lit(3);
    let body = fx.at_most_of(m_var, three);
    // Under one variable `m`, the judgment is asked of `AtMost(m, 3)`.
    let nat = fx.b.type_con(fx.nat);
    let info = fx.info();
    let mut kernel = Kernel::new(&fx.b.store, &fx.b.signature, &info);
    let answer = eval(&mut kernel, &Env::new(), nat).and_then(|nat| {
        let cx = Context::new().push(Local {
            ty: nat,
            definition: None,
        });
        let open_le = eval(&mut kernel, cx.env(), body)?;
        no_byte(&mut kernel, &cx, &open_le)
    });
    assert_eq!(answer, Ok(true));
}

#[test]
fn a_field_of_the_type_itself_counts_as_having_no_size() {
    // `Chain = type Chain { link(free next: Chain); }`: its one runtime field is
    // the type itself, and nothing else gives it a byte.
    let mut fx = Fx::new();
    let chain = fx.b.declare_type("Chain", &[], &[]);
    let itself = fx.b.type_con(chain);
    let next = fx.many("next", itself);
    let _ = fx.b.declare_ctor(chain, "link", &[next], &[]);
    let chain_ty = fx.b.type_con(chain);
    assert!(flat(&fx, chain_ty));
    // `Pack(T) = type { pack(free inner: T); }` at `Pack(Pack(Token))` reads the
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
    assert!(flat(&fx, twice));
    let machine = fx.u64_ty();
    let pack_machine = fx.type_app(pack, &[machine]);
    let twice = fx.type_app(pack, &[pack_machine]);
    assert!(!flat(&fx, twice));
}

// ---- rule 4: function types --------------------------------------------------------------

#[test]
fn a_function_type_has_a_size() {
    let mut fx = Fx::new();
    let token = fx.b.global(fx.token);
    let x = fx.many("x", token);
    let token = fx.b.global(fx.token);
    let function = fx.b.pi(&[x], token);
    assert!(!flat(&fx, function));
    // A type of types is erased and occupies nothing.
    let sort = fx.sort();
    assert!(flat(&fx, sort));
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
        no_byte(&mut kernel, &cx, &ty)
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
/// sort is `Type`, `linear Type` or `free Type` counts as having one.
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

// ---- the layout of a closed type ---------------------------------------------------

/// The fixture with the declared types whose layout section 5 of `lang.md`
/// states, and `size` and `align` of `memory.lus`.
struct Machine {
    fx: Fx,
    integer: GlobalId,
    signs: [CtorId; 2],
    widths: [CtorId; 4],
    byte: GlobalId,
    reference: GlobalId,
    unaligned: GlobalId,
    size: GlobalId,
    align: GlobalId,
    mul: GlobalId,
}

/// `Layout` of the prelude, `layout`, `size_of` and `align_of`, with `size`
/// and `align` of `memory.lus` defined over them, and `natural_product` with no body:
/// what `lang.md` 2.10 states of a size. Gives `size`, `align` and `natural_product`.
fn layouts(fx: &mut Fx) -> (GlobalId, GlobalId, GlobalId) {
    let nat = fx.nat_ty();
    // pub Bool = ghost type { Yes, No };
    let bool_type = fx.b.declare_type_of("Bool", &[], &[], Some(Class::Zero));
    let yes = fx.b.declare_ctor(bool_type, "Yes", &[], &[]);
    let no = fx.b.declare_ctor(bool_type, "No", &[], &[]);
    let bool_ty = fx.b.type_con(bool_type);
    // pub Scalar = ghost type { Number(signed: Bool), Byte, Address, Code };
    let scalar = fx.b.declare_type_of("Scalar", &[], &[], Some(Class::Zero));
    let signed = fx.many("signed", bool_ty);
    let scalars = [
        fx.b.declare_ctor(scalar, "Number", &[signed], &[]),
        fx.b.declare_ctor(scalar, "Byte", &[], &[]),
        fx.b.declare_ctor(scalar, "Address", &[], &[]),
        fx.b.declare_ctor(scalar, "Code", &[], &[]),
    ];
    let scalar_ty = fx.b.type_con(scalar);
    // pub Layout = ghost type { .. };
    let layout_type = fx.b.declare_type_of("Layout", &[], &[], Some(Class::Zero));
    let me = fx.b.type_con(layout_type);
    let field = |fx: &mut Fx, name: &str, ty: TermId| fx.many(name, ty);
    let shapes: [(&str, Vec<(&str, TermId)>); 12] = [
        (
            "Scalar",
            vec![("kind", scalar_ty), ("size", nat), ("align", nat)],
        ),
        ("Array", vec![("element", me), ("count", nat)]),
        ("Unaligned", vec![("inner", me)]),
        (
            "Record",
            vec![("fields", me), ("size", nat), ("align", nat)],
        ),
        ("Field", vec![("offset", nat), ("layout", me), ("rest", me)]),
        ("Erased", vec![("rest", me)]),
        ("End", vec![]),
        (
            "Tagged",
            vec![
                ("constructors", me),
                ("tag", nat),
                ("start", nat),
                ("size", nat),
                ("align", nat),
            ],
        ),
        (
            "Untagged",
            vec![("constructors", me), ("size", nat), ("align", nat)],
        ),
        ("Choice", vec![("record", me), ("rest", me)]),
        ("Last", vec![("record", me)]),
        (
            "Niche",
            vec![
                ("constructors", me),
                ("held", nat),
                ("at", nat),
                ("width", nat),
                ("low", nat),
                ("size", nat),
                ("align", nat),
            ],
        ),
    ];
    let mut layouts = Vec::new();
    for (name, fields) in shapes {
        let binders: Vec<_> = fields
            .iter()
            .map(|&(name, ty)| field(fx, name, ty))
            .collect();
        layouts.push(fx.b.declare_ctor(layout_type, name, &binders, &[]));
    }
    // pub extern layout: function (T: Type) -> Layout;
    let sort = fx.sort();
    let t = fx.erased("T", sort);
    let layout_fn_ty = fx.b.pi(&[t], me);
    let layout = fx.declare("layout", layout_fn_ty, None, GlobalKind::Extern, true);
    // extern mul: function (a: Natural, b: Natural) -> Natural; computed on numbers.
    let a = fx.erased("a", nat);
    let b = fx.erased("b", nat);
    let nat_nat = fx.b.pi(&[a, b], nat);
    let mul = fx.declare("natural_product", nat_nat, None, GlobalKind::Extern, true);
    // size_of and align_of: a `match` on the layout, the function itself at
    // index 0 of the body and the layout at 1, then the fields of a branch.
    let measure = |fx: &mut Fx, name: &str, sized: bool| -> GlobalId {
        let arm = |fx: &mut Fx, number: usize, fields: u32| -> TermId {
            let me_call = |fx: &mut Fx, at: u32| {
                let function = fx.var(fields);
                let argument = fx.var(at);
                fx.b.app(function, &[argument])
            };
            match (number, sized) {
                (0 | 3 | 7 | 8 | 11, true) => fx.var(1),
                (0 | 3 | 7 | 8 | 11, false) => fx.var(0),
                (1, true) => {
                    let count = fx.var(0);
                    let one = me_call(fx, 1);
                    fx.call(mul, &[count, one])
                }
                (1, false) => me_call(fx, 1),
                (2, true) => me_call(fx, 0),
                (2, false) => fx.lit(1),
                (4 | 5 | 6 | 9 | 10, true) => fx.lit(0),
                (4 | 5 | 6 | 9 | 10, false) => fx.lit(1),
                _ => unreachable!("`Layout` has twelve constructors"),
            }
        };
        let counts = [3, 2, 1, 3, 3, 1, 0, 5, 3, 2, 1, 7];
        let branches: Vec<(CtorId, TermId)> = layouts
            .iter()
            .zip(counts)
            .enumerate()
            .map(|(number, (&ctor, fields))| (ctor, arm(fx, number, fields)))
            .collect();
        let scrutinee = fx.var(1);
        let motive = nat;
        let body = fx.b.match_on(scrutinee, layout_type, motive, &branches);
        let binder = fx.many("layout", me);
        let fix = fx.b.fix(
            name,
            &[binder],
            nat,
            body,
            lus_core::term::Unfold::Transparent,
        );
        let binder = fx.many("layout", me);
        let ty = fx.b.pi(&[binder], nat);
        fx.define(name, ty, fix, true)
    };
    let size_of = measure(fx, "size_of", true);
    let align_of = measure(fx, "align_of", false);
    // size = function (T: Type) -> Natural { size_of(layout(T)) }; and `align`.
    let over = |fx: &mut Fx, name: &str, of: GlobalId| -> GlobalId {
        let sort = fx.sort();
        let t = fx.erased("T", sort);
        let var = fx.var(0);
        let laid = fx.call(layout, &[var]);
        let body = fx.call(of, &[laid]);
        let lam = fx.b.lam(&[t], body);
        let sort = fx.sort();
        let t = fx.erased("T", sort);
        let ty = fx.b.pi(&[t], nat);
        fx.define(name, ty, lam, true)
    };
    let size = over(fx, "size", size_of);
    let align = over(fx, "align", align_of);
    let builtins = fx.b.signature.builtins_mut();
    builtins.set(Known::MemorySize, Found::Global(size));
    builtins.set(Known::MemoryAlign, Found::Global(align));
    builtins.set(Known::PreludeMul, Found::Global(mul));
    builtins.set(Known::PreludeLayoutOf, Found::Global(layout));
    builtins.set(Known::PreludeLayout, Found::Type(layout_type));
    if let Ok(all) = <[CtorId; 12]>::try_from(layouts.clone()) {
        builtins.set_all(Known::LAYOUTS, all.map(Found::Ctor));
    }
    builtins.set_all(Known::SCALARS, scalars.map(Found::Ctor));
    builtins.set(Known::PreludeBoolCtorYes, Found::Ctor(yes));
    builtins.set(Known::PreludeBoolCtorNo, Found::Ctor(no));
    (size, align, mul)
}

impl Machine {
    fn new() -> Machine {
        let mut fx = Fx::new();
        // `Sign`, `Width` and `MachineInteger` are the fixture's, as `machine.lus`
        // declares them.
        let known = *fx.b.signature.builtins();
        let missing = "the fixture declares the integer types";
        let integer = known.global(Known::MachineInteger).expect(missing);
        let signs = [
            known.ctor(Known::MachineSignCtorUnsigned),
            known.ctor(Known::MachineSignCtorSigned),
        ]
        .map(|ctor| ctor.expect(missing));
        let widths = known.ctors(Known::WIDTHS).map(|ctor| ctor.expect(missing));
        // extern Byte: free Type;
        let many = fx.b.sort_of(SortClass::Many);
        let byte = fx.declare("Byte", many, None, GlobalKind::Extern, true);
        // extern Pointer: function (T: Type) -> free Type;
        let sort = fx.sort();
        let t = fx.erased("T", sort);
        let many = fx.b.sort_of(SortClass::Many);
        let ref_ty = fx.b.pi(&[t], many);
        let reference = fx.declare("Pointer", ref_ty, None, GlobalKind::Extern, true);
        // extern Unaligned: function (T: free Type) -> free Type;
        let many = fx.b.sort_of(SortClass::Many);
        let t = fx.erased("T", many);
        let many = fx.b.sort_of(SortClass::Many);
        let unaligned_ty = fx.b.pi(&[t], many);
        let unaligned = fx.declare("Unaligned", unaligned_ty, None, GlobalKind::Extern, true);
        let (size, align, mul) = layouts(&mut fx);

        let builtins = fx.b.signature.builtins_mut();
        builtins.set(Known::MemoryRef, Found::Global(reference));
        builtins.set(Known::PreludeByte, Found::Global(byte));
        builtins.set(Known::BytesUnaligned, Found::Global(unaligned));
        Machine {
            fx,
            integer,
            signs,
            widths,
            byte,
            reference,
            unaligned,
            size,
            align,
            mul,
        }
    }

    /// `MachineInteger(sign, width)`, with the sign and the width by their number.
    fn int(&mut self, sign: usize, width: usize) -> TermId {
        let sign = self.fx.ctor(self.signs[sign]);
        let width = self.fx.ctor(self.widths[width]);
        self.fx.call(self.integer, &[sign, width])
    }

    /// The unsigned integer of `1 << width` bytes.
    fn unsigned(&mut self, width: usize) -> TermId {
        self.int(0, width)
    }

    fn byte(&mut self) -> TermId {
        self.fx.b.global(self.byte)
    }

    fn reference(&mut self, to: TermId) -> TermId {
        self.fx.call(self.reference, &[to])
    }

    fn unaligned(&mut self, of: TermId) -> TermId {
        self.fx.call(self.unaligned, &[of])
    }

    fn array(&mut self, elem: TermId, len: u64) -> TermId {
        let len = self.fx.lit(len);
        self.fx.b.array(elem, len)
    }

    /// A record of those fields, each in the program.
    fn record(&mut self, name: &str, fields: &[TermId]) -> TermId {
        let fields: Vec<(Mark, TermId)> = fields.iter().map(|&ty| (Mark::Many, ty)).collect();
        let ty = plain_type(&mut self.fx, name, &[&fields]);
        self.fx.b.type_con(ty)
    }

    /// The size and the alignment of the type `ty`, read under locals of the
    /// types `scope`, each closed: `None` where the kernel states none.
    fn laid_under(&self, scope: &[TermId], ty: TermId) -> Option<(u64, u64)> {
        let info = self.fx.info();
        let mut kernel = Kernel::new(&self.fx.b.store, &self.fx.b.signature, &info);
        let mut cx = Context::new();
        for &local in scope {
            let ty = eval(&mut kernel, cx.env(), local).unwrap_or_else(|no| panic!("{no:?}"));
            cx = cx.push(Local {
                ty,
                definition: None,
            });
        }
        let found = eval(&mut kernel, cx.env(), ty).and_then(|ty| laid(&mut kernel, &cx, &ty));
        match found {
            Ok(found) => found.map(|found| {
                let Layout { size, align } = found.numbers();
                let number = |n: num_bigint::BigUint| {
                    u64::try_from(n).unwrap_or_else(|_| panic!("a layout past 64 bits"))
                };
                (number(size), number(align))
            }),
            Err(refusal) => panic!("the layout refused with {refusal:?}"),
        }
    }

    fn laid(&self, ty: TermId) -> Option<(u64, u64)> {
        self.laid_under(&[], ty)
    }

    /// The layout `layout(ty)` computes to in conversion, which knows no
    /// local: `ty` is read under locals of the types `scope`, each closed,
    /// and laid out under none.
    fn closed_under(&self, scope: &[TermId], ty: TermId) -> Option<Laid> {
        let info = self.fx.info();
        let mut kernel = Kernel::new(&self.fx.b.store, &self.fx.b.signature, &info);
        let mut cx = Context::new();
        for &local in scope {
            let ty = eval(&mut kernel, cx.env(), local).unwrap_or_else(|no| panic!("{no:?}"));
            cx = cx.push(Local {
                ty,
                definition: None,
            });
        }
        let found = eval(&mut kernel, cx.env(), ty).and_then(|ty| closed_laid(&mut kernel, &ty));
        found.unwrap_or_else(|refusal| panic!("the layout refused with {refusal:?}"))
    }

    /// The problem the kernel reads `Equal(Natural, measured, number)` as, under
    /// locals of the types `scope`.
    fn reads(&mut self, scope: &[TermId], measured: TermId, number: u64) -> Problem {
        let nat = self.fx.nat_ty();
        let number = self.fx.lit(number);
        let goal = self.fx.eq_of(nat, measured, number);
        let info = self.fx.info();
        let mut kernel = Kernel::new(&self.fx.b.store, &self.fx.b.signature, &info);
        let mut cx = Context::new();
        for &local in scope {
            let ty = eval(&mut kernel, cx.env(), local).unwrap_or_else(|no| panic!("{no:?}"));
            cx = cx.push(Local {
                ty,
                definition: None,
            });
        }
        let goal = eval(&mut kernel, cx.env(), goal).unwrap_or_else(|no| panic!("{no:?}"));
        match problem_of(&mut kernel, &cx, &goal, &[]) {
            Ok(Some(problem)) => problem,
            Ok(None) => panic!("the kernel does not read the goal as arithmetic"),
            Err(refusal) => panic!("the kernel refuses the goal: {refusal:?}"),
        }
    }
}

#[test]
fn an_integer_has_the_bytes_of_its_width_whatever_its_sign() {
    // `MachineInteger(sign, width)` has as many bits as its width (`lang.md`
    // section 5), and its address is aligned as the C compiler of the
    // target aligns it.
    let mut m = Machine::new();
    for sign in 0..2 {
        for (width, bytes) in [1u64, 2, 4, 8].into_iter().enumerate() {
            let ty = m.int(sign, width);
            assert_eq!(m.laid(ty), Some((bytes, bytes)), "{sign} {width}");
        }
    }
    // `u64`, which `machine.lus` defines as `MachineInteger(.Unsigned, .Bits64)`.
    let word = m.fx.u64_ty();
    assert_eq!(m.laid(word), Some((8, 8)));
}

#[test]
fn a_vector_is_its_lanes_side_by_side_at_the_alignment_of_its_size_up_to_16() {
    // `Vector(sign, width, lanes)` of `simd.lus` is one number of
    // `count(lanes)` lanes of the width, whatever its sign, aligned to its
    // size up to the 16 bytes `malloc` gives (`lang.md` section 5): up to 64
    // lanes of 8 bytes.
    let mut m = Machine::new();
    let known = *m.fx.b.signature.builtins();
    let missing = "the fixture declares the integer types";
    let sign_ty =
        m.fx.b
            .type_con(known.type_con(Known::MachineSign).expect(missing));
    let width_ty =
        m.fx.b
            .type_con(known.type_con(Known::MachineWidth).expect(missing));
    // pub Lanes = ghost type { X2, X4, X8, X16, X32, X64 };
    let lanes_type = m.fx.b.declare_type_of("Lanes", &[], &[], Some(Class::Zero));
    let counts = ["X2", "X4", "X8", "X16", "X32", "X64"]
        .map(|name| m.fx.b.declare_ctor(lanes_type, name, &[], &[]));
    let lanes_ty = m.fx.b.type_con(lanes_type);
    // extern Vector: function (sign: Sign, width: Width, lanes: Lanes) -> free Type;
    let binders = [
        m.fx.erased("sign", sign_ty),
        m.fx.erased("width", width_ty),
        m.fx.erased("lanes", lanes_ty),
    ];
    let many = m.fx.b.sort_of(SortClass::Many);
    let former = m.fx.b.pi(&binders, many);
    let vector =
        m.fx.declare("Vector", former, None, GlobalKind::Extern, true);
    let builtins = m.fx.b.signature.builtins_mut();
    builtins.set(Known::SimdVector, Found::Global(vector));
    builtins.set(Known::SimdLanes, Found::Type(lanes_type));
    builtins.set_all(Known::LANES, counts.map(Found::Ctor));
    for sign in 0..2 {
        for (width, bytes) in [1u64, 2, 4, 8].into_iter().enumerate() {
            for (at, &count) in counts.iter().enumerate() {
                let sign_key = m.fx.ctor(m.signs[sign]);
                let width_key = m.fx.ctor(m.widths[width]);
                let lanes_key = m.fx.ctor(count);
                let ty = m.fx.call(vector, &[sign_key, width_key, lanes_key]);
                let size = (2u64 << at) * bytes;
                assert_eq!(
                    m.laid(ty),
                    Some((size, size.min(16))),
                    "{sign} {width} {at}"
                );
            }
        }
    }
    // Beside a byte, a vector of 16 bytes starts at 16 and pads the record
    // to 32.
    let (sign_key, width_key, lanes_key) = (
        m.fx.ctor(m.signs[0]),
        m.fx.ctor(m.widths[2]),
        m.fx.ctor(counts[1]),
    );
    let quad = m.fx.call(vector, &[sign_key, width_key, lanes_key]);
    let tag = m.unsigned(0);
    let tagged = m.record("Tagged", &[tag, quad]);
    assert_eq!(m.laid(tagged), Some((32, 16)));
    // A count that is not a constructor gives no layout.
    let scope = [lanes_ty];
    let (sign_key, width_key, open) = (m.fx.ctor(m.signs[0]), m.fx.ctor(m.widths[0]), m.fx.var(0));
    let unknown = m.fx.call(vector, &[sign_key, width_key, open]);
    assert_eq!(m.laid_under(&scope, unknown), None);
}

#[test]
fn a_byte_is_one_byte_and_an_address_one_word_whatever_it_points_to() {
    let mut m = Machine::new();
    let byte = m.byte();
    assert_eq!(m.laid(byte), Some((1, 1)));
    for to in [m.byte(), m.fx.nat_ty(), m.fx.b.global(m.fx.token)] {
        let at = m.reference(to);
        assert_eq!(m.laid(at), Some((8, 8)));
    }
}

#[test]
fn an_array_is_its_length_times_its_element_at_the_alignment_of_its_element() {
    let mut m = Machine::new();
    let short = m.unsigned(1);
    let three = m.array(short, 3);
    assert_eq!(m.laid(three), Some((6, 2)));
    let none = m.array(short, 0);
    assert_eq!(m.laid(none), Some((0, 2)));
    let nested = m.array(three, 5);
    assert_eq!(m.laid(nested), Some((30, 2)));
}

#[test]
fn an_unaligned_type_has_the_size_of_its_type_at_alignment_one() {
    let mut m = Machine::new();
    let word = m.unsigned(3);
    let loose = m.unaligned(word);
    assert_eq!(m.laid(loose), Some((8, 1)));
    // A record of it has no padding in front of it.
    let tag = m.unsigned(0);
    let packed = m.record("Packed", &[tag, loose]);
    assert_eq!(m.laid(packed), Some((9, 1)));
}

#[test]
fn a_record_is_a_c_struct_of_its_fields_with_its_padding() {
    // Each field sits at the next offset that its alignment divides, and
    // the size is rounded up to the largest alignment (`lang.md` section 5).
    let mut m = Machine::new();
    let (tag, short, half, word) = (m.unsigned(0), m.unsigned(1), m.unsigned(2), m.unsigned(3));
    // 0: tag, 8: word, 16: tag, and 7 bytes after it.
    let padded = m.record("Padded", &[tag, word, tag]);
    assert_eq!(m.laid(padded), Some((24, 8)));
    // The same fields in an order that leaves no gap between them.
    let dense = m.record("Dense", &[word, tag, tag]);
    assert_eq!(m.laid(dense), Some((16, 8)));
    // 0: tag, 2: short, 4: half.
    let stairs = m.record("Stairs", &[tag, short, half]);
    assert_eq!(m.laid(stairs), Some((8, 4)));
    // A record in a record is laid out as one field, at its own alignment.
    let outer = m.record("Outer", &[tag, padded, tag]);
    assert_eq!(m.laid(outer), Some((40, 8)));
    // An array of records, and a record of an array.
    let row = m.array(padded, 2);
    assert_eq!(m.laid(row), Some((48, 8)));
    let bytes = m.array(tag, 3);
    let headed = m.record("Headed", &[bytes, short]);
    assert_eq!(m.laid(headed), Some((6, 2)));
    // A tuple is its fields in the program, in order.
    let first = m.fx.many("first", short);
    let second = m.fx.many("second", tag);
    let tuple = m.fx.b.tuple_ty(&[first, second]);
    assert_eq!(m.laid(tuple), Some((4, 2)));
}

#[test]
fn a_field_that_is_erased_or_has_no_size_has_no_representation() {
    let mut m = Machine::new();
    let (tag, half, word) = (m.unsigned(0), m.unsigned(2), m.unsigned(3));
    let token = m.fx.b.global(m.fx.token);
    let nat = m.fx.nat_ty();
    // `stored: ghost u64`, a fact of class `ghost` and a token stand between two
    // fields and take nothing.
    let fields = [
        (Mark::Many, tag),
        (Mark::Erased, word),
        (Mark::Many, nat),
        (Mark::One, token),
        (Mark::Many, half),
    ];
    let ty = plain_type(&mut m.fx, "Mixed", &[&fields]);
    let mixed = m.fx.b.type_con(ty);
    assert_eq!(m.laid(mixed), Some((8, 4)));
}

#[test]
fn a_type_with_no_value_or_not_in_the_program_has_no_byte() {
    let mut m = Machine::new();
    // A type of no constructor.
    let empty = plain_type(&mut m.fx, "Empty", &[]);
    let empty = m.fx.b.type_con(empty);
    assert_eq!(m.laid(empty), Some((0, 1)));
    // A token, and a record that holds nothing with a size.
    let token = m.fx.b.global(m.fx.token);
    assert_eq!(m.laid(token), Some((0, 1)));
    let hollow = m.record("Hollow", &[token]);
    assert_eq!(m.laid(hollow), Some((0, 1)));
    // A field of no size takes no byte at alignment 1, so it moves nothing.
    let tag = m.unsigned(0);
    let over = m.record("Over", &[tag, hollow]);
    assert_eq!(m.laid(over), Some((1, 1)));
    // A function that runs is a code address, and an erased one is nothing.
    let x = m.fx.many("x", tag);
    let function = m.fx.b.pi(&[x], tag);
    assert_eq!(m.laid(function), Some((8, 8)));
    let holds = m.record("Holds", &[tag, function]);
    assert_eq!(m.laid(holds), Some((16, 8)));
    let row = m.array(function, 4);
    assert_eq!(m.laid(row), Some((32, 8)));
    let nat = m.fx.nat_ty();
    let n = m.fx.many("n", nat);
    let lemma = m.fx.b.pi(&[n], nat);
    assert_eq!(m.laid(lemma), Some((0, 1)));
    // A record of class `ghost` has no byte, whatever its fields.
    let word = m.unsigned(3);
    let ty = m.fx.b.declare_type_of("Ghost", &[], &[], Some(Class::Zero));
    let field = m.fx.many("value", word);
    let _ = m.fx.b.declare_ctor(ty, "Ghost", &[field], &[]);
    let ghost = m.fx.b.type_con(ty);
    assert_eq!(m.laid(ghost), Some((0, 1)));
    // `Text` has no size of its own, and no layout.
    let many = m.fx.b.sort_of(SortClass::Many);
    let str_type = m.fx.declare("Text", many, None, GlobalKind::Extern, true);
    m.fx.b
        .signature
        .builtins_mut()
        .set(Known::EffectsStr, Found::Global(str_type));
    let text = m.fx.b.global(str_type);
    assert_eq!(m.laid(text), None);
    let line = m.record("Line", &[tag, text]);
    assert_eq!(m.laid(line), None);
}

/// A `free type` of no parameter and no index whose constructors have the
/// fields `constructors` lists, each a mark and a type: in the program whatever its
/// fields are.
fn shown_type(fx: &mut Fx, name: &str, ctors: &[&[(Mark, TermId)]]) -> TypeConId {
    let ty = fx.b.declare_type_of(name, &[], &[], Some(Class::Many));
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

/// A `free type` of `count` constructors, of which the one at `with` has the
/// fields `fields`, each in the program, and the others none.
fn many_ctors(m: &mut Machine, name: &str, count: usize, with: usize, fields: &[TermId]) -> TermId {
    let fields: Vec<(Mark, TermId)> = fields.iter().map(|&ty| (Mark::Many, ty)).collect();
    let ctors: Vec<&[(Mark, TermId)]> = (0..count)
        .map(|at| {
            if at == with {
                fields.as_slice()
            } else {
                &[][..]
            }
        })
        .collect();
    let ty = shown_type(&mut m.fx, name, &ctors);
    m.fx.b.type_con(ty)
}

/// The layout `layout(ty)` computes to, for a closed `ty`.
fn closed(m: &Machine, ty: TermId) -> Laid {
    m.closed_under(&[], ty)
        .unwrap_or_else(|| panic!("the kernel lays out no closed type"))
}

/// The width of the tag of a layout of the tag shape, and where its records
/// start.
fn tag_of(laid: &Laid) -> (u32, u64) {
    match laid {
        Laid::Tagged { tag, start, .. } => (*tag, u64::try_from(start).unwrap_or(u64::MAX)),
        other => panic!("not the tag shape: {other:?}"),
    }
}

/// The constructor held by a layout of the niche shape, the offset and the
/// width of its niche, and the lowest value taken.
fn niche_of(laid: &Laid) -> (usize, u64, u32, u64) {
    match laid {
        Laid::Niche {
            held,
            at,
            width,
            low,
            ..
        } => (
            *held,
            u64::try_from(at).unwrap_or(u64::MAX),
            *width,
            u64::try_from(low).unwrap_or(u64::MAX),
        ),
        other => panic!("not the niche shape: {other:?}"),
    }
}

/// The niche of the layout of a closed type: its offset, its width and its
/// range of valid values.
fn range_of(m: &Machine, ty: TermId) -> Option<(u64, u32, u64, u64)> {
    let number = |n: &BigUint| u64::try_from(n).unwrap_or(u64::MAX);
    niche(&closed(m, ty)).map(|found| {
        (
            number(&found.at),
            found.width,
            number(&found.lo),
            number(&found.hi),
        )
    })
}

#[test]
fn a_type_whose_constructors_have_no_field_in_the_program_is_the_tag_alone() {
    // The tag alone, at its smallest width and of that alignment (`lang.md`
    // section 5). A `free type` of no field: its tag runs. With no class
    // written it is of class `ghost`, and has no byte.
    let mut m = Machine::new();
    let boolean = m.fx.b.type_con(m.fx.boolean);
    assert_eq!(m.laid(boolean), Some((1, 1)));
    assert_eq!(tag_of(&closed(&m, boolean)), (1, 1));
    let colour = plain_type(&mut m.fx, "Colour", &[&[], &[], &[]]);
    let colour = m.fx.b.type_con(colour);
    assert_eq!(m.laid(colour), Some((0, 1)));
    // A field that is erased has no representation: `Decision(P)` is one byte.
    let word = m.unsigned(3);
    let ty =
        m.fx.b
            .declare_type_of("Decided", &[], &[], Some(Class::Many));
    for name in ["Yes", "No"] {
        let field = m.fx.erased("proof", word);
        let _ = m.fx.b.declare_ctor(ty, name, &[field], &[]);
    }
    let decided = m.fx.b.type_con(ty);
    assert_eq!(m.laid(decided), Some((1, 1)));
    // 256 constructors number up to 255, one byte; 257 need two.
    let full = many_ctors(&mut m, "Full", 256, 0, &[]);
    assert_eq!(m.laid(full), Some((1, 1)));
    let over = many_ctors(&mut m, "Over", 257, 0, &[]);
    assert_eq!(m.laid(over), Some((2, 2)));
    assert_eq!(tag_of(&closed(&m, over)), (2, 2));
}

#[test]
fn a_tag_is_its_smallest_width_and_the_records_start_after_it_at_their_alignment() {
    // The tag is the smallest width that holds the number of the last
    // constructor, and the records start at the first offset after it that
    // their largest alignment divides; the bytes between are padding
    // (`lang.md` section 5).
    let mut m = Machine::new();
    let (byte, short, half, word) = (m.unsigned(0), m.unsigned(1), m.unsigned(2), m.unsigned(3));
    // Three constructors of one `u32` each: a tag of one byte and the
    // `u32` at 4, 8 bytes.
    let ty = shown_type(
        &mut m.fx,
        "Thirds",
        &[
            &[(Mark::Many, half)],
            &[(Mark::Many, half)],
            &[(Mark::Many, half)],
        ],
    );
    let thirds = m.fx.b.type_con(ty);
    assert_eq!(m.laid(thirds), Some((8, 4)));
    assert_eq!(tag_of(&closed(&m, thirds)), (1, 4));
    // Records of bytes start right after a tag of one byte.
    let ty = plain_type(
        &mut m.fx,
        "Small",
        &[
            &[],
            &[(Mark::Many, byte)],
            &[(Mark::Many, byte), (Mark::Many, byte)],
        ],
    );
    let small = m.fx.b.type_con(ty);
    assert_eq!(m.laid(small), Some((3, 1)));
    assert_eq!(tag_of(&closed(&m, small)), (1, 1));
    // A `u16` moves the records to 2, and the tag stays one byte.
    let ty = plain_type(&mut m.fx, "Halfword", &[&[], &[(Mark::Many, short)]]);
    let halfword = m.fx.b.type_con(ty);
    assert_eq!(m.laid(halfword), Some((4, 2)));
    assert_eq!(tag_of(&closed(&m, halfword)), (1, 2));
    // Each constructor is a struct of its own: `(u8, u32)` takes 8 bytes and
    // `(u64, u8)` takes 16, so the type takes 8 + 16, its tag one byte.
    let ty = plain_type(
        &mut m.fx,
        "Mixed",
        &[
            &[(Mark::Many, byte), (Mark::Many, half)],
            &[(Mark::Many, word), (Mark::Many, byte)],
        ],
    );
    let mixed = m.fx.b.type_con(ty);
    assert_eq!(m.laid(mixed), Some((24, 8)));
    assert_eq!(tag_of(&closed(&m, mixed)), (1, 8));
    // A tag of two bytes is the alignment of the type where the records
    // ask less, and stays two bytes before a `u32`.
    let wide = many_ctors(&mut m, "Wide", 257, 3, &[byte]);
    assert_eq!(m.laid(wide), Some((4, 2)));
    assert_eq!(tag_of(&closed(&m, wide)), (2, 2));
    let wider = many_ctors(&mut m, "Wider", 257, 3, &[half]);
    assert_eq!(m.laid(wider), Some((8, 4)));
    assert_eq!(tag_of(&closed(&m, wider)), (2, 4));
    // A type with a tag in a record and in an array.
    let pair = m.record("Pair", &[byte, small]);
    assert_eq!(m.laid(pair), Some((4, 1)));
    let row = m.array(small, 3);
    assert_eq!(m.laid(row), Some((9, 1)));
    // At alignment 1 it keeps its size.
    let packed = m.unaligned(mixed);
    assert_eq!(m.laid(packed), Some((24, 1)));
    // A function that runs is a code address, one word, which holds every
    // value: a tag, then the word.
    let x = m.fx.many("x", byte);
    let function = m.fx.b.pi(&[x], byte);
    let ty = plain_type(&mut m.fx, "Calls", &[&[], &[(Mark::Many, function)]]);
    let calls = m.fx.b.type_con(ty);
    assert_eq!(m.laid(calls), Some((16, 8)));
    assert_eq!(tag_of(&closed(&m, calls)), (1, 8));
}

/// `external Thread: function (R: Type) -> free Type;`, in the table of section
/// 5.
fn thread(m: &mut Machine) -> GlobalId {
    let sort = m.fx.sort();
    let r = m.fx.erased("R", sort);
    let many = m.fx.b.sort_of(SortClass::Many);
    let ty = m.fx.b.pi(&[r], many);
    let thread = m.fx.declare("Thread", ty, None, GlobalKind::Extern, true);
    m.fx.b
        .signature
        .builtins_mut()
        .set(Known::ThreadsThread, Found::Global(thread));
    thread
}

#[test]
fn the_niche_of_a_layout_is_the_values_one_of_its_scalars_never_holds() {
    // `lang.md` section 5, rule by rule.
    let mut m = Machine::new();
    let (byte, half, word) = (m.unsigned(0), m.unsigned(2), m.unsigned(3));
    let top = u64::MAX;
    // An address of a `Pointer` or of a `Thread` is never 0.
    let at = m.reference(word);
    assert_eq!(range_of(&m, at), Some((0, 8, 1, top)));
    let thread = thread(&mut m);
    let handle = m.fx.call(thread, &[word]);
    assert_eq!(range_of(&m, handle), Some((0, 8, 1, top)));
    // An integer, a byte and a code address hold every value.
    let raw = m.byte();
    let x = m.fx.many("x", byte);
    let function = m.fx.b.pi(&[x], byte);
    for ty in [byte, word, raw, function] {
        assert_eq!(range_of(&m, ty), None);
    }
    // The tag of the tag shape holds no number past the last constructor.
    let ty = shown_type(&mut m.fx, "Tri", &[&[], &[], &[]]);
    let tri = m.fx.b.type_con(ty);
    assert_eq!(range_of(&m, tri), Some((0, 1, 0, 2)));
    let thirds = many_ctors(&mut m, "Thirds", 3, 1, &[half]);
    assert_eq!(range_of(&m, thirds), Some((0, 1, 0, 2)));
    // A record has the niche of its field that leaves the most values out:
    // the tag of `Tri` leaves out 253, an address 1.
    let both = m.record("Both", &[at, tri]);
    assert_eq!(range_of(&m, both), Some((8, 1, 0, 2)));
    // The first of those that leave as many.
    let twice = m.record("Twice", &[word, at, at]);
    assert_eq!(range_of(&m, twice), Some((8, 8, 1, top)));
    let tris = m.record("Tris", &[tri, byte, tri]);
    assert_eq!(range_of(&m, tris), Some((0, 1, 0, 2)));
    // An `Unaligned` keeps the niche of what it holds.
    let loose = m.unaligned(both);
    assert_eq!(range_of(&m, loose), Some((8, 1, 0, 2)));
    // An array has none, even of one element.
    let one = m.array(at, 1);
    assert_eq!(range_of(&m, one), None);
    // A type that needs no tag has none.
    let picked = pick(&mut m);
    assert_eq!(range_of(&m, picked), None);
    // The scalar of the niche shape holds the values it took: `Option` of
    // `Tri` takes 255, and holds `255 ..= 2`.
    let ty = shown_type(&mut m.fx, "Maybe", &[&[], &[(Mark::Many, tri)]]);
    let maybe = m.fx.b.type_con(ty);
    assert_eq!(range_of(&m, maybe), Some((0, 1, 255, 2)));
    let found = niche(&closed(&m, maybe)).unwrap_or_else(|| panic!("a niche"));
    assert_eq!(found.left_out(), BigUint::from(252u32));
}

/// `Pick = type (k: Natural) { A(x: Pointer(u64)): Self(0), B(y: Pointer(u64)): Self(1) }`
/// at `k = 0`: the two result types never unify, so it needs no tag
/// (`lang.md` 3.3).
fn pick(m: &mut Machine) -> TermId {
    let nat = m.fx.nat_ty();
    let k = m.fx.erased("k", nat);
    let pick = m.fx.b.declare_type_of("Pick", &[], &[k], Some(Class::Many));
    for (name, index) in [("A", 0), ("B", 1)] {
        let word = m.unsigned(3);
        let at = m.reference(word);
        let field = m.fx.many("x", at);
        let index = m.fx.lit(index);
        let _ = m.fx.b.declare_ctor(pick, name, &[field], &[index]);
    }
    let zero = m.fx.lit(0);
    m.fx.type_app(pick, &[zero])
}

#[test]
fn the_niche_shape_puts_the_constructors_with_no_byte_in_a_niche() {
    // Every constructor but one takes no byte, and the niche of that one
    // leaves out a value for each of the others: it is the record of that
    // one alone, and the others are values its niche leaves out, the ones
    // just below its lowest valid value (`lang.md` section 5).
    let mut m = Machine::new();
    let word = m.unsigned(3);
    let half = m.unsigned(2);
    let at = m.reference(word);
    // A token of a type with a constructor: one of no constructor would make
    // the constructor that holds it one that is never built.
    let tok = plain_type(&mut m.fx, "Tok", &[&[]]);
    let token = m.fx.b.type_con(tok);
    // In either order: `.None` is 0, below the addresses.
    let ty = plain_type(&mut m.fx, "Maybe", &[&[], &[(Mark::Many, at)]]);
    let maybe = m.fx.b.type_con(ty);
    assert_eq!(m.laid(maybe), Some((8, 8)));
    assert_eq!(niche_of(&closed(&m, maybe)), (1, 0, 8, 0));
    // With fields that have no representation beside the address.
    let ty = plain_type(
        &mut m.fx,
        "Owned",
        &[
            &[(Mark::Erased, word), (Mark::Many, at), (Mark::One, token)],
            &[(Mark::Erased, word)],
        ],
    );
    let owned = m.fx.b.type_con(ty);
    assert_eq!(m.laid(owned), Some((8, 8)));
    assert_eq!(niche_of(&closed(&m, owned)), (0, 0, 8, 0));
    // The niche is read through a record, at its offset there: 16 bytes,
    // where the tag shape takes 24.
    let held = m.record("Held", &[half, at]);
    let ty = plain_type(&mut m.fx, "Deep", &[&[], &[(Mark::Many, held)]]);
    let deep = m.fx.b.type_con(ty);
    assert_eq!(m.laid(deep), Some((16, 8)));
    assert_eq!(niche_of(&closed(&m, deep)), (1, 8, 8, 0));
    // Two addresses: the first, which leaves out as many as the second.
    let ty = plain_type(
        &mut m.fx,
        "Two",
        &[&[], &[(Mark::Many, at), (Mark::Many, at)]],
    );
    let two = m.fx.b.type_con(ty);
    assert_eq!(m.laid(two), Some((16, 8)));
    assert_eq!(niche_of(&closed(&m, two)), (1, 0, 8, 0));
    // At alignment 1 the record keeps its niche: 8 bytes against 9.
    let loose = m.unaligned(at);
    let ty = plain_type(&mut m.fx, "Loose", &[&[(Mark::Many, loose)], &[]]);
    let loose = m.fx.b.type_con(ty);
    assert_eq!(m.laid(loose), Some((8, 1)));
    assert_eq!(niche_of(&closed(&m, loose)), (0, 0, 8, 0));
    // The tag of a type in the record leaves out more: two constructors
    // take 254 and 255 of the tag of `Tri`, the first the lower.
    let ty = shown_type(&mut m.fx, "Tri", &[&[], &[], &[]]);
    let tri = m.fx.b.type_con(ty);
    let ty = plain_type(
        &mut m.fx,
        "Both",
        &[&[], &[(Mark::Many, at), (Mark::Many, tri)], &[]],
    );
    let both = m.fx.b.type_con(ty);
    assert_eq!(m.laid(both), Some((16, 8)));
    assert_eq!(niche_of(&closed(&m, both)), (1, 8, 1, 254));
    // A constructor with no byte keeps its alignment: the type has it.
    let empty = m.array(word, 0);
    let ty = plain_type(
        &mut m.fx,
        "Aligned",
        &[&[(Mark::Many, empty)], &[(Mark::Many, tri)]],
    );
    let aligned = m.fx.b.type_con(ty);
    assert_eq!(m.laid(aligned), Some((8, 8)));
    assert_eq!(niche_of(&closed(&m, aligned)), (1, 0, 1, 255));
}

#[test]
fn the_niche_shape_does_not_apply_where_it_leaves_too_few_values_or_two_take_bytes() {
    let mut m = Machine::new();
    let word = m.unsigned(3);
    let at = m.reference(word);
    // A leaf that holds every value.
    let ty = plain_type(&mut m.fx, "Number", &[&[], &[(Mark::Many, word)]]);
    let number = m.fx.b.type_con(ty);
    assert_eq!(m.laid(number), Some((16, 8)));
    assert_eq!(tag_of(&closed(&m, number)), (1, 8));
    // Two constructors with bytes.
    let ty = plain_type(
        &mut m.fx,
        "Either",
        &[&[(Mark::Many, at)], &[(Mark::Many, at)]],
    );
    let either = m.fx.b.type_con(ty);
    assert_eq!(m.laid(either), Some((16, 8)));
    assert_eq!(tag_of(&closed(&m, either)), (1, 8));
    // Two others, where an address leaves one value out.
    let ty = plain_type(&mut m.fx, "Three", &[&[], &[(Mark::Many, at)], &[]]);
    let three = m.fx.b.type_con(ty);
    assert_eq!(m.laid(three), Some((16, 8)));
    assert_eq!(tag_of(&closed(&m, three)), (1, 8));
    // An `Option` of an `Option` of an address: the inner took the one
    // value the address left out.
    let ty = plain_type(&mut m.fx, "Maybe", &[&[], &[(Mark::Many, at)]]);
    let maybe = m.fx.b.type_con(ty);
    let ty = plain_type(&mut m.fx, "Nested", &[&[], &[(Mark::Many, maybe)]]);
    let nested = m.fx.b.type_con(ty);
    assert_eq!(m.laid(nested), Some((16, 8)));
    assert_eq!(tag_of(&closed(&m, nested)), (1, 8));
    // An array of one address has no niche.
    let one = m.array(at, 1);
    let ty = plain_type(&mut m.fx, "Row", &[&[], &[(Mark::Many, one)]]);
    let row = m.fx.b.type_con(ty);
    assert_eq!(m.laid(row), Some((16, 8)));
    assert_eq!(tag_of(&closed(&m, row)), (1, 8));
    // Nor has a type that needs no tag, though each of its records has.
    let picked = pick(&mut m);
    let ty = plain_type(&mut m.fx, "Picked", &[&[], &[(Mark::Many, picked)]]);
    let picked = m.fx.b.type_con(ty);
    assert_eq!(m.laid(picked), Some((16, 8)));
    assert_eq!(tag_of(&closed(&m, picked)), (1, 8));
}

#[test]
fn a_sum_of_sums_takes_its_values_from_the_tag_of_the_innermost() {
    // `lang.md` section 5: with `Error` of 20 constructors and
    // `Other(number: i32)`, a tag of one byte and the `i32` at 4, `Stopped =
    // Failed(error: Error) | Cancelled | TimedOut` puts `.Cancelled` and
    // `.TimedOut` at 254 and 255 of the tag of `Error`, and `Result(Unit,
    // Stopped)` puts `.Ok` at 253: each is 8 bytes.
    let mut m = Machine::new();
    let int = m.int(1, 2);
    let error = many_ctors(&mut m, "Error", 21, 20, &[int]);
    assert_eq!(m.laid(error), Some((8, 4)));
    assert_eq!(tag_of(&closed(&m, error)), (1, 4));
    let ty = plain_type(&mut m.fx, "Stopped", &[&[(Mark::Many, error)], &[], &[]]);
    let stopped = m.fx.b.type_con(ty);
    assert_eq!(m.laid(stopped), Some((8, 4)));
    assert_eq!(niche_of(&closed(&m, stopped)), (0, 0, 1, 254));
    assert_eq!(range_of(&m, stopped), Some((0, 1, 254, 20)));
    let unit = plain_type(&mut m.fx, "Unit", &[&[]]);
    let unit = m.fx.b.type_con(unit);
    let ty = plain_type(
        &mut m.fx,
        "Outcome",
        &[&[(Mark::Many, unit)], &[(Mark::Many, stopped)]],
    );
    let outcome = m.fx.b.type_con(ty);
    assert_eq!(m.laid(outcome), Some((8, 4)));
    assert_eq!(niche_of(&closed(&m, outcome)), (1, 0, 1, 253));
    assert_eq!(range_of(&m, outcome), Some((0, 1, 253, 20)));
}

#[test]
fn the_niche_shape_is_smaller_than_the_tag_shape_wherever_it_applies() {
    // The smaller shape is taken, and the tag shape where the two are of one
    // size (`lang.md` section 5). Where the niche shape applies the tag
    // shape is never as small: its records start at a multiple of their
    // alignment past 0, and the niche shape is the record held, rounded up
    // to that alignment. So each type here, of a niche, takes the niche
    // shape, and is smaller than its tag shape by at least its alignment.
    let mut m = Machine::new();
    let (byte, word) = (m.unsigned(0), m.unsigned(3));
    let at = m.reference(word);
    let ty = shown_type(&mut m.fx, "Tri", &[&[], &[], &[]]);
    let tri = m.fx.b.type_con(ty);
    let empty = m.array(word, 0);
    for (name, held, others) in [
        ("Bare", vec![tri], vec![]),
        ("Padded", vec![tri, byte], vec![]),
        ("Spread", vec![tri], vec![empty]),
        ("Late", vec![byte, byte, tri], vec![empty]),
        ("Address", vec![at, tri, byte], vec![]),
    ] {
        let held: Vec<(Mark, TermId)> = held.iter().map(|&ty| (Mark::Many, ty)).collect();
        let others: Vec<(Mark, TermId)> = others.iter().map(|&ty| (Mark::Many, ty)).collect();
        let ty = plain_type(&mut m.fx, name, &[&others, &held]);
        let ty = m.fx.b.type_con(ty);
        let laid = closed(&m, ty);
        let Laid::Niche { ctors, .. } = &laid else {
            panic!("{name} is not of the niche shape: {laid:?}");
        };
        let (size, align) = numbers(&laid);
        let largest = ctors.iter().map(|record| numbers(record).0).max();
        assert_eq!(
            largest.map(|largest| largest.div_ceil(align) * align),
            Some(size)
        );
        // The tag shape of the same records: a tag of 1 byte, the records at
        // the first multiple of `align` after it.
        let tagged = (align + size).div_ceil(align) * align;
        assert!(size < tagged, "{name}");
    }
}

#[test]
fn layout_writes_the_tag_shape_and_the_niche_shape_with_their_numbers() {
    // `layout(T)` is a value of `Layout` of the prelude (`lang.md` 2.10):
    // `.Tagged(constructors, tag, start, size, align)` and `.Niche(constructors, held, at,
    // width, low, size, align)`.
    let mut m = Machine::new();
    let half = m.unsigned(2);
    let word = m.unsigned(3);
    let known = *m.fx.b.signature.builtins();
    let missing = "the fixture declares `Layout`";
    let [
        scalar,
        _,
        _,
        record,
        field,
        _,
        end,
        tagged,
        _,
        choice,
        last,
        niched,
    ] = known.ctors(Known::LAYOUTS).map(|ctor| ctor.expect(missing));
    let kinds = known.ctors(Known::SCALARS).map(|ctor| ctor.expect(missing));
    let no = known.ctor(Known::PreludeBoolCtorNo).expect(missing);
    let layout = known.global(Known::PreludeLayoutOf).expect(missing);
    let fx = &mut m.fx;
    // `.Record(.Field(0, leaf, .End), size, align)`.
    let one_field = |fx: &mut Fx, leaf: TermId, size: u64| {
        let (zero, size) = (fx.lit(0), fx.lit(size));
        let end = fx.ctor(end);
        let chain = fx.ctor_app(field, &[zero, leaf, end]);
        fx.ctor_app(record, &[chain, size, size])
    };
    let numbers =
        |fx: &mut Fx, list: &[u64]| -> Vec<TermId> { list.iter().map(|&n| fx.lit(n)).collect() };
    // Three constructors of one `u32`: `.Tagged(.., 1, 4, 8, 4)`.
    let unsigned = fx.ctor(no);
    let number = fx.ctor_app(kinds[0], &[unsigned]);
    let four = numbers(fx, &[4, 4]);
    let leaf = fx.ctor_app(scalar, &[number, four[0], four[1]]);
    let each = one_field(fx, leaf, 4);
    let tail = fx.ctor_app(last, &[each]);
    let tail = fx.ctor_app(choice, &[each, tail]);
    let chain = fx.ctor_app(choice, &[each, tail]);
    let args = [vec![chain], numbers(fx, &[1, 4, 8, 4])].concat();
    let expected = fx.ctor_app(tagged, &args);
    let ty = shown_type(
        fx,
        "Thirds",
        &[
            &[(Mark::Many, half)],
            &[(Mark::Many, half)],
            &[(Mark::Many, half)],
        ],
    );
    let thirds = fx.b.type_con(ty);
    let computed = fx.call(layout, &[thirds]);
    assert!(converts(&mut m, &[], computed, expected));
    // A tag widened to where the records start is another layout.
    let args = [vec![chain], numbers(&mut m.fx, &[4, 4, 8, 4])].concat();
    let wrong = m.fx.ctor_app(tagged, &args);
    assert!(!converts(&mut m, &[], computed, wrong));
    // `Option(Pointer(u64))`: `.Niche(.., 1, 0, 8, 0, 8, 8)`.
    let fx = &mut m.fx;
    let address = fx.ctor(kinds[2]);
    let eight = numbers(fx, &[8, 8]);
    let leaf = fx.ctor_app(scalar, &[address, eight[0], eight[1]]);
    let some = one_field(fx, leaf, 8);
    let end_chain = fx.ctor(end);
    let none_numbers = numbers(fx, &[0, 1]);
    let none = fx.ctor_app(record, &[end_chain, none_numbers[0], none_numbers[1]]);
    let tail = fx.ctor_app(last, &[some]);
    let chain = fx.ctor_app(choice, &[none, tail]);
    let args = [vec![chain], numbers(fx, &[1, 0, 8, 0, 8, 8])].concat();
    let expected = fx.ctor_app(niched, &args);
    let at = m.reference(word);
    let ty = plain_type(&mut m.fx, "Maybe", &[&[], &[(Mark::Many, at)]]);
    let maybe = m.fx.b.type_con(ty);
    let computed = m.fx.call(layout, &[maybe]);
    assert!(converts(&mut m, &[], computed, expected));
    // And `size` and `align` read the two numbers at its end.
    let measured = m.fx.call(m.size, &[maybe]);
    let eight = m.fx.lit(8);
    assert!(converts(&mut m, &[], measured, eight));
}

#[test]
fn a_record_that_holds_itself_has_no_layout() {
    // `Knot = type { knot(word: u64, inner: Knot) }`: its layout would never
    // end (`lang.md` section 5), and the reading of it stops.
    let mut m = Machine::new();
    let word = m.unsigned(3);
    let knot = m.fx.b.declare_type_of("Knot", &[], &[], Some(Class::Many));
    let knot_ty = m.fx.b.type_con(knot);
    let first = m.fx.many("word", word);
    let inner = m.fx.many("inner", knot_ty);
    let _ = m.fx.b.declare_ctor(knot, "knot", &[first, inner], &[]);
    assert_eq!(m.laid(knot_ty), None);
}

#[test]
fn a_type_that_is_not_closed_has_no_layout_but_by_its_head() {
    // Under `T: free Type` and `n: Natural`.
    let mut m = Machine::new();
    let many = m.fx.b.sort_of(SortClass::Many);
    let nat = m.fx.nat_ty();
    let scope = [many, nat];
    let t = m.fx.var(1);
    assert_eq!(m.laid_under(&scope, t), None);
    // An address is one word whatever it points to.
    let at = m.reference(t);
    assert_eq!(m.laid_under(&scope, at), Some((8, 8)));
    let word = m.unsigned(3);
    let n = m.fx.var(0);
    let counted = m.fx.b.array(word, n);
    assert_eq!(m.laid_under(&scope, counted), None);
    let loose = m.unaligned(t);
    assert_eq!(m.laid_under(&scope, loose), None);
    // A closed type under the same locals has its layout.
    assert_eq!(m.laid_under(&scope, word), Some((8, 8)));
}

#[test]
fn the_size_and_the_alignment_of_a_closed_type_are_numbers_to_the_arithmetic() {
    // `Equal(size(Padded), 24)` and `Equal(align(Padded), 8)` have no unknown,
    // and are decided (`lang.md` 2.10, 3.1).
    let mut m = Machine::new();
    let (tag, word) = (m.unsigned(0), m.unsigned(3));
    let padded = m.record("Padded", &[tag, word, tag]);
    for (measure, number) in [(m.size, 24), (m.align, 8)] {
        let measured = m.fx.call(measure, &[padded]);
        let problem = m.reads(&[], measured, number);
        assert_eq!(problem.unknowns, 0);
        assert!(matches!(decide(&problem, &[]), Decision::Proved(_)));
        // And no other number is.
        let measured = m.fx.call(measure, &[padded]);
        let problem = m.reads(&[], measured, number + 1);
        assert!(matches!(decide(&problem, &[]), Decision::Counterexample(_)));
    }
    // `align(u64)` is eight.
    let measured = m.fx.call(m.align, &[word]);
    let problem = m.reads(&[], measured, 8);
    assert_eq!(problem.unknowns, 0);
    assert!(matches!(decide(&problem, &[]), Decision::Proved(_)));
}

/// Whether two terms under locals of the types `scope` convert.
fn converts(m: &mut Machine, scope: &[TermId], left: TermId, right: TermId) -> bool {
    let info = m.fx.info();
    let mut kernel = Kernel::new(&m.fx.b.store, &m.fx.b.signature, &info);
    let mut cx = Context::new();
    for &local in scope {
        let ty = eval(&mut kernel, cx.env(), local).unwrap_or_else(|no| panic!("{no:?}"));
        cx = cx.push(Local {
            ty,
            definition: None,
        });
    }
    let left = eval(&mut kernel, cx.env(), left).unwrap_or_else(|no| panic!("{no:?}"));
    let right = eval(&mut kernel, cx.env(), right).unwrap_or_else(|no| panic!("{no:?}"));
    lus_kernel::conv::conv(&mut kernel, cx.depth(), &left, &right)
        .unwrap_or_else(|no| panic!("{no:?}"))
}

#[test]
fn the_size_and_the_alignment_of_a_closed_type_compute_in_conversion() {
    // `size(u64)`, `size(Halves)` and `8` are one number, so the three
    // arrays of bytes are one type (`lang.md` 2.10).
    let mut m = Machine::new();
    let (half, word, byte) = (m.unsigned(2), m.unsigned(3), m.byte());
    let halves = m.record("Halves", &[half, half]);
    let of_word = m.fx.call(m.size, &[word]);
    let of_halves = m.fx.call(m.size, &[halves]);
    let eight = m.fx.lit(8);
    assert!(converts(&mut m, &[], of_word, eight));
    assert!(converts(&mut m, &[], of_halves, eight));
    let first = m.fx.b.array(byte, of_word);
    let second = m.fx.b.array(byte, of_halves);
    let third = m.fx.b.array(byte, eight);
    assert!(converts(&mut m, &[], first, second));
    assert!(converts(&mut m, &[], first, third));
    // A size inside a type that is measured is computed too.
    let nested = m.fx.call(m.size, &[first]);
    assert!(converts(&mut m, &[], nested, eight));
    let four = m.fx.lit(4);
    let aligned = m.fx.call(m.align, &[halves]);
    assert!(converts(&mut m, &[], aligned, four));
    assert!(!converts(&mut m, &[], aligned, eight));
}

#[test]
fn the_size_of_a_type_that_is_not_closed_is_stuck_in_conversion() {
    // Under `T: free Type`: `size(T)` is no number, and `size(Pointer(T))` is one
    // word, whatever `T` is.
    let mut m = Machine::new();
    let many = m.fx.b.sort_of(SortClass::Many);
    let scope = [many];
    let t = m.fx.var(0);
    let eight = m.fx.lit(8);
    let measured = m.fx.call(m.size, &[t]);
    assert!(!converts(&mut m, &scope, measured, eight));
    let again = m.fx.call(m.size, &[t]);
    assert!(converts(&mut m, &scope, measured, again));
    let at = m.reference(t);
    let measured = m.fx.call(m.size, &[at]);
    assert!(converts(&mut m, &scope, measured, eight));
    // A closed type under the same local is computed.
    let word = m.unsigned(3);
    let measured = m.fx.call(m.size, &[word]);
    assert!(converts(&mut m, &scope, measured, eight));
}

#[test]
fn the_size_and_the_alignment_of_a_type_that_does_not_compute_are_atoms() {
    // Under `T: free Type` and `n: Natural`.
    let mut m = Machine::new();
    let many = m.fx.b.sort_of(SortClass::Many);
    let nat = m.fx.nat_ty();
    let scope = [many, nat];
    let t = m.fx.var(1);
    for measure in [m.size, m.align] {
        let measured = m.fx.call(measure, &[t]);
        let problem = m.reads(&scope, measured, 8);
        assert_eq!(problem.unknowns, 1);
        assert!(matches!(decide(&problem, &[]), Decision::Counterexample(_)));
    }
    // An address is one word whatever it points to, and a token takes no
    // byte.
    let at = m.reference(t);
    let token = m.fx.b.global(m.fx.token);
    for (ty, number) in [(at, 8), (token, 0)] {
        let measured = m.fx.call(m.size, &[ty]);
        let problem = m.reads(&scope, measured, number);
        assert_eq!(problem.unknowns, 0);
        assert!(matches!(decide(&problem, &[]), Decision::Proved(_)));
    }
    // The size of an array of a closed element and a length that is not
    // closed is the size of the element times the length (`lang.md` 3.1):
    // the one unknown is `n`, and no guarded fact is needed.
    let word = m.unsigned(3);
    let n = m.fx.var(0);
    let counted = m.fx.b.array(word, n);
    let measured = m.fx.call(m.size, &[counted]);
    let problem = m.reads(&scope, measured, 8);
    assert_eq!(problem.unknowns, 1);
    assert!(problem.guarded.is_empty());
    // Of an element whose size is not closed it is one unknown over the size
    // of the element: with `n` above zero the array is at least one element
    // long.
    let counted = m.fx.b.array(t, n);
    let measured = m.fx.call(m.size, &[counted]);
    let problem = m.reads(&scope, measured, 8);
    assert_eq!(problem.unknowns, 3);
    assert_eq!(problem.guarded.len(), 2);
}

#[test]
fn a_signature_with_no_entry_lays_out_an_address_alone() {
    // The signature has no entry for `MachineInteger`, `Byte` or `Unaligned`: the
    // kernel reads of it the layout of an address alone, and `Byte`, a
    // declared `free Type` it does not know, has none.
    let mut m = Machine::new();
    let builtins = m.fx.b.signature.builtins_mut();
    builtins.clear(Known::MachineInteger);
    for known in Known::WIDTHS {
        builtins.clear(known);
    }
    builtins.clear(Known::PreludeByte);
    builtins.clear(Known::BytesUnaligned);
    let word = m.unsigned(3);
    assert_eq!(m.laid(word), None);
    let byte = m.byte();
    assert_eq!(m.laid(byte), None);
    let at = m.reference(byte);
    assert_eq!(m.laid(at), Some((8, 8)));
    for measure in [m.size, m.align] {
        let measured = m.fx.call(measure, &[at]);
        assert_eq!(m.reads(&[], measured, 8).unknowns, 0);
    }
}

/// The fixture of [`Machine`] with `natural_sum`, `natural_product` and `natural_total_remainder` of the prelude,
/// each declared with no body.
fn with_arithmetic() -> (Machine, [GlobalId; 3]) {
    let mut m = Machine::new();
    let nat = m.fx.nat_ty();
    let a = m.fx.erased("a", nat);
    let b = m.fx.erased("b", nat);
    let nat_nat = m.fx.b.pi(&[a, b], nat);
    let [add, rem] = ["natural_sum", "rem"]
        .map(|name| m.fx.declare(name, nat_nat, None, GlobalKind::Extern, true));
    let builtins = m.fx.b.signature.builtins_mut();
    builtins.set(Known::PreludeAdd, Found::Global(add));
    builtins.set(Known::PreludeRem, Found::Global(rem));
    let mul = m.mul;
    (m, [add, mul, rem])
}

#[test]
fn a_remainder_by_the_alignment_of_a_closed_type_is_one_by_a_literal() {
    // Under `x: Natural`, `natural_total_remainder(x, align(u64))` is `natural_total_remainder(x, 8)`: `x` less eight
    // times one quotient, with the two facts of the quotient, and no atom
    // (`lang.md` 3.1). The problem is the one of the literal, unknown for
    // unknown and fact for fact.
    let (mut m, [_, _, rem]) = with_arithmetic();
    let nat = m.fx.nat_ty();
    let word = m.unsigned(3);
    let x = m.fx.var(0);
    let by = m.fx.call(m.align, &[word]);
    let measured = m.fx.call(rem, &[x, by]);
    let by_align = m.reads(&[nat], measured, 0);
    let eight = m.fx.lit(8);
    let literal = m.fx.call(rem, &[x, eight]);
    let by_literal = m.reads(&[nat], literal, 0);
    assert_eq!(by_align.unknowns, 2);
    assert_eq!(by_align.facts.len(), 2);
    assert_eq!(by_align, by_literal);
    // So is a remainder by the size.
    let by = m.fx.call(m.size, &[word]);
    let measured = m.fx.call(rem, &[x, by]);
    assert_eq!(m.reads(&[nat], measured, 0), by_literal);
}

#[test]
fn a_remainder_by_the_alignment_of_a_type_that_is_not_closed_is_an_atom() {
    // Under `T: free Type` and `x: Natural`, `natural_total_remainder(x, align(T))` is one unknown
    // with no fact, and what stands inside it is not read.
    let (mut m, [_, _, rem]) = with_arithmetic();
    let many = m.fx.b.sort_of(SortClass::Many);
    let nat = m.fx.nat_ty();
    let t = m.fx.var(1);
    let x = m.fx.var(0);
    let by = m.fx.call(m.align, &[t]);
    let measured = m.fx.call(rem, &[x, by]);
    let problem = m.reads(&[many, nat], measured, 0);
    assert_eq!(problem.unknowns, 1);
    assert_eq!(problem.facts.len(), 0);
}

#[test]
fn a_size_is_a_literal_where_a_rule_asks_for_one() {
    // Under `x: Natural`: `natural_product(x, size(u64))` is eight times `x`, and
    // `natural_total_remainder(natural_sum(natural_product(x, size(u64)), 3), natural_sum(align(u64), align(u64)))` is a
    // remainder by sixteen. So `Equal(natural_total_remainder(natural_product(x, size(u64)), align(u64)), 0)`
    // is decided, and with `3` added to the product its negation is.
    let (mut m, [add, mul, rem]) = with_arithmetic();
    let nat = m.fx.nat_ty();
    let word = m.unsigned(3);
    let x = m.fx.var(0);
    let size = m.fx.call(m.size, &[word]);
    let align = m.fx.call(m.align, &[word]);
    let product = m.fx.call(mul, &[x, size]);
    let measured = m.fx.call(rem, &[product, align]);
    let problem = m.reads(&[nat], measured, 0);
    assert_eq!(problem.unknowns, 2);
    assert!(matches!(decide(&problem, &[]), Decision::Proved(_)));
    let three = m.fx.lit(3);
    let moved = m.fx.call(add, &[product, three]);
    let measured = m.fx.call(rem, &[moved, align]);
    let problem = m.reads(&[nat], measured, 0);
    assert!(matches!(decide(&problem, &[]), Decision::Counterexample(_)));
    let problem = m.reads(&[nat], measured, 3);
    assert!(matches!(decide(&problem, &[]), Decision::Proved(_)));
    // A sum of two alignments is a literal too: the quotient is by sixteen.
    let twice = m.fx.call(add, &[align, align]);
    let measured = m.fx.call(rem, &[x, twice]);
    let sixteen = m.fx.lit(16);
    let literal = m.fx.call(rem, &[x, sixteen]);
    assert_eq!(m.reads(&[nat], measured, 0), m.reads(&[nat], literal, 0));
}

/// A constructor with a field of a type of no constructor is never built.
/// Where one other is left, the type is that one alone, a record with no tag:
/// a `Result` of a word and of such a type is one word. Where two are left,
/// the tag stays (`lang.md` section 5).
#[test]
fn a_constructor_that_holds_a_type_of_no_constructor_is_never_built() {
    let mut m = Machine::new();
    let word = m.unsigned(3);
    let none = plain_type(&mut m.fx, "None", &[]);
    let none = m.fx.b.type_con(none);
    let ty = plain_type(
        &mut m.fx,
        "Stops",
        &[&[(Mark::Many, word)], &[(Mark::Tracked, none)]],
    );
    let stops = m.fx.b.type_con(ty);
    assert_eq!(m.laid(stops), Some((8, 8)));
    let ty = plain_type(
        &mut m.fx,
        "Either",
        &[
            &[(Mark::Many, word)],
            &[(Mark::Tracked, none)],
            &[(Mark::Many, word)],
        ],
    );
    let either = m.fx.b.type_con(ty);
    assert_eq!(m.laid(either), Some((16, 8)));
}

// ---- a type of several constructors over a variable (`lang.md` 2.10) ---------------

/// The size and the alignment of a layout.
fn numbers(laid: &Laid) -> (u64, u64) {
    let Layout { size, align } = laid.numbers();
    let number = |n: num_bigint::BigUint| {
        u64::try_from(n).unwrap_or_else(|_| panic!("a layout past 64 bits"))
    };
    (number(size), number(align))
}

/// `Option = type (T: free Type) { None, Some(value: T) }`.
fn option(m: &mut Machine) -> TypeConId {
    let many = m.fx.b.sort_of(SortClass::Many);
    let t = m.fx.erased("T", many);
    let option = m.fx.b.declare_type("Option", &[t], &[]);
    let _ = m.fx.b.declare_ctor(option, "None", &[], &[]);
    let t = m.fx.var(0);
    let value = m.fx.many("value", t);
    let _ = m.fx.b.declare_ctor(option, "Some", &[value], &[]);
    option
}

#[test]
fn an_option_of_an_address_is_one_word_whatever_it_points_to() {
    // Under `T: free Type`, `Option(Pointer(T))`: the result types of `None` and
    // `Some` are the same, and the field is an address whatever `T` is. It
    // is of the niche shape, `.None` the zero (`lang.md` section 5).
    let mut m = Machine::new();
    let option = option(&mut m);
    let many = m.fx.b.sort_of(SortClass::Many);
    let scope = [many];
    let t = m.fx.var(0);
    let at = m.reference(t);
    let maybe = m.fx.type_app(option, &[at]);
    let found = m.closed_under(&scope, maybe);
    assert!(
        matches!(found, Some(Laid::Niche { held: 1, .. })),
        "{found:?}"
    );
    assert_eq!(found.as_ref().map(numbers), Some((8, 8)));
    assert_eq!(m.laid_under(&scope, maybe), Some((8, 8)));
    // And `size(Option(Pointer(T)))` is `8` in conversion.
    let measured = m.fx.call(m.size, &[maybe]);
    let eight = m.fx.lit(8);
    assert!(converts(&mut m, &scope, measured, eight));
    // `Option(T)` is stuck: the layout of its field is not known.
    let t = m.fx.var(0);
    let open = m.fx.type_app(option, &[t]);
    assert!(m.closed_under(&scope, open).is_none());
}

#[test]
fn a_tag_that_a_variable_decides_leaves_the_type_stuck() {
    // `Two = type (n: Natural, k: Natural) { A(x: u64): Self(n, n), B(y: u64):
    // Self(n, 0) }`, with `k` an index: the result types meet at `n`
    // against `ghost`, which a value of `n` decides either way.
    let mut m = Machine::new();
    let nat = m.fx.nat_ty();
    let n = m.fx.erased("n", nat);
    let nat = m.fx.nat_ty();
    let k = m.fx.erased("k", nat);
    let two = m.fx.b.declare_type("Two", &[n], &[k]);
    let word = m.unsigned(3);
    let x = m.fx.many("x", word);
    let n_in_a = m.fx.var(1);
    let _ = m.fx.b.declare_ctor(two, "A", &[x], &[n_in_a]);
    let word = m.unsigned(3);
    let y = m.fx.many("y", word);
    let zero = m.fx.lit(0);
    let _ = m.fx.b.declare_ctor(two, "B", &[y], &[zero]);
    // Under `n: Natural`, `Two(n, n)` has no layout, in conversion or under the
    // local.
    let nat = m.fx.nat_ty();
    let scope = [nat];
    let n = m.fx.var(0);
    let open = m.fx.type_app(two, &[n, n]);
    assert!(m.closed_under(&scope, open).is_none());
    assert_eq!(m.laid_under(&scope, open), None);
    // At `n = 0` the two meet and take a tag; at `n = 1` they clash.
    let zero = m.fx.lit(0);
    let at_zero = m.fx.type_app(two, &[zero, zero]);
    assert_eq!(
        m.closed_under(&[], at_zero).as_ref().map(numbers),
        Some((16, 8))
    );
    assert_eq!(m.laid(at_zero), Some((16, 8)));
    let one = m.fx.lit(1);
    let at_one = m.fx.type_app(two, &[one, one]);
    assert_eq!(
        m.closed_under(&[], at_one).as_ref().map(numbers),
        Some((8, 8))
    );
    assert_eq!(m.laid(at_one), Some((8, 8)));
}

#[test]
fn a_field_of_a_type_variable_leaves_whether_it_is_built_stuck() {
    // `W = type (T: Type) { A(x: ghost T), B(n: u64) }`: at a `T` of no
    // constructor `A` is never built and `W(T)` is `B` alone; at any other
    // it has a tag.
    let mut m = Machine::new();
    let sort = m.fx.sort();
    let t = m.fx.erased("T", sort);
    let w = m.fx.b.declare_type("W", &[t], &[]);
    let t = m.fx.var(0);
    let x = m.fx.marked(Mark::Erased, "x", t);
    let _ = m.fx.b.declare_ctor(w, "A", &[x], &[]);
    let word = m.unsigned(3);
    let n = m.fx.many("n", word);
    let _ = m.fx.b.declare_ctor(w, "B", &[n], &[]);
    // Under `T: Type`, `W(T)` has no layout.
    let sort = m.fx.sort();
    let scope = [sort];
    let t = m.fx.var(0);
    let open = m.fx.type_app(w, &[t]);
    assert!(m.closed_under(&scope, open).is_none());
    assert_eq!(m.laid_under(&scope, open), None);
    // At a closed type with a constructor, a tag then a word.
    let tok = plain_type(&mut m.fx, "Tok", &[&[]]);
    let tok = m.fx.b.type_con(tok);
    let at_tok = m.fx.type_app(w, &[tok]);
    assert_eq!(
        m.closed_under(&[], at_tok).as_ref().map(numbers),
        Some((16, 8))
    );
    assert_eq!(m.laid(at_tok), Some((16, 8)));
    // At a type of no constructor, `B` alone.
    let none = plain_type(&mut m.fx, "None", &[]);
    let none = m.fx.b.type_con(none);
    let at_none = m.fx.type_app(w, &[none]);
    assert_eq!(
        m.closed_under(&[], at_none).as_ref().map(numbers),
        Some((8, 8))
    );
    // A field whose type names a variable under a former is decided: under
    // `T: free Type`, `Option(Pointer(T))` laid out above has `Some(value: Pointer(T))`,
    // and `Option(Option(Pointer(T)))` has a tag whatever `T` is.
    let option = option(&mut m);
    let many = m.fx.b.sort_of(SortClass::Many);
    let t = m.fx.var(0);
    let at = m.reference(t);
    let inner = m.fx.type_app(option, &[at]);
    let outer = m.fx.type_app(option, &[inner]);
    assert_eq!(
        m.closed_under(&[many], outer).as_ref().map(numbers),
        Some((16, 8))
    );
}

// ---- the niche a proof gives an integer (`lang.md` section 5) ----------------------

/// `external natural: function (width: Width, x: MachineInteger(.Unsigned, width)) ->
/// Natural;` of `machine.lus`.
fn with_nat() -> (Machine, GlobalId) {
    let mut m = Machine::new();
    let known = *m.fx.b.signature.builtins();
    let width = known
        .type_con(Known::MachineWidth)
        .expect("the fixture declares `Width`");
    let width_ty = m.fx.b.type_con(width);
    let width = m.fx.many("width", width_ty);
    let unsigned = m.fx.ctor(m.signs[0]);
    let given = m.fx.var(0);
    let integer = m.fx.call(m.integer, &[unsigned, given]);
    let x = m.fx.many("x", integer);
    let nat = m.fx.nat_ty();
    let ty = m.fx.b.pi(&[width, x], nat);
    let nat = m.fx.declare("natural", ty, None, GlobalKind::Extern, true);
    m.fx.b
        .signature
        .builtins_mut()
        .set(Known::MachineNat, Found::Global(nat));
    (m, nat)
}

/// How a proof bounds a field, as its type is written.
#[derive(Clone, Copy)]
enum Shape {
    /// `NaturalLess(natural(f), c)`.
    Below,
    /// `NaturalLessOrEqual(natural(f), c)`.
    AtMost,
    /// `NaturalLess(c, natural(f))`.
    Above,
    /// `NaturalLessOrEqual(c, natural(f))`.
    AtLeast,
}

/// The type of a proof of `shape` over the field of width `width` that
/// stands `ix` binders out, and the bound `c`.
fn proof(m: &mut Machine, nat: GlobalId, shape: Shape, width: usize, ix: u32, c: TermId) -> TermId {
    let width = m.fx.ctor(m.widths[width]);
    let field = m.fx.var(ix);
    let of = m.fx.call(nat, &[width, field]);
    match shape {
        Shape::Below => m.fx.lt_of(of, c),
        Shape::AtMost => m.fx.le_of(of, c),
        Shape::Above => m.fx.lt_of(c, of),
        Shape::AtLeast => m.fx.le_of(c, of),
    }
}

#[test]
fn a_proof_beside_an_unsigned_integer_bounds_it_in_four_shapes() {
    // `f: u8` beside a proof of each shape, `c` = 10 (`lang.md` section 5).
    let (mut m, nat) = with_nat();
    let byte = m.unsigned(0);
    for (shape, range) in [
        (Shape::Below, (0, 9)),
        (Shape::AtMost, (0, 10)),
        (Shape::Above, (11, 255)),
        (Shape::AtLeast, (10, 255)),
    ] {
        let ten = m.fx.lit(10);
        let ok = proof(&mut m, nat, shape, 0, 0, ten);
        let ty = plain_type(
            &mut m.fx,
            "Kept",
            &[&[(Mark::Many, byte), (Mark::Erased, ok)]],
        );
        let kept = m.fx.b.type_con(ty);
        assert_eq!(m.laid(kept), Some((1, 1)));
        assert_eq!(range_of(&m, kept), Some((0, 1, range.0, range.1)));
        assert!(matches!(
            &closed(&m, kept),
            Laid::Record(fields, _) if matches!(fields.first(), Some(Some((_, Laid::Bounded { .. }))))
        ));
    }
    // The field is named by its place: a `u16` at 4, after a `u32`, with a
    // word between it and its proof. The niche is at its offset.
    let (half, short, word) = (m.unsigned(2), m.unsigned(1), m.unsigned(3));
    let three = m.fx.lit(3);
    let ok = proof(&mut m, nat, Shape::Below, 1, 1, three);
    let ty = plain_type(
        &mut m.fx,
        "Placed",
        &[&[
            (Mark::Many, half),
            (Mark::Many, short),
            (Mark::Many, word),
            (Mark::Erased, ok),
        ]],
    );
    let placed = m.fx.b.type_con(ty);
    assert_eq!(m.laid(placed), Some((16, 8)));
    assert_eq!(range_of(&m, placed), Some((4, 2, 0, 2)));
    // The same proof one binder further out names the `u64` before the
    // `u16`: the niche is the word's, at 0.
    let three = m.fx.lit(3);
    let first = proof(&mut m, nat, Shape::Below, 3, 1, three);
    let ty = plain_type(
        &mut m.fx,
        "First",
        &[&[
            (Mark::Many, word),
            (Mark::Many, short),
            (Mark::Erased, first),
        ]],
    );
    let first = m.fx.b.type_con(ty);
    assert_eq!(range_of(&m, first), Some((0, 8, 0, 2)));
}

#[test]
fn proofs_that_leave_every_value_or_none_give_no_niche() {
    let (mut m, nat) = with_nat();
    let byte = m.unsigned(0);
    // `f <= 255` of a `u8` leaves every value.
    let top = m.fx.lit(255);
    let every = proof(&mut m, nat, Shape::AtMost, 0, 0, top);
    // `f < 0` leaves none: the record has no value, and no niche.
    let zero = m.fx.lit(0);
    let none = proof(&mut m, nat, Shape::Below, 0, 0, zero);
    // `256 <= f` of a `u8` leaves none either.
    let past = m.fx.lit(256);
    let past = proof(&mut m, nat, Shape::AtLeast, 0, 0, past);
    for (name, ok) in [("Every", every), ("NoValue", none), ("Past", past)] {
        let ty = plain_type(
            &mut m.fx,
            name,
            &[&[(Mark::Many, byte), (Mark::Erased, ok)]],
        );
        let ty = m.fx.b.type_con(ty);
        assert_eq!(m.laid(ty), Some((1, 1)), "{name}");
        assert_eq!(range_of(&m, ty), None, "{name}");
    }
}

#[test]
fn several_proofs_of_one_field_leave_what_they_all_leave() {
    // `100 <= f`, `f < 200` and `f <= 250` of a `u16`: `100 ..= 199`.
    let (mut m, nat) = with_nat();
    let short = m.unsigned(1);
    let hundred = m.fx.lit(100);
    let first = proof(&mut m, nat, Shape::AtLeast, 1, 0, hundred);
    let two_hundred = m.fx.lit(200);
    let second = proof(&mut m, nat, Shape::Below, 1, 1, two_hundred);
    let wide = m.fx.lit(250);
    let third = proof(&mut m, nat, Shape::AtMost, 1, 2, wide);
    let ty = plain_type(
        &mut m.fx,
        "Between",
        &[&[
            (Mark::Many, short),
            (Mark::Erased, first),
            (Mark::Erased, second),
            (Mark::Erased, third),
        ]],
    );
    let between = m.fx.b.type_con(ty);
    assert_eq!(range_of(&m, between), Some((0, 2, 100, 199)));
    // Two that leave nothing between them: no value, no niche.
    let ten = m.fx.lit(10);
    let low = proof(&mut m, nat, Shape::Below, 1, 0, ten);
    let twenty = m.fx.lit(20);
    let high = proof(&mut m, nat, Shape::AtLeast, 1, 1, twenty);
    let ty = plain_type(
        &mut m.fx,
        "Apart",
        &[&[
            (Mark::Many, short),
            (Mark::Erased, low),
            (Mark::Erased, high),
        ]],
    );
    let apart = m.fx.b.type_con(ty);
    assert_eq!(range_of(&m, apart), None);
}

#[test]
fn a_bound_that_is_no_numeral_where_the_type_is_declared_says_nothing() {
    // `Small = type (c: Natural) { S(n: u64, ok: NaturalLess(natural(n), c)) }`: at `c = 10`
    // the bound is still the parameter as declared, so `Option(Small(10))`
    // takes a tag (`lang.md` section 5).
    let (mut m, nat) = with_nat();
    let nat_ty = m.fx.nat_ty();
    let c = m.fx.erased("c", nat_ty);
    let small =
        m.fx.b
            .declare_type_of("Small", &[c], &[], Some(Class::Many));
    let word = m.unsigned(3);
    let n = m.fx.many("n", word);
    let c = m.fx.var(1);
    let ok = proof(&mut m, nat, Shape::Below, 3, 0, c);
    let ok = m.fx.erased("ok", ok);
    let _ = m.fx.b.declare_ctor(small, "S", &[n, ok], &[]);
    let ten = m.fx.lit(10);
    let at_ten = m.fx.type_app(small, &[ten]);
    assert_eq!(range_of(&m, at_ten), None);
    let ty = plain_type(&mut m.fx, "MaybeSmall", &[&[], &[(Mark::Many, at_ten)]]);
    let maybe = m.fx.b.type_con(ty);
    assert_eq!(m.laid(maybe), Some((16, 8)));
    assert_eq!(tag_of(&closed(&m, maybe)), (1, 8));
    // Nor does a bound that computes to a numeral but is not written as
    // one: `NaturalLess(natural(n), .Successor(9))`.
    let nine = m.fx.lit(9);
    let ten = m.fx.succ_of(nine);
    let ok = proof(&mut m, nat, Shape::Below, 3, 0, ten);
    let ty = plain_type(
        &mut m.fx,
        "Computed",
        &[&[(Mark::Many, word), (Mark::Erased, ok)]],
    );
    let computed = m.fx.b.type_con(ty);
    assert_eq!(range_of(&m, computed), None);
}

/// `BelowTen = type { BelowTen(n: u64, ok: NaturalLess(natural(n), 10)) }`.
fn below_ten(m: &mut Machine, nat: GlobalId) -> TermId {
    let word = m.unsigned(3);
    let ten = m.fx.lit(10);
    let ok = proof(m, nat, Shape::Below, 3, 0, ten);
    let ty = plain_type(
        &mut m.fx,
        "BelowTen",
        &[&[(Mark::Many, word), (Mark::Erased, ok)]],
    );
    m.fx.b.type_con(ty)
}

#[test]
fn a_tuple_type_takes_no_niche_from_its_proofs() {
    // `(n: u64, ok: NaturalLess(natural(n), 10))` is one type with any term conversion
    // makes it, as one whose bound is a parameter at 10, so its proofs
    // narrow nothing: `Option` of it takes a tag (`lang.md` section 5).
    let (mut m, nat) = with_nat();
    let option = option(&mut m);
    let word = m.unsigned(3);
    let n = m.fx.many("n", word);
    let ten = m.fx.lit(10);
    let ok = proof(&mut m, nat, Shape::Below, 3, 0, ten);
    let ok = m.fx.erased("ok", ok);
    let tuple = m.fx.b.tuple_ty(&[n, ok]);
    assert_eq!(range_of(&m, tuple), None);
    let maybe = m.fx.type_app(option, &[tuple]);
    assert_eq!(m.laid(maybe), Some((16, 8)));
    assert_eq!(tag_of(&closed(&m, maybe)), (1, 8));
}

#[test]
fn an_option_of_a_proven_integer_is_the_integer_with_none_below_its_lowest_value() {
    // `Option(BelowTen)` is 8 bytes, `.None` at `2^64 - 1`, just below 0
    // (`lang.md` section 5).
    let (mut m, nat) = with_nat();
    let option = option(&mut m);
    let below = below_ten(&mut m, nat);
    let maybe = m.fx.type_app(option, &[below]);
    assert_eq!(m.laid(maybe), Some((8, 8)));
    assert_eq!(niche_of(&closed(&m, maybe)), (1, 0, 8, u64::MAX));
    // `Option` of `(n: u8, ok: NaturalLessOrEqual(10, natural(n)))` puts `.None` at 9.
    let byte = m.unsigned(0);
    let ten = m.fx.lit(10);
    let ok = proof(&mut m, nat, Shape::AtLeast, 0, 0, ten);
    let ty = plain_type(
        &mut m.fx,
        "AtLeastTen",
        &[&[(Mark::Many, byte), (Mark::Erased, ok)]],
    );
    let named = m.fx.b.type_con(ty);
    let maybe = m.fx.type_app(option, &[named]);
    assert_eq!(m.laid(maybe), Some((1, 1)));
    assert_eq!(niche_of(&closed(&m, maybe)), (1, 0, 1, 9));
    // `layout` writes the integer, which `Layout` has no bound for, and
    // `size` is 8.
    let measured = m.fx.call(m.size, &[below]);
    let eight = m.fx.lit(8);
    assert!(converts(&mut m, &[], measured, eight));
}

#[test]
fn a_proven_integer_inside_an_array_gives_no_niche() {
    // An array has no niche, whatever its elements hold: `Option` of an
    // array of one `BelowTen` takes a tag.
    let (mut m, nat) = with_nat();
    let option = option(&mut m);
    let below = below_ten(&mut m, nat);
    let row = m.array(below, 1);
    assert_eq!(range_of(&m, row), None);
    let maybe = m.fx.type_app(option, &[row]);
    assert_eq!(m.laid(maybe), Some((16, 8)));
    assert_eq!(tag_of(&closed(&m, maybe)), (1, 8));
    // A record that holds the array has none either.
    let held = m.record("HoldsRow", &[row]);
    assert_eq!(range_of(&m, held), None);
}

#[test]
fn a_proof_that_an_integer_is_above_zero_frees_zero() {
    // `NonZero(n: u64, ok: NaturalLess(0, natural(n)))` holds `1 ..= 2^64 - 1`, so
    // `Option` of it is the integer, `.None` the zero (`lang.md` section 5).
    let (mut m, nat) = with_nat();
    let option = option(&mut m);
    let word = m.unsigned(3);
    let zero = m.fx.lit(0);
    let ok = proof(&mut m, nat, Shape::Above, 3, 0, zero);
    let ty = plain_type(
        &mut m.fx,
        "NonZero",
        &[&[(Mark::Many, word), (Mark::Erased, ok)]],
    );
    let nonzero = m.fx.b.type_con(ty);
    assert_eq!(range_of(&m, nonzero), Some((0, 8, 1, u64::MAX)));
    let maybe = m.fx.type_app(option, &[nonzero]);
    assert_eq!(m.laid(maybe), Some((8, 8)));
    assert_eq!(niche_of(&closed(&m, maybe)), (1, 0, 8, 0));
    // `NaturalLessOrEqual(1, natural(n))` of a `u8`: `Option` of it is one byte, and
    // takes the one value left out, so `Option` of that takes a tag, two
    // bytes.
    let byte = m.unsigned(0);
    let one = m.fx.lit(1);
    let ok = proof(&mut m, nat, Shape::AtLeast, 0, 0, one);
    let ty = plain_type(
        &mut m.fx,
        "Positive",
        &[&[(Mark::Many, byte), (Mark::Erased, ok)]],
    );
    let positive = m.fx.b.type_con(ty);
    assert_eq!(range_of(&m, positive), Some((0, 1, 1, 255)));
    let maybe = m.fx.type_app(option, &[positive]);
    assert_eq!(m.laid(maybe), Some((1, 1)));
    assert_eq!(niche_of(&closed(&m, maybe)), (1, 0, 1, 0));
    assert_eq!(range_of(&m, maybe), Some((0, 1, 0, 255)));
    let twice = m.fx.type_app(option, &[maybe]);
    assert_eq!(m.laid(twice), Some((2, 1)));
    assert_eq!(tag_of(&closed(&m, twice)), (1, 1));
}

/// A global over `(m: Natural, n: Natural)` whose body is `function (m, n) { body }`,
/// `body` under the two binders.
fn over_two(m: &mut Machine, name: &str, body: TermId) -> GlobalId {
    let nat_ty = m.fx.nat_ty();
    let binders = [m.fx.erased("m", nat_ty), m.fx.erased("n", nat_ty)];
    let sort = m.fx.b.sort_of(SortClass::Prop);
    let ty = m.fx.b.pi(&binders, sort);
    let lam = m.fx.b.lam(&binders, body);
    m.fx.define(name, ty, lam, true)
}

/// Whether `(f: u8, ok: head(1, natural(f)))` holds `1 ..= 255`, or no niche.
fn bounds_by(
    m: &mut Machine,
    nat: GlobalId,
    name: &str,
    head: TermId,
) -> Option<(u64, u32, u64, u64)> {
    let byte = m.unsigned(0);
    let one = m.fx.lit(1);
    let width = m.fx.ctor(m.widths[0]);
    let field = m.fx.var(0);
    let of = m.fx.call(nat, &[width, field]);
    let ok = m.fx.b.app(head, &[one, of]);
    let ty = plain_type(
        &mut m.fx,
        name,
        &[&[(Mark::Many, byte), (Mark::Erased, ok)]],
    );
    let ty = m.fx.b.type_con(ty);
    range_of(m, ty)
}

#[test]
fn le_is_read_by_its_own_name_alone() {
    // A source `NaturalLessOrEqual(a, b)` is a call of the global `NaturalLessOrEqual`
    // of the prelude, a function by recursion on its two numbers, and the
    // bound is read off that call as it is written (`lang.md` 1.3, section
    // 5).
    let (mut m, nat) = with_nat();
    let named = m.fx.b.global(m.fx.le);
    assert_eq!(bounds_by(&mut m, nat, "Named", named), Some((0, 1, 1, 255)));
    // Another global with the same type and body is not the one the prelude
    // declares.
    let Some(decl) = m.fx.b.signature.global(m.fx.le).copied() else {
        panic!("the fixture declares `NaturalLessOrEqual`");
    };
    let Some(body) = decl.body else {
        panic!("`NaturalLessOrEqual` has a body");
    };
    let again = m.fx.define("LessOrEqualAgain", decl.ty, body, true);
    let again = m.fx.b.global(again);
    assert_eq!(bounds_by(&mut m, nat, "Again", again), None);
    // Nor is a global whose body calls it on its binders in order: the
    // layout reads the name as written, and unfolds nothing.
    let (second, first) = (m.fx.var(0), m.fx.var(1));
    let in_order = m.fx.le_of(first, second);
    let wrapped = over_two(&mut m, "Wrapped", in_order);
    let wrapped = m.fx.b.global(wrapped);
    assert_eq!(bounds_by(&mut m, nat, "Wrapped", wrapped), None);
    // Nor is the call with its arguments turned, behind a name: that is `Ge`.
    let (second, first) = (m.fx.var(0), m.fx.var(1));
    let turned = m.fx.le_of(second, first);
    let turned = over_two(&mut m, "Ge", turned);
    let turned = m.fx.b.global(turned);
    assert_eq!(bounds_by(&mut m, nat, "Turned", turned), None);
    // Nor is a type former that states the same order with constructors.
    let former = m.fx.b.type_con(m.fx.at_most);
    assert_eq!(bounds_by(&mut m, nat, "Former", former), None);
}

/// What the kernel refuses of the definitions named in `names`, of `text`
/// over the library of the repository. The elaborator and the passes over
/// the core accept the program as it is written.
fn kernel_refuses(name: &str, text: &str, names: &[&str]) -> Vec<(String, lus_kernel::Why)> {
    let repo = lus_testkit::repo_root();
    let dir = std::env::temp_dir().join(format!("lus-size-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    if let Err(error) = std::fs::create_dir_all(&dir) {
        panic!("cannot make {}: {error}", dir.display());
    }
    let file = dir.join("main.lus");
    if let Err(error) = std::fs::write(&file, text) {
        panic!("cannot write {}: {error}", file.display());
    }
    let roots = vec![(
        "std".to_string(),
        repo.join("std").to_string_lossy().into_owned(),
    )];
    let inputs = vec![dir.to_string_lossy().into_owned()];
    let answer = lus_testkit::with_big_stack(|| {
        let mut session = lus_elab::load(&lus_elab::DiskFiles, &roots, &inputs);
        lus_elab::collect(&mut session);
        let mut run = lus_elab::elaborate(&session);
        let mut said = session.diagnostics().to_vec();
        said.extend(run.diagnostics().iter().cloned());
        said.extend(lus_elab::passes::run(&mut run));
        let said: Vec<String> = said
            .iter()
            .map(|diag| format!("{}: {}", diag.code, diag.message))
            .collect();
        assert!(said.is_empty(), "{}", said.join("\n"));
        let globals: Vec<GlobalId> = run
            .declared()
            .iter()
            .flat_map(|declared| (declared.globals.0..declared.globals.1).map(GlobalId::new))
            .collect();
        let ctx = run.ctx();
        let cx = ctx.cx();
        let name_of = |id: GlobalId| {
            cx.signature()
                .global(id)
                .map_or_else(String::new, |decl| ctx.text_of(decl.name))
        };
        let some_value = |name| ctx.text_of(name) == "self";
        let answer = lus_kernel::check_program(
            cx.store(),
            cx.signature(),
            run.check_info(),
            &globals,
            &some_value,
            &[],
        );
        answer
            .err()
            .unwrap_or_default()
            .iter()
            .map(|refusal| (name_of(refusal.global), refusal.why))
            .filter(|(name, _)| names.contains(&name.as_str()))
            .collect()
    });
    let _ = std::fs::remove_dir_all(&dir);
    answer
}

/// A program over the library that states the size of an `Option` of a
/// record whose byte a proof bounds below.
const SMALL: &str = "\
(size) = std.memory;

Small = type { public Small(n: u8, low: 3 <= natural(n)) };

one = function () -> size(Option(Small)) == 1 { .Reflexivity };
twice = function () -> size(Option(Option(Small))) == 1 { .Reflexivity };
";

#[test]
fn the_library_s_le_bounds_a_byte_and_its_option_is_one_byte() {
    // `Small(n: u8, low: NaturalLessOrEqual(3, natural(n)))` holds `3 ..= 255`: `Option` of it
    // puts `.None` at 2, and `Option` of that at 1, each one byte (`lang.md`
    // section 5). The kernel lays it out by its own reading of `NaturalLessOrEqual`.
    assert_eq!(
        kernel_refuses("small", SMALL, &["one", "twice"]),
        Vec::new()
    );
}

// ---- a tag width the definition fixes (`lang.md` 2.2, section 5) ----------------

/// A `free type` of no parameter whose definition says `#[tagged(W)]`, `W` of
/// `width` bytes, with the constructors `constructors` lists.
fn tagged_type(m: &mut Machine, name: &str, width: u32, ctors: &[&[(Mark, TermId)]]) -> TermId {
    let fx = &mut m.fx;
    let name = fx.b.name(name);
    let empty = fx.b.telescope(&[]);
    let level = fx.b.level();
    let ty = fx.b.signature.add_type_con(TypeConDecl {
        name,
        params: empty,
        indices: empty,
        level,
        class: Some(Class::Many),
        claim: false,
        ctors: Vec::new(),
        tagged: Some(width),
    });
    for (number, fields) in ctors.iter().enumerate() {
        let binders: Vec<_> = fields
            .iter()
            .enumerate()
            .map(|(at, &(mark, field))| fx.marked(mark, &format!("f{at}"), field))
            .collect();
        let _ = fx.b.declare_ctor(ty, &format!("c{number}"), &binders, &[]);
    }
    fx.b.type_con(ty)
}

/// Why the kernel refuses to lay out the closed type `ty`, if it does.
fn refused_layout(m: &Machine, ty: TermId) -> Option<lus_kernel::Why> {
    let info = m.fx.info();
    let mut kernel = Kernel::new(&m.fx.b.store, &m.fx.b.signature, &info);
    eval(&mut kernel, &Env::new(), ty)
        .and_then(|ty| laid(&mut kernel, &Context::new(), &ty))
        .err()
        .map(|refusal| refusal.why)
}

#[test]
fn a_tagged_type_has_the_tag_shape_at_its_width_where_the_niche_shape_would_apply() {
    // `Slot = type { Empty, Full(at: Pointer(u64)) }` is one word, `.Empty` the
    // zero; under `#[tagged(W)]` it is a tag of `W` and the address at 8, 16
    // bytes, at each width (`lang.md` section 5).
    let mut m = Machine::new();
    let word = m.unsigned(3);
    let at = m.reference(word);
    let ty = plain_type(&mut m.fx, "Slot", &[&[], &[(Mark::Many, at)]]);
    let slot = m.fx.b.type_con(ty);
    assert_eq!(m.laid(slot), Some((8, 8)));
    for width in [1, 2, 4, 8] {
        let tagged = tagged_type(&mut m, "Slot", width, &[&[], &[(Mark::Many, at)]]);
        assert_eq!(m.laid(tagged), Some((16, 8)), "{width}");
        assert_eq!(tag_of(&closed(&m, tagged)), (width, 8), "{width}");
    }
    // Where the record held is one byte, the width moves the record and
    // sets the alignment: 2, 4, 8 and 16 bytes against 1 at the niche shape.
    let ty = shown_type(&mut m.fx, "Tri", &[&[], &[], &[]]);
    let tri = m.fx.b.type_con(ty);
    let ty = plain_type(&mut m.fx, "Small", &[&[], &[(Mark::Many, tri)]]);
    let small = m.fx.b.type_con(ty);
    assert_eq!(m.laid(small), Some((1, 1)));
    for (width, numbers) in [(1, (2, 1)), (2, (4, 2)), (4, (8, 4)), (8, (16, 8))] {
        let tagged = tagged_type(&mut m, "Small", width, &[&[], &[(Mark::Many, tri)]]);
        assert_eq!(m.laid(tagged), Some(numbers), "{width}");
        assert_eq!(
            tag_of(&closed(&m, tagged)),
            (width, numbers.0 / 2),
            "{width}"
        );
    }
    // The tag of a tagged type is a niche of its width for a type that holds
    // it: `Option` of `Tri` tagged at 2 bytes takes `2^16 - 1`.
    let wide = tagged_type(&mut m, "WideTri", 2, &[&[], &[], &[]]);
    assert_eq!(range_of(&m, wide), Some((0, 2, 0, 2)));
    let ty = plain_type(&mut m.fx, "MaybeWide", &[&[], &[(Mark::Many, wide)]]);
    let maybe = m.fx.b.type_con(ty);
    assert_eq!(m.laid(maybe), Some((2, 2)));
    assert_eq!(niche_of(&closed(&m, maybe)), (1, 0, 2, (1 << 16) - 1));
}

#[test]
fn a_wider_tag_moves_the_records_to_the_first_offset_after_it() {
    // Three constructors of one `u32`: 8 bytes with a tag of 1 byte or of
    // 4, the `u32` at 4; 16 with a tag of 8, the `u32` at 8 (`lang.md`
    // section 5).
    let mut m = Machine::new();
    let half = m.unsigned(2);
    let ctors: [&[(Mark, TermId)]; 3] = [
        &[(Mark::Many, half)],
        &[(Mark::Many, half)],
        &[(Mark::Many, half)],
    ];
    for (width, numbers, start) in [
        (1, (8, 4), 4),
        (2, (8, 4), 4),
        (4, (8, 4), 4),
        (8, (16, 8), 8),
    ] {
        let tagged = tagged_type(&mut m, "Thirds", width, &ctors);
        assert_eq!(m.laid(tagged), Some(numbers), "{width}");
        assert_eq!(tag_of(&closed(&m, tagged)), (width, start), "{width}");
    }
}

#[test]
fn a_tag_width_that_does_not_hold_the_last_constructor_is_refused() {
    // `#[tagged(u8)]` on 257 constructors, and a width that is no width of a
    // tag: the kernel refuses the layout and the declaration, whatever the
    // elaborator said (`lang.md` 2.2).
    let mut m = Machine::new();
    let none: Vec<&[(Mark, TermId)]> = vec![&[]; 257];
    let narrow = tagged_type(&mut m, "Narrow", 1, &none);
    assert_eq!(refused_layout(&m, narrow), Some(lus_kernel::Why::Tagged));
    let fits = tagged_type(&mut m, "Fits", 2, &none);
    assert_eq!(m.laid(fits), Some((2, 2)));
    let odd = tagged_type(&mut m, "Odd", 3, &[&[], &[]]);
    assert_eq!(refused_layout(&m, odd), Some(lus_kernel::Why::Tagged));
    let info = m.fx.info();
    let known = m.fx.b.signature.type_con_count();
    let mut kernel = Kernel::new(&m.fx.b.store, &m.fx.b.signature, &info);
    let checked: Vec<Option<lus_kernel::Why>> = (0..known)
        .map(TypeConId::new)
        .filter(|&id| {
            m.fx.b
                .signature
                .type_con(id)
                .is_some_and(|decl| decl.tagged.is_some())
        })
        .map(|id| {
            lus_kernel::typing::check_type_con(&mut kernel, id)
                .err()
                .map(|refusal| refusal.why)
        })
        .collect();
    assert_eq!(
        checked,
        vec![
            Some(lus_kernel::Why::Tagged),
            None,
            Some(lus_kernel::Why::Tagged)
        ]
    );
}
