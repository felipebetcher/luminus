//! The layout the checker computes, held against the one the backend gives
//! each type it compiles (`lang.md` section 5). A proof speaks of `layout`,
//! and the program runs on the backend's layout, so a build goes on only
//! where the two agree: the size, the alignment, the offset and the size of
//! each leaf, and of a type of several constructors where its fields start
//! and which constructor of one word holds the address.

use lus_backend::layout::{Layouts, VariantLayout};
use lus_backend::lower::judge::Value;
use lus_backend::lower::shown::shown;
use lus_backend::rir::{CtorDef, Lay, Program, Ty, VariantDef, VariantId};
use lus_core::nat::BigUint;
use lus_kernel::Kernel;
use lus_kernel::size::{Laid, closed_laid};
use lus_term::check::CheckInfo;
use lus_term::ids::Name;
use lus_term::signature::Signature;
use lus_term::store::TermStore;

/// How many leaves of one type are compared. An array longer than that is
/// compared by its numbers and its first leaves.
const MOST: usize = 4096;

/// The first of the types the backend laid out whose layout the kernel
/// gives another way, written with `names`. A type at which `layout` is
/// stuck is not compared: no proof reads a number of it. Each type is the
/// kernel's value of it under the one placeholder of the backend's keys, and
/// is laid out under no local, as the kernel lays out a type the checker
/// proved with.
pub(crate) fn first_apart(
    (store, signature, info): (&TermStore, &Signature, &CheckInfo),
    names: &dyn Fn(Name) -> String,
    program: &Program,
    layouts: &Layouts,
    laid: &[(Value, Lay)],
) -> Option<String> {
    let mut kernel = Kernel::new(store, signature, info);
    for (ty, lay) in laid {
        let found = closed_laid(&mut kernel, ty).ok().flatten();
        if found.is_some_and(|found| !agree(&found, lay, program, layouts)) {
            return Some(shown(&mut kernel, names, &[], ty));
        }
    }
    None
}

/// Whether the kernel's layout of a type and what a place of it holds in the
/// backend are one layout.
pub(crate) fn agree(laid: &Laid, lay: &Lay, program: &Program, layouts: &Layouts) -> bool {
    let Some(numbers) = layouts.of_lay(lay) else {
        return false;
    };
    if !same_numbers(laid, numbers.size, numbers.align) {
        return false;
    }
    let Some(theirs) = layouts.leaf_places(program, lay, MOST) else {
        return false;
    };
    let mut ours = Vec::new();
    leaves(laid, &BigUint::ZERO, &mut ours);
    same_leaves(&ours, &theirs, program, layouts)
}

/// Whether a layout has this size and this alignment.
fn same_numbers(laid: &Laid, size: u64, align: u64) -> bool {
    let numbers = laid.numbers();
    numbers.size == BigUint::from(size) && numbers.align == BigUint::from(align)
}

/// The leaves of a layout from `base` on, each with its offset: a scalar is
/// one, and so is a bounded one and a type of several constructors, and what
/// takes no byte has none. No more than [`MOST`] are listed.
fn leaves<'a>(laid: &'a Laid, base: &BigUint, out: &mut Vec<(BigUint, &'a Laid)>) {
    if out.len() >= MOST || laid.numbers().size == BigUint::ZERO {
        return;
    }
    match laid {
        Laid::Array(element, count) => {
            let size = element.numbers().size;
            let mut at = base.clone();
            let mut left = count.clone();
            while left > BigUint::ZERO && out.len() < MOST {
                leaves(element, &at, out);
                at += &size;
                left -= 1u32;
            }
        }
        Laid::Unaligned(inner) => leaves(inner, base, out),
        Laid::Record(fields, _) => {
            for (offset, field) in fields.iter().flatten() {
                leaves(field, &(base + offset), out);
            }
        }
        Laid::Scalar(..)
        | Laid::Bounded { .. }
        | Laid::Tagged { .. }
        | Laid::Untagged(..)
        | Laid::Niche { .. } => {
            out.push((base.clone(), laid));
        }
    }
}

/// Whether the leaves of the kernel and of the backend sit at the same
/// offsets with the same sizes, an integer bounded alike on both sides, and
/// a type of several constructors laid out alike on both sides.
fn same_leaves(
    ours: &[(BigUint, &Laid)],
    theirs: &[(u64, &Lay)],
    program: &Program,
    layouts: &Layouts,
) -> bool {
    let scalar = |laid: &Laid, ty: Ty| {
        !matches!(ty, Ty::Variant(_))
            && layouts
                .of_ty(ty)
                .is_some_and(|numbers| same_numbers(laid, numbers.size, numbers.align))
    };
    ours.len() == theirs.len()
        && ours.iter().zip(theirs).all(|((offset, laid), (at, lay))| {
            *offset == BigUint::from(*at)
                && match (laid, lay) {
                    (Laid::Scalar(..), Lay::Leaf(ty)) => scalar(laid, *ty),
                    (
                        Laid::Bounded {
                            scalar: inner,
                            lo: low,
                            hi: high,
                        },
                        Lay::Bounded { of, lo, hi },
                    ) => {
                        *low == BigUint::from(*lo)
                            && *high == BigUint::from(*hi)
                            && scalar(inner, *of)
                    }
                    (Laid::Scalar(..) | Laid::Bounded { .. }, _) => false,
                    (_, Lay::Leaf(Ty::Variant(id))) => variant(laid, *id, program, layouts),
                    _ => false,
                }
        })
}

/// Whether the kernel's layout of a type of several constructors and the
/// backend's variant are one layout.
fn variant(laid: &Laid, id: VariantId, program: &Program, layouts: &Layouts) -> bool {
    let (Some(def), Some(found)) = (program.variant(id), layouts.of_variant(id)) else {
        return false;
    };
    if !same_numbers(laid, found.size, found.align) {
        return false;
    }
    match laid {
        // The niche shape: the constructor held, where its niche is and the
        // values taken, and every record at offset 0.
        Laid::Niche {
            ctors,
            held,
            at,
            width,
            low,
            ..
        } => {
            found.held.is_some_and(|found_held| {
                usize::try_from(found_held.ctor).ok() == Some(*held)
                    && BigUint::from(found_held.niche.at) == *at
                    && found_held.niche.width == u64::from(*width)
                    && BigUint::from(found_held.niche.lo) == *low
            }) && found.payload_offset == 0
                && same_records(ctors, found, def, program, layouts)
        }
        Laid::Tagged {
            ctors, tag, start, ..
        } => {
            found.held.is_none()
                && !found.untagged
                && found.tag_size == u64::from(*tag)
                && *start == BigUint::from(found.payload_offset)
                && same_records(ctors, found, def, program, layouts)
        }
        // With no tag every constructor starts at 0.
        Laid::Untagged(records, _) => {
            found.untagged
                && found.payload_offset == 0
                && same_records(records, found, def, program, layouts)
        }
        _ => false,
    }
}

/// Whether the kernel's constructors of a type of several constructors and
/// the backend's lay their leaves out alike, from the start of the payload.
fn same_records(
    records: &[Laid],
    found: &VariantLayout,
    def: &VariantDef,
    program: &Program,
    layouts: &Layouts,
) -> bool {
    records.len() == def.ctors.len()
        && records
            .iter()
            .zip(&def.ctors)
            .enumerate()
            .all(|(number, (record, ctor))| {
                let mut ours = Vec::new();
                leaves(record, &BigUint::ZERO, &mut ours);
                let theirs = payload(found, number, ctor, program, layouts);
                theirs.is_some_and(|theirs| {
                    let theirs: Vec<(u64, &Lay)> =
                        theirs.iter().map(|(at, lay)| (*at, lay)).collect();
                    same_leaves(&ours, &theirs, program, layouts)
                })
            })
}

/// The leaves of one constructor of a variant, each with its offset from
/// the start of the payload, and with its bound where it holds one in
/// memory. No more than [`MOST`] are listed, as on the side of the kernel.
fn payload(
    found: &VariantLayout,
    number: usize,
    ctor: &CtorDef,
    program: &Program,
    layouts: &Layouts,
) -> Option<Vec<(u64, Lay)>> {
    let offsets = &found.ctors.get(number)?.offsets;
    let leaves: Vec<Lay> = match &ctor.memory {
        Some(lays) => {
            let mut all = Vec::with_capacity(ctor.fields.len());
            for lay in lays {
                let left = MOST.saturating_sub(all.len());
                let places = layouts.leaf_places(program, lay, left)?;
                all.extend(places.into_iter().map(|(_, leaf)| leaf.clone()));
            }
            all
        }
        None => ctor
            .fields
            .iter()
            .copied()
            .take(MOST)
            .map(Lay::Leaf)
            .collect(),
    };
    let listed = offsets.len().min(MOST);
    (offsets.len() == ctor.fields.len() && leaves.len() == listed)
        .then(|| offsets.iter().copied().zip(leaves).collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    use lus_backend::layout::Target;
    use lus_backend::rir::build::Builder;
    use lus_kernel::size::{Layout, Scalar};
    use lus_term::ids::TermId;

    fn numbers(size: u32, align: u32) -> Layout {
        Layout {
            size: BigUint::from(size),
            align: BigUint::from(align),
        }
    }

    fn scalar(kind: Scalar, bytes: u32) -> Laid {
        Laid::Scalar(kind, numbers(bytes, bytes))
    }

    fn at(offset: u32, laid: Laid) -> Option<(BigUint, Laid)> {
        Some((BigUint::from(offset), laid))
    }

    /// A program of one struct `(u8, u64)`, and one variant of a tag, an
    /// empty constructor and one of a `u32`, and one of an address beside
    /// nothing.
    fn program() -> (Program, Lay, Lay, Lay) {
        let mut b = Builder::new();
        let pair = b
            .struct_layout("pair", &[Lay::Leaf(Ty::I8), Lay::Leaf(Ty::I64)])
            .unwrap_or_else(|why| panic!("{why:?}"));
        let ctor = |name: &str, fields: Vec<Ty>| CtorDef {
            name: name.to_string(),
            fields,
            memory: None,
        };
        let tagged = b
            .variant(
                "tagged",
                vec![ctor("none", vec![]), ctor("some", vec![Ty::I32])],
            )
            .unwrap_or_else(|why| panic!("{why:?}"));
        let word = b
            .variant(
                "word",
                vec![ctor("none", vec![]), ctor("some", vec![Ty::Ptr])],
            )
            .unwrap_or_else(|why| panic!("{why:?}"));
        let program = b.finish().unwrap_or_else(|why| panic!("{why:?}"));
        (
            program,
            Lay::Struct(pair),
            Lay::Leaf(Ty::Variant(tagged)),
            Lay::Leaf(Ty::Variant(word)),
        )
    }

    #[test]
    fn a_record_agrees_and_a_moved_offset_does_not() {
        let (program, pair, _, _) = program();
        let layouts =
            Layouts::new(&program, Target::X8664Linux).unwrap_or_else(|why| panic!("{why}"));
        let record = |second: u32| {
            Laid::Record(
                vec![
                    at(0, scalar(Scalar::Number(false), 1)),
                    None,
                    at(second, scalar(Scalar::Number(false), 8)),
                ],
                numbers(16, 8),
            )
        };
        assert!(agree(&record(8), &pair, &program, &layouts));
        assert!(!agree(&record(4), &pair, &program, &layouts));
        // Another size, or a scalar of another width at the same offset.
        let bigger = Laid::Record(
            vec![
                at(0, scalar(Scalar::Number(false), 1)),
                at(8, scalar(Scalar::Number(false), 8)),
            ],
            numbers(24, 8),
        );
        assert!(!agree(&bigger, &pair, &program, &layouts));
        let narrow = Laid::Record(
            vec![
                at(0, scalar(Scalar::Number(false), 1)),
                at(8, scalar(Scalar::Number(false), 4)),
            ],
            numbers(16, 8),
        );
        assert!(!agree(&narrow, &pair, &program, &layouts));
    }

    #[test]
    fn a_tag_and_a_niche_agree_and_their_mutants_do_not() {
        let (program, _, tagged, word) = program();
        let layouts =
            Layouts::new(&program, Target::X8664Linux).unwrap_or_else(|why| panic!("{why}"));
        let none = Laid::Record(Vec::new(), numbers(0, 1));
        let some = Laid::Record(vec![at(0, scalar(Scalar::Number(false), 4))], numbers(4, 4));
        // A tag of one byte, and the `u32` at 4 (`lang.md` 5).
        let with_tag = |tag: u32, start: u32| Laid::Tagged {
            ctors: vec![none.clone(), some.clone()],
            tag,
            start: BigUint::from(start),
            numbers: numbers(8, 4),
        };
        assert!(agree(&with_tag(1, 4), &tagged, &program, &layouts));
        assert!(!agree(&with_tag(1, 8), &tagged, &program, &layouts));
        assert!(!agree(&with_tag(4, 4), &tagged, &program, &layouts));
        let no_tag = Laid::Untagged(vec![none.clone(), some], numbers(8, 4));
        assert!(!agree(&no_tag, &tagged, &program, &layouts));
        // `.none` is the zero of the address the other holds.
        let address = Laid::Record(vec![at(0, scalar(Scalar::Address, 8))], numbers(8, 8));
        let niche = |held: usize, low: u32| Laid::Niche {
            ctors: vec![none.clone(), address.clone()],
            held,
            at: BigUint::ZERO,
            width: 8,
            low: BigUint::from(low),
            numbers: numbers(8, 8),
        };
        assert!(agree(&niche(1, 0), &word, &program, &layouts));
        assert!(!agree(&niche(0, 0), &word, &program, &layouts));
        assert!(!agree(&niche(1, 1), &word, &program, &layouts));
    }

    #[test]
    fn a_bound_agrees_where_both_sides_bound_the_integer_alike() {
        // `some` holds an integer that proofs leave `0 ..= 9`, so `none` is
        // the value just below 0, wrapping (`lang.md` 5).
        let mut b = Builder::new();
        let bounded = |hi: u128| Lay::Bounded {
            of: Ty::I64,
            lo: 0,
            hi,
        };
        let ctor = |name: &str, fields: Vec<Ty>, memory: Option<Vec<Lay>>| CtorDef {
            name: name.to_string(),
            fields,
            memory,
        };
        let digit = b
            .variant(
                "digit",
                vec![
                    ctor("none", vec![], None),
                    ctor("some", vec![Ty::I64], Some(vec![bounded(9)])),
                ],
            )
            .unwrap_or_else(|why| panic!("{why:?}"));
        let pair = b
            .struct_layout("pair", &[Lay::Leaf(Ty::I8), bounded(9)])
            .unwrap_or_else(|why| panic!("{why:?}"));
        let program = b.finish().unwrap_or_else(|why| panic!("{why:?}"));
        let layouts =
            Layouts::new(&program, Target::X8664Linux).unwrap_or_else(|why| panic!("{why}"));
        let word = scalar(Scalar::Number(false), 8);
        let within = |hi: u32| Laid::Bounded {
            scalar: Box::new(word.clone()),
            lo: BigUint::ZERO,
            hi: BigUint::from(hi),
        };
        let none = Laid::Record(Vec::new(), numbers(0, 1));
        let some = |field: Laid| Laid::Record(vec![at(0, field)], numbers(8, 8));
        let top = BigUint::from(u64::MAX);
        let niche = |field: Laid, low: BigUint| Laid::Niche {
            ctors: vec![none.clone(), some(field)],
            held: 1,
            at: BigUint::ZERO,
            width: 8,
            low,
            numbers: numbers(8, 8),
        };
        let lay = Lay::Leaf(Ty::Variant(digit));
        assert!(agree(
            &niche(within(9), top.clone()),
            &lay,
            &program,
            &layouts
        ));
        // Another bound, or none, is another layout.
        assert!(!agree(
            &niche(within(8), top.clone()),
            &lay,
            &program,
            &layouts
        ));
        assert!(!agree(&niche(word.clone(), top), &lay, &program, &layouts));
        assert!(!agree(
            &niche(within(9), BigUint::ZERO),
            &lay,
            &program,
            &layouts
        ));
        // A record keeps the bound of its field.
        let record = |field: Laid| {
            Laid::Record(
                vec![at(0, scalar(Scalar::Number(false), 1)), at(8, field)],
                numbers(16, 8),
            )
        };
        let pair = Lay::Struct(pair);
        assert!(agree(&record(within(9)), &pair, &program, &layouts));
        assert!(!agree(&record(word), &pair, &program, &layouts));
    }

    #[test]
    fn a_layout_with_no_tag_agrees_and_one_read_with_a_tag_does_not() {
        let mut b = Builder::new();
        let ctor = |name: &str, fields: Vec<Ty>| CtorDef {
            name: name.to_string(),
            fields,
            memory: None,
        };
        let pick = b
            .untagged_variant(
                "pick",
                vec![
                    ctor("wide", vec![Ty::I64, Ty::I64]),
                    ctor("narrow", vec![Ty::I32]),
                ],
            )
            .unwrap_or_else(|why| panic!("{why:?}"));
        let program = b.finish().unwrap_or_else(|why| panic!("{why:?}"));
        let layouts =
            Layouts::new(&program, Target::X8664Linux).unwrap_or_else(|why| panic!("{why}"));
        let word = scalar(Scalar::Number(false), 8);
        let wide = Laid::Record(vec![at(0, word.clone()), at(8, word)], numbers(16, 8));
        let narrow = Laid::Record(vec![at(0, scalar(Scalar::Number(false), 4))], numbers(4, 4));
        let lay = Lay::Leaf(Ty::Variant(pick));
        let no_tag = Laid::Untagged(vec![wide.clone(), narrow.clone()], numbers(16, 8));
        assert!(agree(&no_tag, &lay, &program, &layouts));
        // The same bytes read as a tag and a payload at 0 are another layout.
        let with_tag = Laid::Tagged {
            ctors: vec![wide, narrow.clone()],
            tag: 1,
            start: BigUint::ZERO,
            numbers: numbers(16, 8),
        };
        assert!(!agree(&with_tag, &lay, &program, &layouts));
        // A constructor moved in the union is another layout too.
        let moved = Laid::Record(
            vec![at(8, scalar(Scalar::Number(false), 4))],
            numbers(12, 4),
        );
        let shifted = Laid::Untagged(vec![narrow.clone(), moved], numbers(16, 8));
        assert!(!agree(&shifted, &lay, &program, &layouts));
    }

    #[test]
    fn a_constructor_past_the_leaves_compared_is_compared_by_its_first() {
        // A tag and a constructor of 5000 words: the kernel lists the first
        // 4096 of them, and the backend's side as many.
        let mut b = Builder::new();
        let ctor = |name: &str, fields: Vec<Ty>| CtorDef {
            name: name.to_string(),
            fields,
            memory: None,
        };
        let long = b
            .variant(
                "long",
                vec![ctor("none", vec![]), ctor("some", vec![Ty::I64; 5000])],
            )
            .unwrap_or_else(|why| panic!("{why:?}"));
        let program = b.finish().unwrap_or_else(|why| panic!("{why:?}"));
        let layouts =
            Layouts::new(&program, Target::X8664Linux).unwrap_or_else(|why| panic!("{why}"));
        let none = Laid::Record(Vec::new(), numbers(0, 1));
        let word = scalar(Scalar::Number(false), 8);
        let words = Laid::Array(Box::new(word), BigUint::from(5000u32));
        let some = Laid::Record(vec![at(0, words)], numbers(40000, 8));
        let tagged = |size: u32| Laid::Tagged {
            ctors: vec![none.clone(), some.clone()],
            tag: 1,
            start: BigUint::from(8u32),
            numbers: numbers(size, 8),
        };
        let lay = Lay::Leaf(Ty::Variant(long));
        assert!(agree(&tagged(40008), &lay, &program, &layouts));
        assert!(!agree(&tagged(40016), &lay, &program, &layouts));
    }

    /// Whether the core's layout of a type and the kernel's are one.
    fn same(core: &lus_core::layout::Laid, kernel: &Laid) -> bool {
        use lus_core::layout::{Laid as C, Scalar as Of};
        let records = |core: &[C], kernel: &[Laid]| {
            core.len() == kernel.len() && core.iter().zip(kernel).all(|(c, k)| same(c, k))
        };
        let numbers =
            |size: &BigUint, align: &BigUint, of: &Layout| *size == of.size && *align == of.align;
        match (core, kernel) {
            (C::Scalar(kind, bytes), Laid::Scalar(other, of)) => {
                let kinds = matches!(
                    (kind, other),
                    (Of::Byte, Scalar::Byte)
                        | (Of::Address, Scalar::Address)
                        | (Of::Handle, Scalar::Handle)
                        | (Of::Code, Scalar::Code)
                ) || matches!((kind, other), (Of::Number(a), Scalar::Number(b)) if a == b);
                let bytes = BigUint::from(*bytes);
                kinds && numbers(&bytes, &core.align(), of)
            }
            (
                C::Bounded(bytes, lo, hi),
                Laid::Bounded {
                    scalar,
                    lo: low,
                    hi: high,
                },
            ) => lo == low && hi == high && same(&C::Scalar(Of::Number(false), *bytes), scalar),
            (C::Array(element, count), Laid::Array(other, number)) => {
                count == number && same(element, other)
            }
            (C::Unaligned(inner), Laid::Unaligned(other)) => same(inner, other),
            (C::Record(fields, size, align), Laid::Record(others, of)) => {
                numbers(size, align, of)
                    && fields.len() == others.len()
                    && fields.iter().zip(others).all(|pair| match pair {
                        (None, None) => true,
                        (Some((at, field)), Some((other_at, other))) => {
                            at == other_at && same(field, other)
                        }
                        _ => false,
                    })
            }
            (
                C::Tagged(ctors, tag, start, size, align),
                Laid::Tagged {
                    ctors: others,
                    tag: other_tag,
                    start: other_start,
                    numbers: of,
                },
            ) => {
                tag == other_tag
                    && start == other_start
                    && numbers(size, align, of)
                    && records(ctors, others)
            }
            (C::Untagged(ctors, size, align), Laid::Untagged(others, of)) => {
                numbers(size, align, of) && records(ctors, others)
            }
            (
                C::Niche(ctors, held, free, size, align),
                Laid::Niche {
                    ctors: others,
                    held: other_held,
                    at,
                    width,
                    low,
                    numbers: of,
                },
            ) => {
                held == other_held
                    && free.at == *at
                    && free.width == *width
                    && free.lo == *low
                    && numbers(size, align, of)
                    && records(ctors, others)
            }
            _ => false,
        }
    }

    /// The closed types of the library and of the examples: every former of
    /// no parameter and no index, and every definition whose type is a sort
    /// and that takes nothing. The library is elaborated on the stack a run
    /// has, as the command elaborates it.
    #[test]
    fn both_checkers_lay_out_every_closed_type_of_the_library_alike() {
        lus_testkit::with_big_stack(lay_out_every_closed_type_alike);
    }

    fn lay_out_every_closed_type_alike() {
        use lus_core::class::Locals;
        use lus_core::eval::eval;
        use lus_core::value::Env;
        use lus_term::ids::{GlobalId, Origin, TypeConId};
        use lus_term::signature::GlobalKind;
        use lus_term::term::Term;

        let root = |name: &str| {
            std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
                .join("../../..")
                .join(name)
                .to_string_lossy()
                .into_owned()
        };
        let (std, examples) = (root("std"), root("examples"));
        let session = crate::session_of(
            &[
                ("std".to_string(), std.clone()),
                ("examples".to_string(), examples.clone()),
            ],
            &[std, examples],
            crate::build::default_target(),
        );
        let mut run = lus_elab::elaborate(&session);
        let info = run.check_info().clone();
        let (cx, _) = run.ctx_mut().core_mut();
        let mut types: Vec<TermId> = Vec::new();
        let formers = cx.signature().type_con_count();
        for index in 0..formers {
            let id = TypeConId::new(index);
            let Some(decl) = cx.signature().type_con(id) else {
                continue;
            };
            let store = cx.store();
            if store.telescope_len(decl.own_params) == 0
                && store.telescope_len(decl.own_indices) == 0
            {
                types.push(cx.store_mut().add(Term::own_type_con(id), Origin::CHECKER));
            }
        }
        for index in 0..cx.signature().global_count() {
            let id = GlobalId::new(index);
            let Some(decl) = cx.signature().global(id) else {
                continue;
            };
            if decl.kind != GlobalKind::Def || decl.lacks_body() {
                continue;
            }
            if matches!(cx.store().term(decl.ty), Some(Term::Sort(..))) {
                types.push(cx.store_mut().add(Term::own_global(id), Origin::CHECKER));
            }
        }
        let kernel = lus_kernel::layouts(cx.store(), cx.signature(), &info, &types);
        let mut compared = 0;
        for (term, kernel) in types.iter().zip(kernel) {
            let value = eval(cx, &Env::empty(), *term).unwrap_or_else(|why| panic!("{why:?}"));
            let core = lus_core::layout::laid(cx, Locals::closed(), &value)
                .unwrap_or_else(|why| panic!("{why:?}"));
            match (&core, &kernel) {
                (Some(core), Some(kernel)) => {
                    assert!(same(core, kernel), "{core:?}\n{kernel:?}");
                    compared += 1;
                }
                (None, None) => {}
                _ => panic!("one checker lays it out and the other does not: {core:?} {kernel:?}"),
            }
        }
        assert!(compared >= 40, "only {compared} types were compared");
    }
}
