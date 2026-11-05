//! The type of a cut is a tuple type that typing computes (`lang.md` 2.10):
//! no term of the store writes its binders. A tuple and a path into a local
//! read the binders of their tuple type from terms, so they meet the cut's
//! type only as a binding declares it. These programs take the pieces of a
//! cut apart, rebuild them as a tuple and reach them by paths, and ask the
//! kernel.

use crate::forms;
use forms::{E, Fm, block, cut, field, mend, of, plain, tuple, tuple_ty, v, whole};
use lus_core::ids::{GlobalId, TermId};
use lus_core::term::Written;
use lus_core::testing::{Arm, Scope};
use lus_kernel::Why;

/// What the `match` takes apart.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Taken {
    /// A local bound to the cut, of the tuple type it declares.
    Bound,
    /// The cut itself, of the tuple type typing computes for it.
    Cut,
}

/// `match scrutinee { (names) => body }` of the type `motive`, with the
/// hypothesis of its branch, `Equal(ty, scrutinee, ty{names})` (`lang.md`
/// 2.6). `scope` holds the names the terms read.
fn taken_apart(
    fm: &mut Fm,
    scope: &mut Scope,
    (scrutinee, ty, motive): (&E, &E, &E),
    names: &[&str],
    body: &E,
) -> TermId {
    let depth = scope.len();
    let scrutinee_term = fm.term(scope, scrutinee);
    scope.push("#scrutinee");
    let motive = fm.term(scope, motive);
    scope.truncate(depth);
    scope.push_all(names);
    let rebuilt = tuple(
        ty.clone(),
        &names.iter().map(|name| v(name)).collect::<Vec<_>>(),
    );
    let fact = fm.eq(ty.clone(), scrutinee.clone(), rebuilt);
    let fact = fm.term(scope, &fact);
    scope.push("#same");
    let body = fm.term(scope, body);
    scope.truncate(depth);
    let arm = Arm {
        ctor: None,
        names,
        body,
    };
    let matched =
        fm.c.b
            .match_full(scrutinee_term, None, "#scrutinee", motive, &[arm], None);
    let same = fm.c.b.erased("#same", fact);
    fm.c.b.with_hypotheses(matched, 0, &[same])
}

/// ```text
/// point = function (p: Pointer(Point), old: ghost Point, access: Access(p, .Initialized(old)))
///     -> Access(p, .Initialized(old)) {
///     c: T = cut(access);              // with `Taken::Bound`
///     match <c or cut(access)> { (x, y, s) =>
///         t: T = T{x, y, s};
///         mend(.Initialized(old), t.2, t.0, t.1)
///     }
/// };
/// ```
/// `T` is `(x: Access(p.x, .Initialized(old.x)), y: Access(p.y, .Initialized(old.y)),
/// shell: Shell(p, .Initialized(old)))`, the type of the cut.
fn rebuilt(taken: Taken) -> (Fm, GlobalId) {
    let mut fm = Fm::new();
    let u = fm.u64();
    let ty = E::Con(fm.point);
    let old = fm.init(ty.clone(), v("old"));
    let piece = |fm: &Fm, number: u32| {
        let value = fm.init(u.clone(), of("old", number));
        fm.access(u.clone(), field(v("p"), number), value, whole())
    };
    let pieces = tuple_ty(&[
        ("#x", piece(&fm, 0)),
        ("#y", piece(&fm, 1)),
        (
            "#shell",
            fm.shell(ty.clone(), v("p"), old.clone(), whole(), &[]),
        ),
    ]);
    let result = fm.access(ty.clone(), v("p"), old.clone(), whole());
    let params = [
        plain("p", fm.ref_of(ty.clone())),
        ("old", Written::Ghost, ty.clone()),
        plain("access", result.clone()),
    ];
    let names = ["x", "y", "s"];
    let inner = block(
        &[(
            "t",
            pieces.clone(),
            tuple(pieces.clone(), &[v("x"), v("y"), v("s")]),
        )],
        mend(old, of("t", 2), &[of("t", 0), of("t", 1)]),
    );
    let mut scope = Scope::new();
    scope.push_all(&["p", "old", "access"]);
    let body = match taken {
        Taken::Bound => {
            scope.push("c");
            let parts = (&v("c"), &pieces, &result);
            let matched = taken_apart(&mut fm, &mut scope, parts, &names, &inner);
            E::Let(
                "c".to_string(),
                Box::new(pieces.clone()),
                Box::new(cut(v("access"))),
                Box::new(E::Closed(matched)),
            )
        }
        Taken::Cut => {
            let parts = (&cut(v("access")), &pieces, &result);
            E::Closed(taken_apart(&mut fm, &mut scope, parts, &names, &inner))
        }
    };
    let id = fm.acting("point", &params, result, body);
    (fm, id)
}

#[test]
fn the_pieces_of_a_cut_bound_by_its_type_are_rebuilt_and_reached_by_paths() {
    // The tuple and the paths of `t` read the binders of the type the
    // bindings declare.
    rebuilt(Taken::Bound).0.accepted();
}

#[test]
fn a_match_on_a_cut_cannot_state_that_the_cut_is_its_fields() {
    // The hypothesis names the scrutinee, and a cut takes a token, so it
    // stands in code only, never in a type (rule 6 of `lang.md` 1.3). Each
    // cut evaluated is a new value besides, so no other term is the one
    // taken apart. The body, where the pieces are rebuilt, is never reached.
    let (fm, id) = rebuilt(Taken::Cut);
    fm.refused_for(id, Why::Action);
}
