//! `const` and keys elaborated against the real library (`lang.md` 2.15):
//! an instance given to a key by name, and calls through its fields.

use lus_diag::diagnostic::Diagnostic;
use lus_elab::files::{DiskFiles, Files, ReadError};
use lus_elab::{collect, dump, load, passes, top};

/// The disk with one file that is not on it, so that the silent
/// `import prelude` finds `std/prelude.lus` and nothing of `std/` is
/// written to.
struct WithSource {
    path: String,
    text: String,
}

impl Files for WithSource {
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
        let mut found = DiskFiles.list(dir)?;
        if let Some(name) = self.path.strip_prefix(&format!("{dir}/")) {
            found.push(name.to_string());
            found.sort();
        }
        Some(found)
    }
}

/// The errors of one source elaborated against the real library, with the
/// passes over the core, that stand in that source. The library reports
/// what it reports; a test reads its own.
fn own_errors(text: &str) -> Vec<String> {
    own(text).0
}

/// The same, with the core of that source as a dump writes it.
fn own(text: &str) -> (Vec<String>, String) {
    lus_testkit::with_big_stack(|| {
        let root = lus_testkit::repo_root();
        let library = root.join("std").to_string_lossy().to_string();
        let path = format!("{library}/a_const_of_a_test.lus");
        let files = WithSource {
            path: path.clone(),
            text: text.to_string(),
        };
        let mut session = load(&files, &[("std".to_string(), library)], &[path]);
        collect(&mut session);
        let mut diagnostics: Vec<Diagnostic> = session.diagnostics().to_vec();
        let mut elaboration = top::elaborate(&session);
        diagnostics.extend(elaboration.diagnostics().iter().cloned());
        diagnostics.extend(passes::run(&mut elaboration));
        let module = session.modules().iter().find(|module| {
            session
                .path_of(module.id)
                .ends_with("a_const_of_a_test.lus")
        });
        let file = module.map(|module| module.file);
        let dump = match module.map(|module| module.id) {
            Some(module) => dump::print_module(&mut elaboration, module),
            None => String::new(),
        };
        let errors = diagnostics
            .iter()
            .filter(|diagnostic| Some(diagnostic.loc.file) == file)
            .map(|diagnostic| format!("{}: {}", diagnostic.code, diagnostic.message))
            .collect();
        (errors, dump)
    })
}

/// One step of a binary search over any order, as `binary_search` takes it:
/// the order is a key, and the step reads it through `eq` and `lt`.
const PROBE: &str = "ord = std.ord;
Ord = std.ord.Ord;

pub probe = function (
    T: * Type,
    at: function (i: u64) -> T,
    lower: u64,
    upper: u64,
    key: T,
    ord: const Ord(T),
) -> Option(u64) {
    .Yes = lower < upper else {
        .No { .None }
    };
    mid = lower + { upper - lower } / 2;
    found = at(i = mid);
    match ord.eq(a = found, b = key) {
        .Yes { .Some(value = mid) }
        .No {
            match ord.lt(a = key, b = found) {
                .Yes { .Some(value = lower) }
                .No { .Some(value = mid + 1) }
            }
        }
    }
};

pub run = function (at: function (i: u64) -> u64, count: u64) -> Option(u64) {
    probe(at, lower = 0, upper = count, key = 5, ord = ord.of_u64)
};
";

#[test]
fn a_search_step_with_the_order_of_u64_as_its_key_elaborates() {
    assert_eq!(own_errors(PROBE), Vec::<String>::new());
}

#[test]
#[ignore = "waits for an operator in the body of a lambda given to a key: the checker answers LUS2016, and the block of a lambda has statements to put it in front of (lang.md 2.12, 2.15)"]
fn a_key_given_a_runtime_order_names_the_instance_in_scope() {
    let text = format!(
        "{PROBE}\npub given = function (at: function (i: u64) -> u64, \
         same: function (a: u64, b: u64) -> Dec(Eq(a, b))) -> Option(u64) {{\n    \
         probe(at, lower = 0, upper = 9, key = 5, ord = .Ord(\n        lt = function (a, b) {{ a < b }},\n        eq = same,\n    ))\n}};\n"
    );
    let errors = own_errors(&text);
    assert!(
        errors
            .iter()
            .any(|error| error.starts_with("LUS2030") && error.contains("`ord = ord.of_u64`")),
        "{errors:?}"
    );
}

// ---- `const` before a type (lang.md 2.15) -----------------------------------

/// A function with a key, a call that gives it a constant and a call that
/// gives it a variable of the program, with the type of the key written as
/// the caller says.
fn scan_with(key: &str) -> String {
    format!(
        "pub scan = function (input: u64, n: {key}) -> u64 {{ input }};
pub good = function (x: u64) -> u64 {{ scan(input = x, n = 8) }};
pub bad = function (x: u64) -> u64 {{ scan(input = x, n = x) }};
"
    )
}

#[test]
fn const_before_the_type_of_a_parameter_makes_it_a_key() {
    let (errors, dump) = own(&scan_with("const u64"));
    // A key is given a constant: `good` passes and `bad` does not.
    assert_eq!(
        errors,
        vec!["LUS2030: `n` is a key: give it a constant; it mentions `x`, which runs"]
    );
    assert!(
        dump.contains("scan : function (input: u64, n: const u64) -> u64"),
        "{dump}"
    );
}

#[test]
fn a_key_and_a_plain_binder_are_two_types_and_the_error_prints_const() {
    let errors = own_errors(
        "pub plain = function (n: u64) -> u64 { n };
pub keyed = function (n: const u64) -> u64 { n };
pub one: function (n: const u64) -> u64 = plain;
pub two: function (n: u64) -> u64 = keyed;
",
    );
    assert_eq!(
        errors,
        vec![
            "LUS2001: expected `function (n: const u64) -> u64`, \
             found `function (n: u64) -> u64`",
            "LUS2001: expected `function (n: u64) -> u64`, \
             found `function (n: const u64) -> u64`",
        ]
    );
}

#[test]
fn const_type_is_type() {
    let (errors, dump) = own("pub same = function (T: const Type, x: T) -> T { x };
pub many = function (T: * const Type, x: T) -> T { x };
pub Kind: const Type = Type;
pub user = function (x: u64) -> u64 { same(x) };
");
    assert_eq!(errors, Vec::<String>::new());
    // The binder is written as `T: Type` is: a key without the word.
    assert!(
        dump.contains("same : function (T: Type, x: T) -> T"),
        "{dump}"
    );
    assert!(
        dump.contains("many : function (T: * Type, x: T) -> T"),
        "{dump}"
    );
}

#[test]
fn a_binding_of_type_const_takes_a_computed_value() {
    let (errors, dump) = own("pub pick = function (n: u64) -> u64 { n };
pub run = function () -> u64 {
    x: const u64 = const pick(n = 3);
    x
};
");
    assert_eq!(errors, Vec::<String>::new());
    // The binding has the type `u64`, and its value is what the checker
    // computed.
    assert!(dump.contains("x: * u64 = const pick(3)"), "{dump}");
    // A value form is computed as it is written, and a variable of the
    // program is not.
    assert_eq!(
        own_errors("pub run = function () -> u64 { x: const u64 = 4; x };\n"),
        Vec::<String>::new()
    );
    let errors = own_errors("pub run = function (y: u64) -> u64 { x: const u64 = y; x };\n");
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(errors[0].starts_with("LUS9001"), "{errors:?}");
}

#[test]
fn const_inside_a_larger_type_is_an_error_that_prints_const() {
    let text = "pub bad = function (xs: List(const u64)) -> u64 { 0 };\n";
    assert_eq!(
        own_errors(text),
        vec![
            "LUS2018: `const T` stands at the head of the type of a binder or of a result, \
             never inside a larger type"
        ]
    );
}

// ---- the operations of `machine.lus` under `const` (`lang.md` 2.11, 2.15) ----

#[test]
fn const_computes_an_exact_operation_on_closed_operands() {
    // Each `.Refl` holds only when the constant is the literal it names.
    let text = "\
pub unsigned = function (x: u64) -> u64 {
    y: u64 = 7;
    sum = const { y + 4 };
    mixed = const { { { y * 6 } / 4 % 4 } ^ { { y << 3 } >> 1 ^ 5 } };
    one: 0 Eq(sum, 11, T = u64) = .Refl;
    two: 0 Eq(mixed, 27, T = u64) = .Refl;
    sum ^ x
};

pub signed = function (x: i8) -> i8 {
    y: i8 = -7;
    sum = const { y + 2 };
    shifted = const { y >> 1 };
    one: 0 Eq(sum, -5, T = i8) = .Refl;
    two: 0 Eq(shifted, -4, T = i8) = .Refl;
    sum ^ x
};
";
    assert_eq!(own_errors(text), Vec::<String>::new());
}

#[test]
fn const_divides_on_a_signed_type_as_the_machine_does() {
    // The quotient is rounded towards zero, and the remainder has the sign
    // of the dividend (`lang.md` 2.12).
    let text = "\
pub signed = function (x: i8) -> i8 {
    y: i8 = -7;
    quotient = const { y / 2 };
    remainder = const { y % 2 };
    one: 0 Eq(quotient, -3, T = i8) = .Refl;
    two: 0 Eq(remainder, -1, T = i8) = .Refl;
    quotient ^ x
};
";
    assert_eq!(own_errors(text), Vec::<String>::new());
}

#[test]
fn const_of_an_exact_operation_that_owes_what_fails_says_what() {
    let text = "\
pub big = function () -> u8 { 250 };
pub none = function () -> u8 { 0 };
pub wide = function () -> u8 { 9 };

pub sum = function (x: u8) -> u8 { d = const { big() + 10 }; d ^ x };
pub quotient = function (x: u8) -> u8 { d = const { 7 / none() }; d ^ x };
pub shifted = function (x: u8) -> u8 { d = const { 7 << wide() }; d ^ x };
";
    assert_eq!(
        own_errors(text),
        vec![
            "LUS2029: this `const` is stuck at `add_exact`, whose result does not fit the type \
             of its operands"
                .to_string(),
            "LUS2029: this `const` is stuck at `div_exact`, whose divisor is zero, or whose \
             quotient does not fit the type of its operands"
                .to_string(),
            "LUS2029: this `const` is stuck at `shl`, whose count is not below the width"
                .to_string(),
        ]
    );
}

#[test]
fn const_computes_a_comparison_to_one_side_of_its_dec() {
    let text = "\
pub three: u64 = 3;
pub less = const { three < 4 };
pub more = const { lt(a = 5, b = 4, sign = .Signed, width = .W8) };
pub same = const { eq(a = 3, b = 3, sign = .Unsigned, width = .W64) };
pub differ = const { eq(a = 3, b = 4, sign = .Unsigned, width = .W64) };

pub sides = function (x: u64) -> u64 {
    match less {
        .Yes {
            match more {
                .Yes { x }
                .No {
                    match same {
                        .Yes { match differ { .Yes { x } .No { 1 } } }
                        .No { x }
                    }
                }
            }
        }
        .No { x }
    }
};
";
    assert_eq!(own_errors(text), Vec::<String>::new());
}

#[test]
fn const_computes_a_wrapping_form_modulo_the_width() {
    let text = "\
pub unsigned = function (x: u8) -> u8 {
    y: u8 = 250;
    sum = const { add_wrap(a = y, b = 10).sum };
    one: 0 Eq(sum, 4, T = u8) = .Refl;
    sum ^ x
};

pub signed = function (x: i8) -> i8 {
    y: i8 = -128;
    diff = const { sub_wrap(a = y, b = 1).diff };
    product = const { mul_wrap(a = y, b = 3).product };
    one: 0 Eq(diff, 127, T = i8) = .Refl;
    two: 0 Eq(product, -128, T = i8) = .Refl;
    diff ^ x
};
";
    assert_eq!(own_errors(text), Vec::<String>::new());
}

#[test]
fn const_computes_a_checked_form_to_one_side_of_its_result() {
    let text = "\
pub checked = function (x: u64) -> u64 {
    y: u8 = 250;
    fits = const { add_checked(a = y, b = 5) };
    misses = const { add_checked(a = y, b = 6) };
    by_zero = const { div_checked(a = y, b = 0) };
    match fits {
        .Ok {
            match misses {
                .Ok { x }
                .Error { match by_zero { .Ok { x } .Error { 1 } } }
            }
        }
        .Error { x }
    }
};
";
    let (errors, dump) = own(text);
    assert_eq!(errors, Vec::<String>::new());
    // The side each took is in the hypothesis of the branches of its `match`.
    assert!(dump.contains("(255, Refl(Nat, 255))"), "{dump}");
    assert!(
        dump.contains("Error((sum: Integer(Unsigned, W8), same: Is(Unsigned, W8, Add, sum, 250, 6)), Misses(Unsigned, W8, Add, 250, 6), _)"),
        "{dump}"
    );
    assert!(
        dump.contains("DivisionMisses(Unsigned, W8, 250, 0), _)"),
        "{dump}"
    );
}

#[test]
fn const_computes_a_conversion_of_a_literal() {
    let text = "\
pub conversions = function (x: i8) -> i8 {
    y: u64 = 250;
    low: u8 = 7;
    wrapped: i8 = const { convert_wrap(x = y, sign = .Signed, width = .W8).to };
    kept: i8 = const { convert(x = low, sign = .Signed, width = .W8).to };
    one: 0 Eq(wrapped, -6, T = i8) = .Refl;
    two: 0 Eq(kept, 7, T = i8) = .Refl;
    wrapped ^ x
};

pub checked = function (x: u64) -> u64 {
    y: u64 = 250;
    narrow: Option((to: i8, same: Eq(int(to), int(y)))) =
        const { convert_checked(x = y, sign = .Signed, width = .W8) };
    wide: Option((to: i16, same: Eq(int(to), int(y)))) =
        const { convert_checked(x = y, sign = .Signed, width = .W16) };
    match narrow {
        .Some { x }
        .None { match wide { .Some { 1 } .None { x } } }
    }
};

pub lost = function (x: u8) -> u8 {
    d: u8 = const { convert(x = 300, from_sign = .Unsigned, from_width = .W64).to };
    d ^ x
};
";
    assert_eq!(
        own_errors(text),
        vec![
            "LUS2029: this `const` is stuck at `convert`, whose value does not fit the type it \
             is converted to"
                .to_string()
        ]
    );
}

#[test]
fn an_operation_in_a_branch_of_a_match_checks() {
    // What `/` and `%` owe is a `Not`, a function type, decided under its
    // own parameter in a branch that defined a name (`lang.md` 2.6, 2.12).
    let text = "\
pub quotient = function (o: Dec(Unit), v: u64) -> u64 {
    match o { .Yes { v / 2 } .No { 0 } }
};

pub remainder = function (o: Dec(Unit), v: u64) -> u64 {
    match o { .Yes { v % 2 } .No { 0 } }
};

pub wrapped = function (o: Dec(Unit), v: u64) -> u64 {
    match o { .Yes { add_wrap(a = v, b = 2).sum } .No { 0 } }
};

pub held = function (o: Option(u64)) -> u64 {
    match o { .Some(value) { sub_wrap(a = value, b = 2).diff } .None { 0 } }
};
";
    assert_eq!(own_errors(text), Vec::<String>::new());
}

#[test]
fn a_const_in_a_branch_beside_a_value_used_once_is_stuck_at_the_name_of_the_pattern() {
    // The operation is a call whose type is read inside the branch, where
    // `value` is defined, with `fd`, of class `1`, in scope (`lang.md` 2.6,
    // 2.15, and rule 6 of 1.3).
    let text = "\
pub Fd = 1 type { Fd(raw: u64) };

pub held = function (fd: Fd, o: Option(u64)) -> (fd: Fd, n: u64) {
    n = match o {
        .Some(value) { const div_exact(a = value, b = 2).quotient }
        .None { 0 }
    };
    (fd, n)
};

pub plain = function (fd: Fd, o: Option(u64)) -> (fd: Fd, n: u64) {
    n = match o {
        .Some(value) { value / 2 }
        .None { 0 }
    };
    (fd, n)
};
";
    assert_eq!(
        own_errors(text),
        vec!["LUS2029: this `const` is stuck at `value`, a name a pattern binds".to_string()]
    );
}
