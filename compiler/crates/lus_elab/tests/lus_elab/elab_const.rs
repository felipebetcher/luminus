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
    T: free Type,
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
pub many = function (T: free const Type, x: T) -> T { x };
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
        dump.contains("many : function (T: free Type, x: T) -> T"),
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
    assert!(dump.contains("x: free u64 = const pick(3)"), "{dump}");
    // A value form is computed as it is written, and a variable of the
    // program is not.
    assert_eq!(
        own_errors("pub run = function () -> u64 { x: const u64 = 4; x };\n"),
        Vec::<String>::new()
    );
    assert_eq!(
        own_errors("pub run = function (y: u64) -> u64 { x: const u64 = y; x };\n"),
        vec!["LUS2030: `x` is a constant: give it a closed value; it mentions `y`, which runs"]
    );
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
    mixed = const { xor(a = { y * 6 } / 4 % 4, b = xor(a = shift_right(a = shift_left(a = y, b = 3).result, b = 1).result, b = 5).result).result };
    one: Eq(sum, 11, T = u64) = .Refl;
    two: Eq(mixed, 27, T = u64) = .Refl;
    xor(a = sum, b = x).result
};

pub signed = function (x: i8) -> i8 {
    y: i8 = -7;
    sum = const { y + 2 };
    shifted = const { shift_right(a = y, b = 1).result };
    one: Eq(sum, -5, T = i8) = .Refl;
    two: Eq(shifted, -4, T = i8) = .Refl;
    xor(a = sum, b = x).result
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
    one: Eq(quotient, -3, T = i8) = .Refl;
    two: Eq(remainder, -1, T = i8) = .Refl;
    xor(a = quotient, b = x).result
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

pub sum = function (x: u8) -> u8 { d = const { big() + 10 }; xor(a = d, b = x).result };
pub quotient = function (x: u8) -> u8 { d = const { 7 / none() }; xor(a = d, b = x).result };
pub shifted = function (x: u8) -> u8 { d = const { shift_left(a = 7, b = wide()).result }; xor(a = d, b = x).result };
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
            "LUS2029: this `const` is stuck at `shift_left`, whose count is not below the width"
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
    one: Eq(sum, 4, T = u8) = .Refl;
    xor(a = sum, b = x).result
};

pub signed = function (x: i8) -> i8 {
    y: i8 = -128;
    diff = const { sub_wrap(a = y, b = 1).diff };
    product = const { mul_wrap(a = y, b = 3).product };
    one: Eq(diff, 127, T = i8) = .Refl;
    two: Eq(product, -128, T = i8) = .Refl;
    xor(a = diff, b = x).result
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
pub sides = const { checked(x = 7) };
";
    // `checked` gives 1 only where `fits` is `.Ok`, `misses` is `.Error`
    // and `by_zero` is `.Error`: the proof that `sides` is 1 holds by
    // computation exactly when each took that side.
    assert_eq!(
        own_errors(&format!("{text}pub took: Eq(sides, 1) = .Refl;\n")),
        Vec::<String>::new()
    );
    assert_eq!(
        own_errors(&format!("{text}pub took: Eq(sides, 7) = .Refl;\n")),
        vec!["LUS2001: expected `Eq(sides, 7)`, found `Eq(sides, sides)`".to_string()]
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
    one: Eq(wrapped, -6, T = i8) = .Refl;
    two: Eq(kept, 7, T = i8) = .Refl;
    xor(a = wrapped, b = x).result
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
    xor(a = d, b = x).result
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
    // `value` is defined, with `fd`, of class `linear`, in scope (`lang.md` 2.6,
    // 2.15, and rule 6 of 1.3).
    let text = "\
pub Fd = linear type { Fd(raw: u64) };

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

// ---- constants of a block, keys and operators (`lang.md` 2.12, 2.15) ---------

#[test]
fn a_local_constant_of_an_array_is_its_literal() {
    let (errors, dump) =
        own("pub f = function (x: u32) -> u32 { t: const Array(u32, 3) = [4, 5, 6]; x };\n");
    assert_eq!(errors, Vec::<String>::new());
    // A constant has no cell: each mention is its value.
    assert!(
        dump.contains("t: free Array(u32, 3) = [4, 5, 6]; x;"),
        "{dump}"
    );
}

#[test]
fn a_constant_given_a_closed_call_is_computed_by_the_checker() {
    let (errors, dump) = own("pub ff = function (a: u64) -> u64 { a };
pub f = function () -> u64 { k: const u64 = ff(a = 3); k };
");
    assert_eq!(errors, Vec::<String>::new());
    assert!(dump.contains("k: free u64 = const ff(3)"), "{dump}");
    // An operator in it is bound inside what the checker computes.
    assert_eq!(
        own_errors(
            "pub f = function (x: u64) -> u64 { k: const u64 = 4000 + 96; xor(a = k, b = x).result };\n"
        ),
        Vec::<String>::new()
    );
}

#[test]
fn a_constant_that_mentions_a_variable_of_the_program_names_it() {
    assert_eq!(
        own_errors("pub f = function (y: u64) -> u64 { k: const u64 = y + 1; k };\n"),
        vec!["LUS2030: `k` is a constant: give it a closed value; it mentions `y`, which runs"]
    );
    let errors = own_errors(
        "(Event, Host, puts) = std.effects;
pub f = function (done: List(Event), host: Host(done)) -> (host: Host(append(_, done)), n: u64) { k: const u64 = puts(text = \"a\"); (n = k) };
",
    );
    assert!(
        errors.iter().any(|error| error.starts_with("LUS")),
        "{errors:?}"
    );
}

#[test]
fn an_operator_in_the_value_of_static_memory_is_computed() {
    let text = "memory = std.memory;
k: u64 = 4000;
pub a = memory.static(value = k + 96, T = u64);
pub b = memory.static(value = const { k + 96 }, T = u64);
";
    assert_eq!(own_errors(text), Vec::<String>::new());
}

#[test]
fn an_operator_in_the_argument_of_a_key_is_bound_inside_it() {
    let text = "k: u64 = 4000;
pub scan = function (input: u64, n: const u64) -> u64 { input };
pub plain = function (x: u64) -> u64 { scan(input = x, n = k + 1) };
pub computed = function (x: u64) -> u64 { scan(input = x, n = const { k + 1 }) };
pub runs = function (x: u64) -> u64 { scan(input = x, n = xor(a = x, b = 1).result) };
";
    assert_eq!(
        own_errors(text),
        vec!["LUS2030: `n` is a key: give it a constant; it mentions `x`, which runs"]
    );
}

#[test]
fn a_lambda_given_to_a_key_runs_and_binds_its_operators() {
    let text = "ord = std.ord;
pub larger = function (x: u64, y: u64) -> u64 {
    ord.max(a = x, b = y, ord = .Ord(lt = function (a, b) { a < b }, eq = function (a, b) { a == b }))
};
";
    assert_eq!(own_errors(text), Vec::<String>::new());
}

#[test]
fn two_literals_take_the_type_expected_of_their_operator() {
    let text = "pub limit: u64 = const { 4000 + 96 };
pub nested: u64 = const { 4000 + 96 * 2 };
pub f = function (x: u64) -> u64 { here: u64 = const { 4000 + 96 }; xor(a = here, b = x).result };
";
    assert_eq!(own_errors(text), Vec::<String>::new());
    // Without `const` the sum is a closed computation.
    let errors = own_errors("pub limit: u64 = 4000 + 96;\n");
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(errors[0].starts_with("LUS2028"), "{errors:?}");
    let errors = own_errors(
        "pub f = function (x: u64) -> u64 { l: u64 = 4000 + 96; xor(a = l, b = x).result };\n",
    );
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(errors[0].starts_with("LUS2028"), "{errors:?}");
}

#[test]
fn a_constant_is_written_on_a_path_the_checker_decides() {
    let text = "pub scan = function (input: u64, n: const u64) -> u64 { input };
pub f = function (x: u64) -> u64 {
    n: const u64 = 4;
    y = scan(input = x, n = n);
    mut n = n + n;
    z = scan(input = y, n = n);
    mut n = const { n * 2 };
    scan(input = z, n = n)
};
";
    assert_eq!(own_errors(text), Vec::<String>::new());
    let branch = "pub f = function (a: u64) -> u64 { k: const u64 = 7; match a == 1 { .Yes { mut k = 3; } .No { } }; k };\n";
    let errors = own_errors(branch);
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0].starts_with("LUS2034") && errors[0].contains("a branch of a `match`"),
        "{errors:?}"
    );
    let looped = "pub f = function (x: u64) -> u64 { n: const u64 = 4; loop (i: u64 = 0) { .Yes = i < 3 else { .No { i } }; mut n = 5; self(i = i + 1) } };\n";
    let errors = own_errors(looped);
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0].starts_with("LUS2034") && errors[0].contains("a loop that runs"),
        "{errors:?}"
    );
}

#[test]
fn a_write_to_what_no_write_reaches_has_its_code() {
    let errors =
        own_errors("pub f = function (items: List(u64), a: u64) -> u64 { mut items[0] = a; a };\n");
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(errors[0].starts_with("LUS2011"), "{errors:?}");
    assert_eq!(
        own_errors("limit: u64 = 4;\npub f = function (a: u64) -> u64 { mut limit = a; a };\n"),
        vec![
            "LUS2040: `limit` is a top-level definition, and nothing writes it: bind a local, \
             `limit_now = limit;`"
        ]
    );
}

#[test]
fn a_top_level_value_that_reaches_a_function_with_no_equation_is_stuck() {
    // Nothing runs at the top level, so the checker computes the value and
    // stops at the head it cannot compute (`lang.md` 2.2).
    let text = "pub extern plain: function (x: u64) -> u64;
pub top: u64 = plain(x = 1);
pub nested: u64 = { y: u64 = plain(x = 2); y };
";
    let errors = own_errors(text);
    assert_eq!(errors.len(), 2, "{errors:?}");
    for error in &errors {
        assert!(
            error.starts_with("LUS2029")
                && error.contains("stuck at `plain`, an extern with no equation"),
            "{errors:?}"
        );
    }
    // A function whose body calls it is a value form, and runs where it is
    // called.
    let text = "pub extern plain: function (x: u64) -> u64;
pub f = function (x: u64) -> u64 { plain(x) };
pub g: function (x: u64) -> u64 = f;
";
    assert_eq!(own_errors(text), Vec::<String>::new());
}

#[test]
fn a_literal_waits_for_the_type_the_rest_of_its_definition_fixes() {
    let clamp = "pub clamp = function (x: u64) -> u64 {\n    \
                 limit = const { 4000 + 96 };\n    \
                 match x < limit { .Yes { x } .No { limit } }\n};\n";
    assert_eq!(own_errors(clamp), Vec::<String>::new());
    let narrow = "pub narrow = function (x: u8) -> u8 {\n    \
                  limit = const { 4000 + 96 };\n    \
                  match x < limit { .Yes { x } .No { limit } }\n};\n";
    let errors = own_errors(narrow);
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0].starts_with("LUS2015") && errors[0].contains("`u8`"),
        "{errors:?}"
    );
    let unused = "pub unused = function (x: u64) -> u64 {\n    y = 5;\n    x\n};\n";
    let errors = own_errors(unused);
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(errors[0].starts_with("LUS2002"), "{errors:?}");
}

#[test]
fn an_array_constant_in_a_type_is_the_list_of_the_contents_of_its_cells() {
    // `table` in a type is `contents([1, 2, 3])`, and `rep` is
    // `[.Init(7); 4]` (`lang.md` 2.10 and 2.15).
    let text = "\
table: Array(u64, 3) = [1, 2, 3];
rep: Array(u64, 4) = [7; 4];
first: Eq(content_at(table, 0), .Init(1)) = _;
third: Eq(content_at(table, 2), .Init(3)) = _;
long: Eq(length(table), 3) = _;
some: Eq(content_at(rep, 3), .Init(7)) = _;
";
    assert_eq!(own_errors(text), Vec::<String>::new());
    let wrong = "\
table: Array(u64, 3) = [1, 2, 3];
first: Eq(content_at(table, 0), .Init(2)) = _;
";
    let errors = own_errors(wrong);
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(errors[0].starts_with("LUS3002"), "{errors:?}");
}

#[test]
fn an_erased_local_array_has_no_cell() {
    // A binding written `ghost` holds no value of the program, so it is no
    // local with an address (`lang.md` 2.10).
    let text = "\
pub probe = function (x: u64) -> u64 {
    items: ghost Array(u64, 8) = [0; 8];
    same: Eq(items, items) = .Refl;
    x
};
";
    assert_eq!(own_errors(text), Vec::<String>::new());
}

#[test]
fn a_function_the_checker_runs_reads_and_writes_through_the_address_of_an_element() {
    // `cells[2].ref` is `index`, whose address is the cell at 2 of the
    // array: a read and a write through it are a read and a write of that
    // element (`lang.md` 2.10 and 2.15).
    let text = "\
(Ref) = std.memory;
f = function () -> const u64 {
    cells: Array(u64, 4) = [1, 2, 3, 4];
    e = cells[2].ref;
    v = e.deref;
    v
};
k = f();
seen: Eq(k, 3) = .Refl;
g = function () -> const u64 {
    cells: Array(u64, 3) = [1, 2, 3];
    e = cells[1].ref;
    mut e.deref = 9;
    cells[0] + cells[1] + cells[2]
};
m = g();
written: Eq(m, 13) = .Refl;
";
    assert_eq!(own_errors(text), Vec::<String>::new());
}

#[test]
fn a_function_the_checker_runs_reads_and_writes_through_the_address_of_a_field() {
    // `pt.y.ref` is the cell of the field `y` inside the cell of `pt`
    // (`lang.md` 2.10): a write through it leaves the other field as it was.
    let text = "\
(Ref) = std.memory;
Point = type { Point(x: u64, y: u64) };
f = function () -> const u64 {
    pt: Point = .Point(x = 1, y = 2);
    q = pt.y.ref;
    v = q.deref;
    v
};
k = f();
seen: Eq(k, 2) = .Refl;
g = function () -> const u64 {
    pt: Point = .Point(x = 1, y = 2);
    q = pt.x.ref;
    mut q.deref = 5;
    .Point(x, y) = pt;
    x * 10 + y
};
m = g();
written: Eq(m, 52) = .Refl;
";
    assert_eq!(own_errors(text), Vec::<String>::new());
}

#[test]
fn a_function_the_checker_runs_reads_a_field_whose_type_names_another() {
    // The cell of `buf` holds the some-type of `cap` and `buf`, and a read
    // of it gives that (`lang.md` 2.10).
    let text = "\
(Ref) = std.memory;
Block = type { Block(cap: u64, buf: Ref(Array(u64, nat(cap)))) };
f = function () -> const u64 {
    cells: Array(u64, 2) = [5, 6];
    block: Block = .Block(cap = 2, buf = cells.ref);
    q = block.buf.ref;
    held = q.deref;
    block.cap
};
k = f();
seen: Eq(k, 2) = .Refl;
";
    assert_eq!(own_errors(text), Vec::<String>::new());
}

#[test]
fn a_read_past_what_a_cell_holds_is_refused() {
    // The checker refuses the read, as it refuses one of a cell that holds
    // nothing (`lang.md` 2.10).
    let text = "\
(Ref) = std.memory;
f = function () -> const u64 {
    cells: Array(u64, 4) = [1, 2, 3, 4];
    v = cells[4];
    v
};
k = f();
";
    let errors = own_errors(text);
    assert!(
        errors
            .first()
            .is_some_and(|error| error.starts_with("LUS4005")),
        "{errors:?}"
    );
    // Given an `inside` that does not hold, the run stops at `index`, whose
    // number does not meet what it owes, and gives no address past the end
    // (`lang.md` 2.15).
    let text = "\
memory = std.memory;
pub extern past: function (i: u64) -> Lt(nat(i), 4);
f = function () -> const u64 {
    cells: Array(u64, 4) = [1, 2, 3, 4];
    e = memory.index(at = cells.ref, i = 4, inside = past(4)).cell;
    5
};
k = f();
";
    let errors = own_errors(text);
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0].starts_with("LUS2029") && errors[0].contains("stuck at `index`"),
        "{errors:?}"
    );
}

#[test]
fn a_const_that_asks_the_number_of_an_address_of_the_checker_is_stuck_at_address() {
    // An address of the checker's memory has no number, and the symbol
    // that stands for it is no variable of the program (`lang.md` 2.15).
    let text = "\
memory = std.memory;
f = function () -> const u64 {
    x: u64 = 1;
    memory.address(at = x.ref)
};
k = f();
";
    let errors = own_errors(text);
    assert_eq!(errors.len(), 1, "{errors:?}");
    assert!(
        errors[0].starts_with("LUS2029")
            && errors[0].contains("stuck at `address`, an extern with no equation"),
        "{errors:?}"
    );
}

// ---- a key of array type read in a type (lang.md 2.10, 2.15) ---------------

/// A key of array type, read by the result type of its function.
const FIRST: &str = "\
pub first = function (indices: const Array(u32, 4))
    -> (x: u32, same: Eq(.Init(x), content_at(indices, 0))) {
    (x = indices[0])
};
";

#[test]
fn a_key_given_a_literal_is_the_list_of_its_full_cells_in_the_result() {
    // The result of the call names the key as a type names a literal: the
    // list of its full cells, and never the list of its values.
    let text = format!(
        "{FIRST}pub given = function () -> u32 {{\n    \
         (x) = first(indices = [7, 8, 9, 10]);\n    x\n}};\n"
    );
    let (errors, dump) = own(&text);
    assert_eq!(errors, Vec::<String>::new());
    assert!(
        dump.contains("content_at(u32, contents(u32, [7, 8, 9, 10]), 0)"),
        "{dump}"
    );
}

#[test]
fn a_constant_bound_to_a_literal_is_given_to_a_key() {
    // The key computes `k` to its literal, though the types read `k` as the
    // list of its full cells.
    let text = format!(
        "{FIRST}pub bound = function () -> u32 {{\n    \
         k: const Array(u32, 4) = [7, 8, 9, 10];\n    \
         (x) = first(indices = k);\n    x\n}};\n"
    );
    let (errors, dump) = own(&text);
    assert_eq!(errors, Vec::<String>::new());
    assert!(
        dump.contains("first(const k, [7, 8, 9, 10])") || dump.contains("[7, 8, 9, 10]"),
        "{dump}"
    );
}

/// Whether every cell holds a number below `bound`, which computes on a
/// list written out.
const BELOW: &str = "\
pub below = function (cells: List(Content(u32)), bound: Nat) -> Bool {
    match cells {
        .Nil { .Yes }
        .Cons(cell, rest) {
            match cell {
                .Uninit { .No }
                .Init(p) {
                    match sub(bound, nat(p)) {
                        .Zero { .No }
                        .Succ(_) { self(rest, bound) }
                    }
                }
            }
        }
    }
};
";

#[test]
fn a_proof_over_a_literal_given_to_an_array_is_decided_on_its_cells() {
    // The proof left out reads the array given before it as the list of
    // its full cells, for a key and for a binder that runs alike.
    for key in ["const ", ""] {
        let text = format!(
            "{BELOW}pub f = function (xs: {key}Array(u32, 2), inside: Eq(below(xs, 8), .Yes)) \
             -> u32 {{ xs[0] }};\npub use_it = function () -> u32 {{ f(xs = [1, 2]) }};\n"
        );
        assert_eq!(own_errors(&text), Vec::<String>::new(), "{key}");
    }
    // An index past the bound is refused by the same computation.
    let text = format!(
        "{BELOW}pub f = function (xs: const Array(u32, 2), inside: Eq(below(xs, 8), .Yes)) \
         -> u32 {{ xs[0] }};\npub use_it = function () -> u32 {{ f(xs = [1, 9]) }};\n"
    );
    assert!(!own_errors(&text).is_empty());
}

#[test]
fn a_constant_given_where_the_length_waits_for_a_default_is_its_value() {
    // The length of the array is known once the default of `lanes` is in,
    // so the cast of `k` waits for it, and `k` is a binding made after the
    // binders that cast stands under (`lang.md` 2.7, 3.4).
    let text = "\
pub count = function (lanes: Bool) -> Nat {
    match lanes {
        .Yes { 4 }
        .No { 2 }
    }
};
pub g = function (lanes: const Bool = .Yes, xs: const Array(u32, count(lanes))) -> u32 { 7 };
pub use_it = function () -> u32 {
    k: const Array(u32, 4) = [1, 2, 3, 4];
    g(xs = k)
};
";
    assert_eq!(own_errors(text), Vec::<String>::new());
}
