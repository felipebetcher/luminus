//! The error codes of `lang.md` section 8 and their titles.
//!
//! A code never changes and is never used again. The first digit is the phase:
//! 0 syntax, 1 names and modules, 2 types, 3 holes, 4 usage, 5 recursion,
//! 6 layout, 7 the kernel. The test at the end of this file reads the table of
//! `lang.md` and is how the reference and the compiler stay in sync.

use std::fmt;

/// The number of an error, printed as `LUS` and four digits.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Code(pub u16);

impl fmt::Display for Code {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(out, "LUS{:04}", self.0)
    }
}

/// Declares the constants and the table that `title` reads, so that the two
/// can never drift apart.
macro_rules! codes {
    ($($(#[$doc:meta])* $name:ident = $number:literal, $title:literal;)*) => {
        $($(#[$doc])* pub const $name: Code = Code($number);)*

        /// Every code that has a constant, with its title, in numeric order.
        const TABLE: &[(Code, &str)] = &[$(($name, $title)),*];
    };
}

codes! {
    /// A token the parser did not expect.
    SYNTAX_ERROR = 1, "syntax error";
    /// A character that no token can start with.
    CHARACTER_STARTS_NO_TOKEN = 2, "a character that starts no token";
    /// A string literal that its line ends before its closing quote.
    STRING_NOT_CLOSED = 3, "a string is not closed";
    /// A backslash in a string that names no escape.
    UNKNOWN_ESCAPE = 4, "an unknown escape in a string";
    /// A statement that this place does not take, such as `pub` in a block.
    STATEMENT_NOT_ALLOWED = 5, "a statement that is not allowed here";
    /// An `import` that comes after a definition.
    IMPORT_AFTER_DEFINITION = 6, "an import after a definition";
    /// Nesting that passes the depth the parser accepts.
    NESTING_TOO_DEEP = 7, "nesting is too deep";
    /// A binding that takes a name an `import` made a module.
    BINDING_TAKES_MODULE_NAME = 1001, "a binding takes the name of a module";
    /// An imported module that no root holds.
    MODULE_NOT_FOUND = 1002, "a module is not found";
    /// Modules that import each other around a cycle.
    IMPORT_CYCLE = 1003, "imports form a cycle";
    /// A name that is not in scope.
    UNKNOWN_NAME = 1004, "unknown name";
    /// A name of another module that is not `pub`.
    NAME_NOT_PUB = 1005, "a name is not pub";
    /// A forward declaration that no definition follows.
    FORWARD_DECLARATION_HAS_NO_DEFINITION = 1006, "a forward declaration has no definition";
    /// A name that two statements define.
    NAME_DEFINED_TWICE = 1007, "a name is defined twice";
    /// A module name where a value belongs.
    MODULE_USED_AS_VALUE = 1008, "a module is used as a value";
    /// A definition that is `pub` where its declaration is not, or the reverse.
    PUB_DISAGREES = 1009, "a definition and its forward declaration disagree on pub";
    /// A term whose type is not the one its place asks for.
    TYPE_MISMATCH = 2001, "type mismatch";
    /// A term whose type the elaborator could not work out.
    CANNOT_INFER = 2002, "cannot infer";
    /// A branch that an earlier branch already covers.
    UNREACHABLE_BRANCH = 2003, "unreachable branch";
    /// A constructor that more than one type in scope has.
    AMBIGUOUS_CONSTRUCTOR = 2004, "ambiguous constructor";
    /// A constructor whose indices no rule of the `match` can decide.
    CONSTRUCTOR_MAY_NOT_FIT = 2005, "cannot decide whether a constructor fits";
    /// Definitions whose universe levels need each other around a cycle.
    UNIVERSE_CYCLE = 2006, "universe levels form a cycle";
    /// A field path on a permission whose value is still stored whole.
    PATH_ON_STORED_PERMISSION = 2007, "a path on a permission whose stored value is not taken apart";
    /// A call with too few or too many positional arguments.
    WRONG_NUMBER_OF_ARGUMENTS = 2008, "wrong number of arguments";
    /// An argument by name that names no implicit parameter of the callee.
    NO_IMPLICIT_PARAMETER = 2009, "no implicit parameter of that name";
    /// A call of something whose type is not a function type.
    NOT_A_FUNCTION = 2010, "a value that is not a function is called";
    /// A path on a value whose type has no field of that name.
    NO_SUCH_FIELD = 2011, "a value has no such field";
    /// A block whose last statement is a binding and so has no value.
    BLOCK_ENDS_WITH_BINDING = 2012, "a block does not end with an expression";
    /// A `match` on a value of a declared type, or of no inductive type.
    MATCH_WITHOUT_CONSTRUCTORS = 2013, "a match on a value whose type has no constructors to look at";
    /// A constructor that fits the scrutinee and that no branch takes.
    CONSTRUCTOR_HAS_NO_BRANCH = 2014, "a constructor has no branch";
    /// A `u64` literal of `2^64` or more.
    U64_LITERAL_DOES_NOT_FIT = 2015, "a u64 literal does not fit";
    /// An operator in a type, or a `/` by something other than `2`.
    OPERATOR_CANNOT_BE_USED_HERE = 2016, "an operator cannot be used here";
    /// An arithmetic goal that section 3.1 could not close.
    ARITHMETIC_HOLE_FAILS = 3001, "an arithmetic hole fails";
    /// An equality goal that section 3.2 could not close.
    EQUALITY_HOLE_FAILS = 3002, "an equality hole fails";
    /// A type that carries a size where `NoSize` is asked for.
    NO_SIZE_FAILS = 3003, "`NoSize` fails";
    /// A recursion whose measure the checker could not find.
    CANNOT_INFER_MEASURE = 3004, "cannot infer the measure";
    /// A binding used more or fewer times than its mark allows.
    USAGE_DOES_NOT_MATCH = 4001, "usage of `name` does not match its binder";
    /// A runtime mention of a definition that only works erased, or of an
    /// axiom that is not free at runtime.
    ERASED_DEFINITION_USED_AT_RUNTIME = 4002, "an erased definition or an axiom is used at runtime";
    /// A `match` that runs on a value that is not there to look at.
    RUNTIME_MATCH_ON_ERASED_VALUE = 4003, "a runtime match on an erased value";
    /// A recursive call that no argument makes smaller.
    RECURSION_NOT_STRUCTURAL = 5001, "recursion is not structural";
    /// A use of the loop name that something runs after.
    LOOP_NAME_NOT_IN_TAIL_POSITION = 5002, "the loop name is not in tail position";
    /// A value from an `unbounded` loop in a place that is erased.
    MAY_NOT_END_IN_ERASED_POSITION = 5003, "something that may not end is in an erased position";
    /// A `type` with a field that holds the type itself to the left of an arrow.
    TYPE_NOT_STRICTLY_POSITIVE = 5004, "a type mentions itself where it is not strictly positive";
    /// An `axiom` whose type carries a value that has a size.
    AXIOM_HANDLES_A_VALUE_WITH_A_SIZE = 6001, "an axiom handles a value with a size";
    /// A binder that stays at runtime and whose type has no layout.
    RUNTIME_BINDER_HAS_NO_LAYOUT = 6002, "a runtime binder has no layout";
    /// A recursive call whose lambda type grows at every turn.
    RECURSIVE_CALL_NEEDS_A_NEW_LAMBDA_TYPE = 6003, "a recursive call needs a new lambda type at every turn";
    /// A definition whose call to itself asks for an instance that holds the
    /// one being built, so monomorphization would not end.
    DEFINITION_CALLS_ITSELF_AT_A_LARGER_TYPE = 6004, "a definition calls itself at a larger type";
    /// A `main` whose type is not `function (1 world: World) -> World`.
    MAIN_HAS_THE_WRONG_TYPE = 6005, "`main` has the wrong type";
    /// An `extern` symbol that two declarations, or two instances of one
    /// generic declaration, give different C types.
    EXTERN_SYMBOL_HAS_TWO_C_TYPES = 6006, "an `extern` symbol has two C types";
    /// A lambda with runtime captures, or a parameter of function type, put
    /// in a field, a result or a loop state, where only a code address fits.
    FUNCTION_VALUE_WITH_CAPTURES_STORED = 6007, "a function value with captures is stored or returned";
    /// A definition the checker accepted and the kernel, the second checker
    /// over the core, refused. It is a bug in the compiler.
    KERNEL_REFUSES_A_DEFINITION = 7001, "the kernel refuses a definition the checker accepted";
    /// Something of the language that this compiler does not check yet.
    NOT_BUILT_YET = 9001, "this compiler cannot check this yet";
    /// A term deeper than the checker goes.
    TERM_TOO_DEEP = 9002, "a term is too deep for the checker";
    /// The compiler found its own data wrong.
    INTERNAL_ERROR = 9003, "an error inside the compiler";
}

/// What the code is called: the "Error" column of `lang.md` section 8, word
/// for word. A code with no row gives `unknown error`.
pub fn title(code: Code) -> &'static str {
    match TABLE.binary_search_by_key(&code, |(found, _)| *found) {
        Ok(at) => TABLE.get(at).map_or("unknown error", |(_, title)| *title),
        Err(_) => "unknown error",
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

    /// The rows of the table of `lang.md` section 8, as code and title.
    fn rows_of_lang_md() -> Vec<(String, String)> {
        let path = lus_testkit::repo_root().join("docs/lang.md");
        let text = std::fs::read_to_string(&path)
            .unwrap_or_else(|error| panic!("cannot read {}: {error}", path.display()));
        let mut rows = Vec::new();
        let mut inside = false;
        for line in text.lines() {
            if line.starts_with("## ") {
                inside = line.starts_with("## 8.");
                continue;
            }
            if !inside {
                continue;
            }
            let cells: Vec<&str> = line.split('|').map(str::trim).collect();
            // A row is `| code | error | what it shows |`, so five cells with
            // an empty one at each end.
            if cells.len() != 5 {
                continue;
            }
            let (code, title) = (cells[1], cells[2]);
            if !code.starts_with("LUS") || code.len() != 7 {
                continue;
            }
            rows.push((code.to_string(), title.to_string()));
        }
        rows
    }

    /// `LUS0001` as the number 1.
    fn number_of(code: &str) -> Option<u16> {
        code.strip_prefix("LUS")?.parse().ok()
    }

    #[test]
    fn a_code_prints_as_lus_and_four_digits() {
        assert_eq!(SYNTAX_ERROR.to_string(), "LUS0001");
        assert_eq!(NESTING_TOO_DEEP.to_string(), "LUS0007");
        assert_eq!(MODULE_NOT_FOUND.to_string(), "LUS1002");
        assert_eq!(Code(6003).to_string(), "LUS6003");
        assert_eq!(MAIN_HAS_THE_WRONG_TYPE.to_string(), "LUS6005");
        assert_eq!(EXTERN_SYMBOL_HAS_TWO_C_TYPES.to_string(), "LUS6006");
        assert_eq!(FUNCTION_VALUE_WITH_CAPTURES_STORED.to_string(), "LUS6007");
        assert_eq!(KERNEL_REFUSES_A_DEFINITION.to_string(), "LUS7001");
    }

    #[test]
    fn a_title_comes_from_the_table() {
        assert_eq!(title(SYNTAX_ERROR), "syntax error");
        assert_eq!(title(NO_SIZE_FAILS), "`NoSize` fails");
        assert_eq!(
            title(DEFINITION_CALLS_ITSELF_AT_A_LARGER_TYPE),
            "a definition calls itself at a larger type"
        );
        assert_eq!(title(MAIN_HAS_THE_WRONG_TYPE), "`main` has the wrong type");
    }

    #[test]
    fn a_code_with_no_row_has_no_title() {
        assert_eq!(title(Code(9999)), "unknown error");
    }

    #[test]
    fn the_table_is_sorted_and_has_no_repeat() {
        let mut seen: Option<Code> = None;
        for (code, _) in TABLE {
            if let Some(before) = seen {
                assert!(before < *code, "{before} comes before {code}");
            }
            seen = Some(*code);
        }
        assert!(!TABLE.is_empty());
    }

    #[test]
    fn the_section_ten_table_is_read() {
        let rows = rows_of_lang_md();
        assert!(rows.len() > 20, "found {} rows", rows.len());
        assert_eq!(rows.first().map(|(code, _)| code.as_str()), Some("LUS0001"));
    }

    #[test]
    fn every_title_agrees_with_lang_md() {
        let mut ours = BTreeMap::new();
        for (code, title) in TABLE {
            ours.insert(*code, *title);
        }
        for (code, expected) in rows_of_lang_md() {
            let Some(number) = number_of(&code) else {
                panic!("{code} is not a code");
            };
            // Whoever adds a row to lang.md adds its constant here, in the same
            // commit, so a code can never exist in the reference alone.
            let Some(found) = ours.get(&Code(number)) else {
                panic!("{code} has a row in lang.md and no constant in codes.rs");
            };
            assert_eq!(
                *found, expected,
                "{code}: the constant says {found:?}, lang.md says {expected:?}"
            );
        }
    }

    #[test]
    fn every_constant_has_a_row_in_lang_md() {
        let rows: BTreeMap<u16, String> = rows_of_lang_md()
            .into_iter()
            .filter_map(|(code, title)| Some((number_of(&code)?, title)))
            .collect();
        for (code, _) in TABLE {
            assert!(
                rows.contains_key(&code.0),
                "{code} has a constant and no row in lang.md section 8"
            );
        }
    }
}
