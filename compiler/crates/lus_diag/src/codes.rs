//! The error codes of `lang.md` section 8 and their titles.
//!
//! A code never changes and is never used again. The first digit is the phase:
//! 0 syntax, 1 names and modules, 2 types, 3 holes, 4 usage, 5 recursion,
//! 6 layout, 7 the kernel. A code the language no longer has is retired: it
//! keeps its row in the table, marked retired, and no constant takes its
//! number. The tests at the end of this file read the table of `lang.md` and
//! are how the reference and the compiler stay in sync.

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
    /// A statement that this place does not take, such as `public` in a block or
    /// in a pattern below the top level.
    STATEMENT_NOT_ALLOWED = 5, "a statement that is not allowed here";
    /// Nesting that passes the depth the parser accepts.
    NESTING_TOO_DEEP = 7, "nesting is too deep";
    /// A path from a root that ends in a folder or names no file.
    MODULE_NOT_FOUND = 1002, "a path from a root reaches no file";
    /// Modules that reach each other around a cycle.
    IMPORT_CYCLE = 1003, "modules form a cycle";
    /// A name that is not in scope.
    UNKNOWN_NAME = 1004, "unknown name";
    /// A name of another module that is not `public`.
    NAME_NOT_PUB = 1005, "a name is not pub";
    /// A forward declaration that no definition follows.
    FORWARD_DECLARATION_HAS_NO_DEFINITION = 1006, "a forward declaration has no definition";
    /// A name that two statements define.
    NAME_DEFINED_TWICE = 1007, "a name is defined twice";
    /// A definition that is `public` where its declaration is not, or the reverse.
    PUB_DISAGREES = 1009, "a definition and its forward declaration disagree on pub";
    /// A module where a type is asked: a module has no type that can be written.
    MODULE_WHERE_A_TYPE_IS_ASKED = 1010, "a module or a root where a type or a value is asked";
    /// The type of a `public` definition or constructor that mentions a private one.
    PUB_SIGNATURE_MENTIONS_A_PRIVATE_NAME = 1011, "a `public` signature mentions a private name";
    /// A label after `function`, `type` or `loop` that nothing nested mentions.
    LABEL_NEVER_MENTIONED = 1012, "a label is never mentioned";
    /// Two roots of the command line with one name, or one directory named twice.
    ROOTS_CLASH = 1013, "a root that is not a directory, two roots with one name, one directory under two names, or a name that is a file and a folder";
    /// A name in a list of attributes that is no attribute.
    UNKNOWN_ATTRIBUTE = 1014, "an unknown attribute";
    /// An attribute before what it cannot apply to, with arguments, twice, or
    /// beside its opposite.
    ATTRIBUTE_DOES_NOT_FIT = 1015, "an attribute that does not fit where it stands";
    /// A term whose type is not the one its place asks for.
    TYPE_MISMATCH = 2001, "type mismatch";
    /// A term whose type the elaborator could not work out.
    CANNOT_INFER = 2002, "cannot infer";
    /// A branch that an earlier branch already covers.
    UNREACHABLE_BRANCH = 2003, "unreachable branch";
    /// Definitions whose universe levels need each other around a cycle.
    UNIVERSE_CYCLE = 2006, "universe levels form a cycle";
    /// A call with too few or too many positional arguments.
    WRONG_NUMBER_OF_ARGUMENTS = 2008, "wrong number of arguments";
    /// An argument by name that names no binder of the callee.
    NO_IMPLICIT_PARAMETER = 2009, "no binder of that name";
    /// A call of something whose type is not a function type.
    NOT_A_FUNCTION = 2010, "a value that is not a function is called";
    /// A path on a value whose type has no field of that name.
    NO_SUCH_FIELD = 2011, "a value has no such field";
    /// A block with no value where the place expects one.
    BLOCK_ENDS_WITH_BINDING = 2012, "a block has no value, and one is expected here";
    /// A `match` on a value of a declared type, or of no inductive type.
    MATCH_WITHOUT_CONSTRUCTORS = 2013, "a match on a value whose type has no constructors to look at";
    /// A constructor that fits the scrutinee and that no branch takes.
    CONSTRUCTOR_HAS_NO_BRANCH = 2014, "a constructor has no branch";
    /// A literal that the integer type its place expects cannot hold.
    U64_LITERAL_DOES_NOT_FIT = 2015, "an integer literal does not fit";
    /// An operator in a type or in an erased argument, where no statement
    /// stands to put it in front of.
    OPERATOR_CANNOT_BE_USED_HERE = 2016, "an operator cannot be used here";
    /// A declared type or former that writes bare `Type` and not its class.
    DECLARATION_WRITES_BARE_TYPE = 2017, "a declaration writes bare `Type`";
    /// A mark or `constant` that does not fit its type, repeats what the type
    /// says, or stands inside a larger type.
    PREFIX_DOES_NOT_FIT = 2018, "a prefix that does not fit, says nothing, or stands inside a larger type";
    /// A type given to a binder of a marked sort, `free Type`, `linear Type`,
    /// `tracked Type` or `ghost Type`, whose class the sort does not hold.
    CLASS_ARGUMENT_DOES_NOT_FIT = 2019, "a class argument does not fit";
    /// An entry of a call or a pattern that is missing, out of order, or
    /// written by name where the callee asks a position, or the reverse.
    ENTRY_NOT_WRITTEN_AS_ASKED = 2020, "an entry is not written as the callee asks";
    /// A `_` where a value runs.
    HOLE_IN_A_RUNTIME_POSITION = 2021, "a hole in a runtime position";
    /// A default on a binder that runs and is not a key, or a default that
    /// does not fit at a call.
    DEFAULT_THE_CALL_CANNOT_LEAVE_OUT = 2022, "a default on a binder the call cannot leave out";
    /// A tuple type, a list of binders, where a tuple value is expected.
    TUPLE_TYPE_WHERE_A_VALUE_IS_EXPECTED = 2023, "a tuple type where a value is expected";
    /// A `.name` that is no constructor of the type the place gives.
    UNKNOWN_CONSTRUCTOR = 2024, "an unknown constructor";
    /// A `.name` where nothing gives the type.
    CONSTRUCTOR_WITH_NOTHING_TO_GIVE_ITS_TYPE = 2025, "a constructor with nothing to give its type";
    /// A `_` or a name as a whole branch that covers exactly one constructor.
    CATCH_ALL_OF_ONE_CONSTRUCTOR = 2026, "a catch-all that covers one constructor";
    /// A block with a value where none is expected, or a binding of a call
    /// that has none.
    BLOCK_HAS_A_VALUE = 2027, "a block has a value, and none is expected here";
    /// A term of runtime code that mentions no runtime variable and is not a
    /// value form, written without `constant`.
    CLOSED_COMPUTATION_WITHOUT_CONST = 2028, "a closed computation without `constant`";
    /// A `constant` whose term does not reduce to a value form.
    CONST_IS_STUCK = 2029, "a `constant` is stuck";
    /// A key given a term that mentions a runtime variable.
    KEY_NOT_CLOSED = 2030, "a key or a constant given a term that is not closed";
    /// A declared or top-level value whose type is used once: of class `linear`
    /// or `tracked`.
    TOP_LEVEL_VALUE_OF_CLASS_ONE = 2031, "a declared value that nothing can give";
    /// A binding whose name is already bound in its scope: a change is
    /// written `mutable x = e`, and there is no shadowing.
    NAME_ALREADY_BOUND = 2032, "a binding takes a name already in scope";
    /// A function whose result is `constant` with a binder declared `linear` or `free`
    /// that is not.
    CHECKER_FUNCTION_WITH_A_RUNTIME_BINDER = 2033, "a function the checker runs has a binder in the program that is not `constant`";
    /// A write to a constant, or a call of a function the checker runs,
    /// under a `match` on a runtime value or inside a loop that runs.
    CONSTANT_WRITTEN_ON_A_RUNTIME_PATH = 2034, "a write to a constant, or a call the checker runs, on a path that depends on the input";
    /// A computed value that holds a token or an address of the checker's
    /// memory where code that runs receives it.
    COMPUTED_VALUE_CANNOT_REACH_RUNTIME = 2035, "a computed value that cannot reach runtime code";
    /// A tuple value, a list of entries, where a type is expected.
    TUPLE_VALUE_WHERE_A_TYPE_IS_EXPECTED = 2036, "a tuple value where a type is expected";
    /// A `type` whose parameter and field have one name: a parameter left
    /// out of the type is reached by its name, as a field is.
    PARAMETER_AND_FIELD_SHARE_A_NAME = 2037, "a parameter and a field of a type share a name";
    /// A `.pointer` on an expression that has no address.
    REF_OF_NO_PLACE = 2038, "`.pointer` or an index on what is no place";
    /// A part literal `m/n` whose `m` or `n` is zero.
    PART_WRITTEN_WITH_A_ZERO = 2039, "a part written with a zero";
    /// A `mutable` on a name that no write changes: a top-level definition.
    WRITE_TO_A_TOP_LEVEL_NAME = 2040, "a write to a top-level definition";
    /// A mention of `main` other than its definition: a call of it, `self`
    /// inside it, or its name as a value.
    MAIN_IS_NAMED = 2041, "a mention of `main`";
    /// A `match` on an `Exited`, which is only given back.
    MATCH_ON_EXITED = 2042, "a `match` on an `Exited`";
    /// An `await` where no state of the machine of an async function can
    /// stand, or outside an async body.
    AWAIT_WHERE_NO_STATE_STANDS = 2043, "an `await` where no async body stops";
    /// What lives across an `await` and no state can keep: a value of the
    /// driver's `Later`, a token in a field of a record, a type that names
    /// what the driver gives.
    NOT_KEPT_ACROSS_AN_AWAIT = 2044, "what lives across an `await` cannot be kept";
    /// A `match` that gives data out of a proof of a proposition of several
    /// constructors, or of fields that are not propositions, or a field of a
    /// proof whose type is no proposition (rule 4 of `lang.md` 1.3).
    DATA_FROM_A_PROOF = 2045, "data taken out of a proof";
    /// What the table gives, written by name (`lang.md` 2.12, 4.7): an
    /// operation of the prelude where the table fills its instance, as
    /// `Less(a, b)` at `u64` for `a < b`, a lambda that is one, an instance
    /// of the table passed by name, `decide` of what an operator decides,
    /// or `natural` or `integer` of an operand that is read so anyway.
    WRITE_THE_OPERATOR = 2046, "a second spelling of what an operator, a name or the table writes";
    /// A field of a constructor of a `proposition type` that is no
    /// proposition, no value the result's indices fix, and of no type that
    /// is objective (`lang.md` 2.4, 3.8).
    FIELD_OF_A_PROPOSITION_NOT_OBJECTIVE = 2047, "a field of a proposition is not objective";
    /// A lemma whose result is `Computes` that is no rule of computation:
    /// its left side is no pattern, its right side may not end below it,
    /// it overlaps another rule, or a pair it makes with a definition does
    /// not convert.
    NO_RULE_OF_COMPUTATION = 2051, "a lemma that states a rule is no rule of computation";
    /// An entry a call writes that leaving it out gives as well: a binder
    /// declared `= _` that the checker finds there, or a default's own
    /// value.
    ENTRY_THAT_LEAVING_OUT_GIVES = 2052, "an entry that leaving out gives as well";
    /// A binder declared `= _` that nothing finds: no later binder and no
    /// result fixes it where unification inverts, and it is no proof, token
    /// or key that the checker decides or searches.
    FOUND_DEFAULT_THAT_NOTHING_FINDS = 2053, "`= _` on a binder that nothing finds";
    /// A call that leaves out a binder it writes, which does not run, and
    /// whose declaration writes no `= _`.
    LEFT_OUT_WITH_NO_FOUND_DEFAULT = 2054, "a binder left out whose declaration writes no `= _`";
    /// An arithmetic goal that section 3.1 could not close.
    ARITHMETIC_HOLE_FAILS = 3001, "an arithmetic hole fails";
    /// An equality goal that section 3.2 could not close.
    EQUALITY_HOLE_FAILS = 3002, "an equality hole fails";
    /// A type that carries a size where `NoSize` is asked for.
    NO_SIZE_FAILS = 3003, "`NoSize` fails";
    /// Bytes that section 3.5 does not read as a value of the type, or not
    /// as the bytes of the value they make below part 1.
    VALID_FAILS = 3005, "`Valid` or `Kept` fails";
    /// A type that reaches a `Mask` whose bound is not below the level that
    /// section 3.6 asks.
    DEPTH_NOT_BELOW_A_LEVEL = 3006, "the depth of a type is not below a level";
    /// A hole of type `Objective(P)` at a `P` that holds what depends on
    /// what a thread has seen, or that nothing decides.
    OBJECTIVE_FAILS = 3007, "`Objective` fails";
    /// An arithmetic goal that the linear facts and the facts of products do
    /// not decide: every model of them gives a product another value than
    /// its factors give (section 3.1).
    ARITHMETIC_HOLE_NOT_DECIDED = 3008, "an arithmetic hole is not decided";
    /// A variable used more or fewer times than the class of its type allows.
    USAGE_DOES_NOT_MATCH = 4001, "usage of `name` does not match its type";
    /// A runtime mention of a definition that only works erased, or of a
    /// `ghost function` that is not free at runtime.
    ERASED_DEFINITION_USED_AT_RUNTIME = 4002, "an erased definition is used at runtime";
    /// A `match` that runs on a value that is not there to look at.
    RUNTIME_MATCH_ON_ERASED_VALUE = 4003, "a runtime match on an erased value";
    /// A lambda or a local function whose body mentions a runtime variable
    /// from outside it.
    CAPTURES_A_RUNTIME_VARIABLE = 4004, "a lambda or a local function captures a runtime variable";
    /// A read of a cell whose content is `.Uninitialized`, or not known to be full.
    CELL_NOT_FULL = 4005, "a read of a cell that is not full";
    /// A cell that holds a value of class `linear` where it ends, at `}` or at
    /// `deallocate`, or where a write would drop that value.
    CELL_CANNOT_DIE = 4006, "a cell that cannot die";
    /// Two addresses, or two indices of one array, that the checker proves
    /// neither the same nor apart.
    INDICES_NEITHER_EQUAL_NOR_APART = 4008, "two addresses neither the same nor apart";
    /// A write `mutable x = e` on a local with no address whose `e` has another
    /// layout than the local.
    MUT_TYPE_DOES_NOT_FIT = 4016, "a `mutable` writes a value of another layout";
    /// A request for a token that no candidate in scope answers.
    NO_ACCESS_HERE = 4018, "there is no access here";
    /// Part 1 of an access asked where less is held, at a write, at the end
    /// of a cell, or at a cut of a content that holds a token with no part.
    ACCESS_NOT_WHOLE = 4019, "an access is not whole";
    /// A request that more than one candidate in scope answers.
    SEVERAL_TOKENS_ANSWER = 4020, "several tokens answer a request";
    /// A call that is no term in a type, in a binding held at `ghost` or in an
    /// erased function.
    ACTION_WHERE_NOTHING_IS_COUNTED = 4021, "a call that takes or gives a value used once stands where nothing is counted";
    /// A request for a token inside a content whose constructor is not
    /// visible where the request stands.
    OPENED_OUTSIDE_ITS_MODULE = 4022, "a value that holds tokens is opened outside its module";
    /// A token that the branches of a `match` leave differently, or that a
    /// loop does not leave as it found it.
    TOKENS_DIFFER_WHERE_PATHS_MEET = 4023, "tokens differ where paths meet";
    /// A second atomic instruction, a call that runs or a loop while the
    /// `Opened` of an `.Atomic` invariant is in scope.
    MORE_THAN_ONE_INSTRUCTION_UNDER_AN_ATOMIC_INVARIANT = 4024, "more than one instruction while an atomic invariant is open";
    /// A `Mask` or an `Opened` in the type of a field, of a state given to
    /// `spawn`, of the content of an invariant or of the kept part of a
    /// `Trade`.
    MASK_OR_OPEN_INVARIANT_STORED = 4025, "a mask, an open invariant or a `Blocking` is stored";
    /// An atomic instruction given an order that it does not admit: a load
    /// at an order that releases, a store at one that acquires, a fence at
    /// `.Relaxed`.
    ORDER_NOT_ADMITTED = 4026, "an order that its instruction does not admit";
    /// A mention inside a lambda of a variable of the enclosing scope whose
    /// type is of class `ghost` and is not objective.
    CAPTURES_A_FACT_NOT_OBJECTIVE = 4028, "a lambda captures a fact that is not objective";
    /// An instruction while the `Opened` of a `.Sequential(cells)` invariant
    /// is held that is not over a sequential cell at one of `cells`.
    NOT_AN_INSTRUCTION_OF_A_SEQUENTIAL_INVARIANT = 4029, "an instruction that a sequential invariant does not admit";
    /// A write in an erased position to a local bound outside it: nothing
    /// there runs, so it changes nothing after it.
    WRITE_IN_AN_ERASED_POSITION = 4030, "a write in an erased position to a local bound outside it";
    /// A recursive call that no argument makes smaller.
    RECURSION_NOT_STRUCTURAL = 5001, "recursion is not structural";
    /// A call to a loop that something runs after.
    LOOP_NAME_NOT_IN_TAIL_POSITION = 5002, "a call to a loop is not in tail position";
    /// A value from an `unbounded` loop in a place that is erased, or an
    /// `unbounded` loop in a tracked function.
    MAY_NOT_END_IN_ERASED_POSITION = 5003, "something that may not end is in an erased position";
    /// A `type` with a field that holds the type itself to the left of an arrow.
    TYPE_NOT_STRICTLY_POSITIVE = 5004, "a type mentions itself where it is not strictly positive";
    /// A recursion that is not structural and for which no measure of the list
    /// goes down.
    CANNOT_PROVE_THAT_IT_ENDS = 5005, "cannot prove that it ends";
    /// A `ghost function` declaration written to run, whose runtime binder or
    /// result has a size.
    ZERO_FUNCTION_HANDLES_A_VALUE_WITH_A_SIZE = 6001, "a `ghost function` written to run handles a value with a size";
    /// A binder that stays at runtime and whose type has no layout.
    RUNTIME_BINDER_HAS_NO_LAYOUT = 6002, "a runtime binder has no layout";
    /// A definition whose call to itself asks for an instance that holds the
    /// one being built, so monomorphization would not end.
    INSTANCE_GROWS_ALONG_A_CYCLE = 6004, "a definition of a cycle gives an instance binder an argument that grows from a binder it reaches again";
    /// A `main` whose type is not `function (host: Host) -> (host)`.
    MAIN_HAS_THE_WRONG_TYPE = 6005, "`main` has the wrong type";
    /// An `external` symbol that two declarations, or two instances of one
    /// generic declaration, give different C types.
    EXTERN_SYMBOL_HAS_TWO_C_TYPES = 6006, "an `external` symbol has two C types";
    /// `LUS6008`: a generic body reads or matches on a binder an instance erases.
    ERASED_AT_AN_INSTANCE = 6008, "an instance erases a binder the generic body reads or matches on";
    /// A declared `free Type` or `linear Type` that the backend's table does not have.
    DECLARED_TYPE_UNKNOWN_TO_THE_BACKEND = 6009, "a declared type in the program that the backend does not know";
    /// An `external` symbol whose argument or result is an array by value,
    /// which C has no form of.
    ARRAY_TO_C_BY_VALUE = 6010, "an array crosses to C by value";
    /// An `external` symbol whose argument or result holds a code address,
    /// which C would call with its own convention.
    CODE_TO_C = 6011, "a code address crosses to C";
    /// A declared C function written with `...` that takes after it what C
    /// promotes or passes in a way of its own, or nothing before it.
    VARIADIC_TAKES_WHAT_C_DOES_NOT_PASS = 6013, "a C function with `...` takes what C does not pass there";
    /// A declared C function named where a function value is asked.
    C_FUNCTION_AS_A_VALUE = 6014, "a declared C function is used as a function value";
    /// An `external` symbol whose argument or result holds a vector, which no
    /// C prototype carries.
    VECTOR_TO_C = 6015, "a vector crosses to C";
    /// A definition the checker accepted and the kernel, the second checker
    /// over the core, refused. It is a bug in the compiler.
    KERNEL_REFUSES_A_DEFINITION = 7001, "the kernel refuses a definition the checker accepted";
    /// A term deeper than the checker goes.
    TERM_TOO_DEEP = 9002, "a term is too deep for the checker";
    /// The compiler found its own data wrong, or a hole of section 3.1
    /// passed the compiler's budget of work.
    INTERNAL_ERROR = 9003, "an error inside the compiler";
    /// A `constant` whose evaluation passed the step limit of the checker.
    CONST_EVALUATION_CUT_SHORT = 9005, "the evaluation of a `constant` was cut short";
    /// A goal on the content of an array that split on more undecided
    /// equalities of indices than the checker takes, a request for a token
    /// whose address is stuck on more scrutinees than it takes, a request
    /// nested in more builds than it makes, or a fact of two tokens left
    /// unstated after as many moves as the checker writes for a statement.
    CONTENT_SPLIT_TOO_OFTEN = 9006, "a goal or a request taken apart or built more than eight times";
}

/// The numbers of the codes the language no longer has. Each keeps its row
/// in the table of `lang.md` section 8, marked retired, and no constant may
/// take its number again.
pub const RETIRED: &[u16] = &[
    6, 1001, 1008, 2004, 2005, 2007, 2050, 3004, 4007, 4009, 4010, 4011, 4012, 4013, 4014, 4015,
    4017, 6003, 6007, 6012, 9001, 9004,
];

/// The "Error" column of the row of a retired code.
const RETIRED_TITLE: &str = "retired";

/// What the code is called: the "Error" column of `lang.md` section 8, word
/// for word. A retired code gives `retired`, and a code with no row gives
/// `unknown error`.
pub fn title(code: Code) -> &'static str {
    if RETIRED.contains(&code.0) {
        return RETIRED_TITLE;
    }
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
        assert_eq!(KERNEL_REFUSES_A_DEFINITION.to_string(), "LUS7001");
        assert_eq!(CONTENT_SPLIT_TOO_OFTEN.to_string(), "LUS9006");
    }

    #[test]
    fn a_code_with_no_row_has_no_title() {
        assert_eq!(title(Code(9999)), "unknown error");
    }

    #[test]
    fn a_retired_code_is_called_retired() {
        for number in RETIRED {
            assert_eq!(title(Code(*number)), "retired", "{}", Code(*number));
        }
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
    fn no_constant_takes_a_retired_number() {
        for (code, title) in TABLE {
            assert!(
                !RETIRED.contains(&code.0),
                "{code} is retired and has a constant again, titled {title:?}"
            );
        }
    }

    #[test]
    fn the_section_eight_table_is_read() {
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
            if RETIRED.contains(&number) {
                assert_eq!(
                    expected, RETIRED_TITLE,
                    "{code} is retired and its row in lang.md is not marked so"
                );
                continue;
            }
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

    #[test]
    fn every_retired_code_keeps_its_row_in_lang_md() {
        let rows: BTreeMap<u16, String> = rows_of_lang_md()
            .into_iter()
            .filter_map(|(code, title)| Some((number_of(&code)?, title)))
            .collect();
        for number in RETIRED {
            assert_eq!(
                rows.get(number).map(String::as_str),
                Some(RETIRED_TITLE),
                "{} is retired and has no row marked retired in lang.md section 8",
                Code(*number)
            );
        }
    }
}
