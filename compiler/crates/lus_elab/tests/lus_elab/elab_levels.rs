//! Levels of blocks (`lang.md` 1.4): a mention writes an instance of the
//! levels of a block, and the end of a block names each level at the least
//! it can be before the checker reads its context.

use crate::std_lib;

/// The program checks with no error, and the kernel accepts it.
fn clean(out: &std_lib::Out) {
    assert_eq!(out.codes, Vec::<String>::new(), "{}", out.text);
    assert_eq!(out.kernel, Vec::<String>::new(), "{}", out.dump);
}

#[test]
fn a_definition_is_a_value_of_itself_at_two_instances() {
    let out = std_lib::run(&lus_testkit::program!(
        "a_definition_is_a_value_of_itself_at_two_instances"
    ));
    clean(&out);
    assert!(out.own_levels_of("Z") > 0, "{:?}", out.own_levels);
}

#[test]
fn a_definition_inside_an_invariant_and_above_it_is_at_two_instances() {
    // `Held` stands at the lowest level in the content of an invariant and
    // above the level of `Type` in `big`: two instances, where one level for
    // both would be below itself.
    let out = std_lib::run(&lus_testkit::program!(
        "a_definition_inside_an_invariant_and_above_it_is_at_two_instances"
    ));
    clean(&out);
    assert!(out.own_levels_of("Held") > 0, "{:?}", out.own_levels);
}

#[test]
fn a_lemma_writes_no_level_its_body_alone_names() {
    let out = std_lib::run(&lus_testkit::program!(
        "a_lemma_writes_no_level_its_body_alone_names"
    ));
    clean(&out);
    // A definition that unfolds reads the levels only its body names at the
    // mark of each mention.
    assert!(out.inner_levels_of("kept") > 0, "{:?}", out.inner_levels);
    assert_eq!(out.own_levels_of("kept"), 0, "{:?}", out.own_levels);
    assert_eq!(
        (out.own_levels_of("proved"), out.inner_levels_of("proved")),
        (out.own_levels_of("plain"), out.inner_levels_of("plain")),
        "{:?} {:?}",
        out.own_levels,
        out.inner_levels
    );
}

#[test]
fn a_level_bounded_only_from_below_is_its_least() {
    let out = std_lib::run(&lus_testkit::program!(
        "a_level_bounded_only_from_below_is_its_least"
    ));
    clean(&out);
    // One bound and several: the level is that one, and their greatest.
    assert_eq!(out.own_levels_of("one"), 0, "{:?}", out.own_levels);
    assert_eq!(out.own_levels_of("several"), 0, "{:?}", out.own_levels);
    // The level of the type of a binder stays a level of its own.
    assert!(out.own_levels_of("pass") > 0, "{:?}", out.own_levels);
}

#[test]
fn the_level_of_a_function_type_is_the_greatest_of_its_parts() {
    // The function type in the body is at the level of `A`, so a mention of
    // `arrow` writes that level and the level of its result, which is the
    // same, and nothing more.
    let out = std_lib::run(&lus_testkit::program!(
        "the_level_of_a_function_type_is_the_greatest_of_its_parts"
    ));
    clean(&out);
    assert_eq!(out.own_levels_of("arrow"), 1, "{:?}", out.own_levels);
}

#[test]
fn a_hole_that_is_a_type_is_at_least_its_solution() {
    // Each hole is solved with a type above the lowest level: a sort, a
    // field that is a type, and another hole. With no bound from its
    // solution the level of the hole would be the lowest one, and the kernel
    // would find a cycle through it.
    let out = std_lib::run(&lus_testkit::program!(
        "a_hole_that_is_a_type_is_at_least_its_solution"
    ));
    clean(&out);
}

#[test]
fn some_value_of_a_former_is_at_least_what_it_leaves_out() {
    // The content of an invariant is at the lowest level, and some value
    // of `Tagged` that leaves out a `key` of type `Type` is above it: the
    // kernel finds the cycle in the constraints it derives, the writer's
    // error.
    let out = std_lib::run(&lus_testkit::program!(
        "some_value_of_a_former_is_at_least_what_it_leaves_out"
    ));
    assert_eq!(out.codes, vec!["LUS2006".to_string()], "{}", out.text);
}

#[test]
fn a_solution_names_a_definition_at_the_levels_it_stands_at() {
    let out = std_lib::run(&lus_testkit::program!(
        "a_solution_names_a_definition_at_the_levels_it_stands_at"
    ));
    clean(&out);
    assert_eq!(
        out.at_own_levels_of("all_each"),
        0,
        "{:?}",
        out.at_own_levels
    );
}

#[test]
fn a_mark_in_a_type_is_an_inner_level() {
    let out = std_lib::run(&lus_testkit::program!("a_mark_in_a_type_is_an_inner_level"));
    clean(&out);
    assert!(out.inner_levels_of("Twice") > 0, "{:?}", out.inner_levels);
    assert!(out.inner_levels_of("keep") >= 2, "{:?}", out.inner_levels);
}

#[test]
fn a_record_of_types_holds_a_record_of_its_kind_below_it() {
    let out = std_lib::run(&lus_testkit::program!(
        "a_record_of_types_holds_a_record_of_its_kind_below_it"
    ));
    clean(&out);
}

#[test]
fn a_type_stands_where_a_type_above_it_is_asked() {
    // Read as one level with the level `Holder` keeps, `u64` would put that
    // level at the lowest one, and `Type` would then stand below it.
    let out = std_lib::run(&lus_testkit::program!(
        "a_type_stands_where_a_type_above_it_is_asked"
    ));
    clean(&out);
}

#[test]
fn a_field_of_a_parameter_stands_at_the_instance_of_its_type() {
    let out = std_lib::run(&lus_testkit::program!(
        "a_field_of_a_parameter_stands_at_the_instance_of_its_type"
    ));
    clean(&out);
}
