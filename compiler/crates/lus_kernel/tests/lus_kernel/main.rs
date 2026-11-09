//! The integration tests of `lus_kernel`, one module for each former test
//! file, linked as one binary.

// The terms of the refusals, which other modules build programs with too.
#[allow(dead_code)]
#[path = "refuse/fixture.rs"]
mod fixture;
#[allow(dead_code)]
#[path = "refuse/forms.rs"]
mod forms;
#[allow(dead_code)]
#[path = "refuse/tokens.rs"]
mod tokens;

mod action_calls;
mod agree;
mod agree_forms;
mod array_keys;
mod array_lists;
mod atomic;
mod captures;
mod cells;
mod certificate;
mod certificate_rationals;
mod certificate_steps;
mod claims;
mod computed;
mod const_steps;
mod cut_types;
mod decided;
mod dependencies;
mod devices;
mod ending;
mod evidence;
mod filled_proofs;
mod formation;
mod in_hand;
mod integers;
mod key_places;
mod lanes;
mod lengths_given;
mod levels;
mod marks;
mod matching;
mod memory;
mod nested_invariants;
mod open_branches;
mod orders;
mod parts;
mod positivity;
mod refuse;
mod rules;
mod same_goal;
mod size;
mod source;
mod spine;
mod statics;
mod strict;
mod table;
mod tracked_fields;
mod vector_constants;
mod verdicts;
