#!/bin/sh
# Runs every check the compiler has to pass: format, lints, the links of the
# docs, tests. The tests run under cargo-nextest, in the `checked` profile of
# `Cargo.toml`.
set -eu
cd "$(dirname "$0")"

cargo fmt --all --check
cargo clippy --workspace --all-targets -- -D warnings
# The routines of the three crates that check terms name the routines they
# relate to by intra-doc links (the crate doc of `lus_elab`), so a link that
# does not resolve fails here. The private items are documented too, so a
# link to a private item the linking module can see works, and is no fault.
RUSTDOCFLAGS="-D rustdoc::broken_intra_doc_links -A rustdoc::private_intra_doc_links" \
    cargo doc --no-deps --document-private-items -p lus_core -p lus_kernel -p lus_elab
cargo nextest run --workspace --cargo-profile checked
# The corpus a model learns from stays in one spelling (docs/lang.md 8): the
# library test checks std/ and examples/ with --deny-warnings, and this bench/.
LUS_CACHE=off target/checked/lus check --deny-warnings --root std=../std --root bench=../bench ../bench
cargo test --workspace --doc --profile checked
