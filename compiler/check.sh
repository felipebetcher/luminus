#!/bin/sh
# Runs every check the compiler has to pass: format, lints, tests. The tests
# run under cargo-nextest, in the `checked` profile of `Cargo.toml`.
set -eu
cd "$(dirname "$0")"

cargo fmt --all --check
cargo clippy --workspace --all-targets -- -D warnings
cargo nextest run --workspace --cargo-profile checked
cargo test --workspace --doc --profile checked
