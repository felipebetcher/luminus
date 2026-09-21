#!/bin/sh
# Runs every check the compiler has to pass: format, lints, tests.
set -eu
cd "$(dirname "$0")"

cargo fmt --all --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace
