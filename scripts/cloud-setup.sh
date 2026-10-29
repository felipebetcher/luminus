#!/bin/bash
# Provisions a cloud session's machine for this repository. It is the setup
# script of the cloud environment, which runs as root on Ubuntu 24.04 once,
# before the first session, and whose result is cached as a snapshot of the
# disk when it ends within about five minutes. `scripts/session-start.sh` runs
# it again in a session where the machine was not provisioned.
#
# What it installs, and why:
# - clang 21 from apt.llvm.org. The backend prints LLVM IR as text for LLVM 21
#   and calls `clang` to optimize, assemble and link (docs/compiler.md 3.8).
#   Ubuntu 24.04 ships clang 18. `clang` on the path becomes clang 21.
# - GNU time, for the measurements `compiler/bench.sh` reads.
# - the Rust toolchain of `compiler/rust-toolchain.toml`, through rustup.
# - cargo-nextest, which `compiler/check.sh` runs the tests with.
# - the crates of the workspace, fetched, and as much of a build of the tests
#   as fits in the time the cache allows, in `/opt/luminus/target`, which the
#   session links as `compiler/target`.
#
# The network of the environment has to reach, beyond the default list:
#   apt.llvm.org    get.nexte.st
set -eu
export DEBIAN_FRONTEND=noninteractive

repo=${CLAUDE_PROJECT_DIR:-}
if [ -z "$repo" ] || [ ! -f "$repo/compiler/rust-toolchain.toml" ]; then
    repo=$(cd "$(dirname "$0")/.." 2>/dev/null && pwd || true)
fi
if [ ! -f "$repo/compiler/rust-toolchain.toml" ]; then
    repo=$PWD
fi
echo "setup: machine $(uname -m), repository ${repo}"

# ---- clang 21 ----------------------------------------------------------------
if ! clang-21 --version >/dev/null 2>&1; then
    apt-get update
    apt-get install -y --no-install-recommends wget gnupg ca-certificates time zstd
    wget -qO- https://apt.llvm.org/llvm-snapshot.gpg.key | gpg --dearmor -o /usr/share/keyrings/llvm.gpg
    echo "deb [signed-by=/usr/share/keyrings/llvm.gpg] http://apt.llvm.org/noble/ llvm-toolchain-noble-21 main" \
        > /etc/apt/sources.list.d/llvm21.list
    apt-get update
    apt-get install -y --no-install-recommends clang-21 lld-21 libc6-dev
fi
update-alternatives --install /usr/bin/clang clang /usr/bin/clang-21 210
update-alternatives --set clang /usr/bin/clang-21
command -v /usr/bin/time >/dev/null || apt-get install -y --no-install-recommends time
clang --version | head -1

# ---- Rust ----------------------------------------------------------------------
export CARGO_HOME=${CARGO_HOME:-$HOME/.cargo}
export RUSTUP_HOME=${RUSTUP_HOME:-$HOME/.rustup}
export PATH="$CARGO_HOME/bin:$PATH"
if ! command -v rustup >/dev/null 2>&1; then
    wget -qO- https://sh.rustup.rs | sh -s -- -y --no-modify-path --default-toolchain none
fi
channel=$(sed -n 's/^channel = "\(.*\)"/\1/p' "$repo/compiler/rust-toolchain.toml")
rustup toolchain install "$channel" --profile minimal -c rustfmt -c clippy
rustup default "$channel"
cargo --version

# ---- cargo-nextest -------------------------------------------------------------
if ! command -v cargo-nextest >/dev/null 2>&1; then
    if wget -qO- https://get.nexte.st/latest/linux | tar zxf - -C "$CARGO_HOME/bin"; then
        echo "setup: cargo-nextest from get.nexte.st"
    else
        echo "setup: get.nexte.st not reachable; check.sh needs cargo-nextest, install it in the session"
    fi
fi

# ---- the build directory -------------------------------------------------------
# The build cache workflow (.github/workflows/build-cache.yml) publishes the
# build directory of each branch as an asset of the release `build-cache`.
# This downloads the one of the branch the clone is on, else the latest, into
# /opt/luminus/target, with the commit it was built at in
# /opt/luminus/target/commit; `scripts/session-start.sh` then tells cargo what
# that commit and the session's differ in. Where no asset can be downloaded,
# the crates are fetched and built for as long as the cache's budget leaves.
mkdir -p /opt/luminus/target
export CARGO_TARGET_DIR=/opt/luminus/target
cd "$repo/compiler"
branch=$(git rev-parse --abbrev-ref HEAD 2>/dev/null | sed -E 's/-[a-z0-9]{6}$//' | tr '/' '-')
owner_repo=$(git remote get-url origin 2>/dev/null | sed -E 's#.*github.com[:/]##; s#\.git$##')
owner_repo=${owner_repo:-enjoylifefully/luminus}
# The session's GitHub access is a proxy that serves the REST routes of
# api.github.com, not GraphQL and not writes to releases, so the asset is
# found by the REST listing and fetched by its id.
fetched=""
assets=$(gh api "repos/$owner_repo/releases/tags/build-cache" --jq '.assets[] | "\(.id) \(.name)"' 2>/tmp/gh.err || true)
for name in "target-${branch}-x86_64-linux.tar.zst" "target-latest-x86_64-linux.tar.zst"; do
    [ -n "$branch" ] || [ "$name" != "target--x86_64-linux.tar.zst" ] || continue
    id=$(printf '%s\n' "$assets" | awk -v n="$name" '$2 == n {print $1; exit}')
    [ -n "$id" ] || continue
    if gh api -H "Accept: application/octet-stream" "repos/$owner_repo/releases/assets/$id" > /tmp/target.tar.zst 2>>/tmp/gh.err \
        || wget -qO /tmp/target.tar.zst "https://github.com/$owner_repo/releases/download/build-cache/$name"; then
        fetched=$name
        break
    fi
done
if [ -n "$fetched" ]; then
    rm -rf /opt/luminus/target
    tar -C /opt/luminus -xf /tmp/target.tar.zst --zstd || tar -C /opt/luminus -x --use-compress-program=unzstd -f /tmp/target.tar.zst
    rm -f /tmp/target.tar.zst
    echo "setup: build directory from $fetched, built at $(head -1 /opt/luminus/target/commit)"
else
    echo "setup: no build cache asset reachable ($(cat /tmp/gh.err 2>/dev/null | head -1)); building"
    cargo fetch
    timeout 200 sh -c 'cargo build --profile checked -p lus_cli --bin lus && cargo build --profile checked -p lus_cli --tests' || true
fi
echo "setup: done"
