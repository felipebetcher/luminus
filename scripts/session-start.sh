#!/bin/bash
# Runs when a session starts, from the SessionStart hook of
# `.claude/settings.json`. It does nothing on a machine that is not a cloud
# session. In a cloud session it provisions the machine when the environment's
# setup script did not (`scripts/cloud-setup.sh`), links the cached build
# directory, starts a build of the tests in the background, and prints one
# line the session reads at its start.
if [ "${CLAUDE_CODE_REMOTE:-}" != "true" ]; then
    exit 0
fi
repo=${CLAUDE_PROJECT_DIR:-$(cd "$(dirname "$0")/.." && pwd)}
cd "$repo" || exit 1
export PATH="${CARGO_HOME:-$HOME/.cargo}/bin:$PATH"

if ! clang-21 --version >/dev/null 2>&1 || ! command -v cargo >/dev/null 2>&1; then
    echo "session: provisioning the machine, the environment has no setup script"
    bash scripts/cloud-setup.sh >/tmp/luminus-setup.log 2>&1 || echo "session: setup failed, see /tmp/luminus-setup.log"
fi

# The build directory the setup script warmed, kept across sessions by the
# environment's cache, stands as `compiler/target`.
if [ -d /opt/luminus/target ] && [ ! -e compiler/target ]; then
    ln -s /opt/luminus/target compiler/target
fi

# The tests build in the background; a session that needs them reads the log.
( cd compiler && nohup cargo build --profile checked --workspace --tests >/tmp/luminus-build.log 2>&1 & ) || true

echo "cloud session on $(uname -m) Linux: $(clang --version | head -1); $(cargo --version 2>/dev/null); \
the tests are building in the background, log at /tmp/luminus-build.log; \
measure with GNU time, '/usr/bin/time -v', not '/usr/bin/time -l'."
exit 0
