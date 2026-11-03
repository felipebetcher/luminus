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

# The build directory is the published one (scripts/build-cache.sh), brought
# up to date here, since the environment's snapshot may hold an older one or
# none; it stands as `compiler/target`.
owner_repo=$(git remote get-url origin 2>/dev/null | sed -E 's#.*github.com[:/]##; s#\.git$##')
bash scripts/build-cache.sh "${owner_repo:-enjoylifefully/luminus}" || true
if [ -d /opt/luminus/target ] && [ ! -e compiler/target ]; then
    ln -s /opt/luminus/target compiler/target
fi

# cargo takes a source as changed when it is newer than what was built from
# it, and a fresh clone is newer than everything. So every tracked file is
# dated before the cached build, and only the files that differ from the
# commit the cache was built at are dated now: cargo then recompiles what the
# session's branch changed and nothing else. The diff also names the files
# the branch deleted, which `touch -c` does not make again, empty.
if [ -f /opt/luminus/target/commit ]; then
    built=$(head -1 /opt/luminus/target/commit)
    git cat-file -e "$built" 2>/dev/null || git fetch -q origin "$built" 2>/dev/null || true
    if git cat-file -e "$built" 2>/dev/null; then
        git ls-files -z | xargs -0 touch -d '2001-01-01T00:00:00Z'
        git diff --name-only -z "$built" HEAD | xargs -0 -r touch -c
        git ls-files -z --others --exclude-standard | xargs -0 -r touch
        echo "session: build cache built at ${built:0:9}; $(git diff --name-only "$built" HEAD | wc -l | tr -d ' ') files changed since"
    fi
fi

# The build runs in the background in two steps, so that what a session
# needs first is ready first: the tests of `lus_cli` (the fixtures under
# `compiler/tests`, which build the `lus` binary they run), then every other
# test binary. The steps are the two the build cache was built with: cargo
# unifies features per invocation, so another selection, `--bin lus` alone,
# would compile the crates again. The cache keeps the test binaries, one for
# the plain tests of each crate and one for each fixture suite, so a step
# relinks only those of the crates the branch changed; a fixture asked for
# meanwhile waits for the step that holds the lock, then builds its one
# binary. The log says which step is running and when each ended.
(
    cd compiler && nohup sh -c '
        for step in "-p lus_cli --tests" "--workspace --tests"; do
            echo "== cargo build --profile checked $step, $(date +%T)"
            cargo build --profile checked $step
            echo "== done, $(date +%T)"
        done' >/tmp/luminus-build.log 2>&1 &
) || true

echo "cloud session on $(uname -m) Linux: $(clang --version | head -1); $(cargo --version 2>/dev/null); \
the lus_cli tests, then every test are building in the background, log at /tmp/luminus-build.log; \
measure with GNU time, '/usr/bin/time -v', not '/usr/bin/time -l'."
exit 0
