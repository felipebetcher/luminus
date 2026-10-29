#!/bin/bash
# Brings the build directory of a cloud session to the one the build cache
# workflow published (.github/workflows/build-cache.yml): the asset
# `target-x86_64-linux.tar.zst` of the release `build-cache`, one starting
# state for every session, whatever its branch. It is downloaded into
# /opt/luminus/target when none is there or when the published one was built
# at another commit, with that commit in /opt/luminus/target/commit; a
# session's hook then tells cargo what that commit and the session's differ
# in (scripts/session-start.sh). It runs from the environment's setup script
# (scripts/cloud-setup.sh) and from the hook at every session start, so that
# the environment's snapshot need not be current.
#
# The session's GitHub access is a proxy that serves the REST routes of
# api.github.com and nothing else: a download from github.com itself gives an
# empty file. So the assets are found by the REST listing and fetched by id.
set -u
target=/opt/luminus/target
owner_repo=${1:-enjoylifefully/luminus}
api="repos/$owner_repo/releases/tags/build-cache"
asset_id() {
    gh api "$api" --jq ".assets[] | select(.name == \"$1\") | .id" 2>/tmp/gh.err | head -1
}
fetch() {
    gh api -H "Accept: application/octet-stream" "repos/$owner_repo/releases/assets/$1" 2>>/tmp/gh.err
}
commit_id=$(asset_id commit.txt)
if [ -z "$commit_id" ]; then
    echo "cache: no build cache published or reachable ($(head -1 /tmp/gh.err 2>/dev/null))"
    exit 1
fi
published=$(fetch "$commit_id" | head -1)
local_commit=$(head -1 "$target/commit" 2>/dev/null || true)
if [ -n "$published" ] && [ "$published" = "$local_commit" ]; then
    echo "cache: build directory at ${published:0:9}, the published one"
    exit 0
fi
asset=$(asset_id target-x86_64-linux.tar.zst)
if [ -z "$asset" ]; then
    echo "cache: the release has no build directory asset"
    exit 1
fi
# The machine's snapshot may predate the setup script that installs zstd.
if ! command -v zstd >/dev/null 2>&1; then
    apt-get install -y --no-install-recommends zstd >/dev/null 2>&1 \
        || { apt-get update >/dev/null 2>&1 && apt-get install -y --no-install-recommends zstd >/dev/null 2>&1; } \
        || { echo "cache: zstd is not installed and cannot be"; exit 1; }
fi
if ! fetch "$asset" > /tmp/target.tar.zst; then
    echo "cache: download failed ($(tail -1 /tmp/gh.err 2>/dev/null))"
    rm -f /tmp/target.tar.zst
    exit 1
fi
# Unpacked beside the old directory, which stays if the unpacking fails.
rm -rf /opt/luminus/new
mkdir -p /opt/luminus/new
if ! tar -C /opt/luminus/new -xf /tmp/target.tar.zst --zstd || [ ! -f /opt/luminus/new/target/commit ]; then
    echo "cache: the asset did not unpack; the build directory is as it was"
    rm -rf /opt/luminus/new /tmp/target.tar.zst
    exit 1
fi
rm -f /tmp/target.tar.zst
rm -rf "$target"
mv /opt/luminus/new/target "$target"
rmdir /opt/luminus/new
echo "cache: build directory downloaded, built at $(head -1 "$target/commit" | cut -c1-9), $(du -sh "$target" | cut -f1)"
