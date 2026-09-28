#!/bin/sh
# take.sh WORKTREE: apply the staged diff of an agent's worktree onto the
# main checkout, index included, with a three-way merge where the bases differ.
# Run from anywhere inside the main checkout.
set -eu
wt="$1"
root=$(git rev-parse --show-toplevel)
patch=$(mktemp)
git -C "$wt" add -A
git -C "$wt" diff --cached --binary > "$patch"
cd "$root"
git apply --index --3way "$patch"
rm -f "$patch"
git status --short | head -50
