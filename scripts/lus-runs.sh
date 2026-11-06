#!/bin/bash
# Prints the runs of every program of the repository, one line each, for
# `lus check --runs FILE` (docs/compiler.md 3.9): the roots and the paths of
# one check. `--fix` and `--positional` read every run of a round before they
# write, so one command mends a declaration from every call of the
# repository.
#
#   scripts/lus-runs.sh > runs.txt
#   compiler/target/checked/lus check --fix --runs runs.txt
#
# The library is one run, with its files as git lists them, and so are the
# examples and the bench. A test program under compiler/tests is checked with
# the roots of the file `roots` in its folder, or else the nearest one above
# it: one `NAME=DIR` a line, DIR from that file's folder, `NAME=*` the
# program's own folder, `#` starting a comment (the layout of
# lus_testkit::programs). A folder that holds `main.lus` is one program;
# any other `*.lus` is one, but in a folder a `roots` line names, which is
# a library. Where no `roots` file stands above a program, its folder is the
# root `case` and the library the root `std`. A program that marks the errors
# it expects, `//~`, is kept for them: its run is `--read-only`, so `--fix`
# applies none of its fixes, and `--positional` still reads its places.
set -eu
cd "$(git rev-parse --show-toplevel)"

echo "--root std=std --root bench=bench $(git ls-files 'std/*.lus' | tr '\n' ' ')"
echo "--root std=std --root bench=bench examples bench"

# The `roots` file that governs the program at $1, or nothing.
roots_file() {
    dir=$(dirname "$1")
    while [ "$dir" != "compiler" ] && [ "$dir" != "." ]; do
        if [ -f "$dir/roots" ]; then
            echo "$dir/roots"
            return
        fi
        dir=$(dirname "$dir")
    done
}

# The folders the `roots` files name, which are libraries.
libraries=$(find compiler/tests -name roots -type f | while read -r file; do
    base=$(dirname "$file")
    grep -v '^[[:space:]]*#' "$file" | grep '=' | while IFS= read -r line; do
        path=${line#*=}
        [ "$path" = "*" ] && continue
        (cd "$base/$path" 2>/dev/null && pwd)
    done
done | sort -u)

is_library() {
    here=$(cd "$1" && pwd)
    while [ "$here" != "/" ]; do
        if printf '%s\n' "$libraries" | grep -qxF "$here"; then
            return 0
        fi
        here=$(dirname "$here")
    done
    return 1
}

find compiler/tests -name '*.lus' | sort | while read -r file; do
    dir=$(dirname "$file")
    # A file beside a `main.lus` is part of that program.
    if [ -f "$dir/main.lus" ] && [ "$(basename "$file")" != main.lus ]; then
        continue
    fi
    if is_library "$dir"; then
        continue
    fi
    roots=""
    governing=$(roots_file "$file")
    if [ -n "$governing" ]; then
        base=$(dirname "$governing")
        while IFS= read -r line || [ -n "$line" ]; do
            case "$line" in
                ''|'#'*) continue ;;
            esac
            name=${line%%=*}
            path=${line#*=}
            if [ "$path" = "*" ]; then
                roots="$roots--root $name=$dir "
            else
                roots="$roots--root $name=$base/$path "
            fi
        done < "$governing"
    else
        roots="--root case=$dir --root std=std "
    fi
    marked="$file"
    if [ "$(basename "$file")" = main.lus ]; then
        marked="$dir"
    fi
    if grep -rqF --include='*.lus' '//~' "$marked"; then
        roots="--read-only $roots"
    fi
    echo "$roots$file"
done
