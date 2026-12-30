#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
. ../../../tools/lean-env.sh
./imports.sh "$@"
lake exe mathlib/cache get
lake build --no-build Mathlib
for patch in "$PWD"/../../../submitted-lean/prime-orders/compat/*.patch; do
    name=${patch##*/}
    repo=.lake/packages/${name%.patch}
    if git -C "$repo" apply --reverse --check "$patch" 2>/dev/null; then
        continue
    fi
    git -C "$repo" apply --check "$patch"
    git -C "$repo" apply "$patch"
done
