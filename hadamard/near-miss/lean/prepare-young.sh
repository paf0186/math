#!/bin/bash
# Stage the port from an immutable local git object in a private build tree.
set -eu
rev=3e2ab58ec9c84f863113c6bb20b3acd8a6d0b4fb
if ! git cat-file -e "$rev^{commit}" 2>/dev/null; then
    git fetch "${1:?Pass the path to the clone containing the after-young port}" "$rev"
fi
mkdir -p Young
git show "$rev:hadamard/after-young/Young/Widths.lean" > Young/Widths.lean
