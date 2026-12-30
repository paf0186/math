#!/usr/bin/env bash
# Run from a checkout containing the three frozen Lean projects.
set -euo pipefail
cd "$(dirname "$0")/.."
. ../../../tools/lean-env.sh

# Fetch the imported modules and their transitive dependencies from the cache.
# Include the frozen libraries used for the three constructions.
src=../../../submitted-lean
mapfile -t mods < <(awk '/^(public )?import Mathlib[.]/ {print $NF}' \
    Masks/*.lean "$src"/near-miss-threshold/NearMiss/*.lean \
    "$src"/minimum-trades/Switch/*.lean \
    "$src"/hadamard-orders-after-young-v2/after-young/Young/Widths.lean | sort -u)
lake exe cache get "${mods[@]}"
lake build Masks
for audit in *Audit.lean; do
    echo "Checking $audit"
    lake env lean "$audit"
done
python3 scripts/check_block_embedding.py
