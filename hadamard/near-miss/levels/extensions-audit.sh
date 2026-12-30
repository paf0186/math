#!/usr/bin/env bash
# Build and check the peak, one-cut and fixed transversal results.
set -euo pipefail
cd "$(dirname "$0")"
. ../../../tools/lean-env.sh
out=${1:-.lake/extension-audits}
mkdir -p "$out"

# Fetch the imported Mathlib modules and their dependencies from the cache.
mapfile -t mods < <(
    awk '/^(public )?import Mathlib[.]/ {print $NF}' \
        $(find Levels -name '*.lean') \
        ../../../submitted-lean/near-miss-threshold/NearMiss/*.lean \
        ../../../submitted-lean/hadamard-orders-after-young-v2/after-young/Young/Widths.lean |
        sort -u
)
lake exe cache get "${mods[@]}" >"$out/cache.log" 2>&1
lake build +Levels.Peak +Levels.OneCut +Levels.Completion.TensorCount \
    >"$out/build.log" 2>&1
for name in Peak OneCut TensorCount; do
    file=${name}Audit.lean
    log=$out/$name.log
    lake env lean -j2 "$file" >"$log" 2>&1
    python3 - "$file" "$log" <<'PY'
from pathlib import Path
import re
import sys

source, log = map(Path, sys.argv[1:])
expected = source.read_text().count("#print axioms")
output = log.read_text()
reports = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", output)
closed = re.findall(r"'([^']+)' does not depend on any axioms", output)
if not expected or len(reports) + len(closed) != expected:
    raise SystemExit(f"Missing or extra axiom reports in {log}")
for theorem, axioms in reports:
    extra = set(re.split(r",\s*", axioms)) - {"propext", "Classical.choice", "Quot.sound"}
    if extra:
        raise SystemExit(f"{theorem} uses {extra}")
print(source, expected)
PY
done
