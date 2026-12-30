#!/usr/bin/env bash
# Run in the Levels project, with the Mathlib cache already fetched.
set -euo pipefail
cd "$(dirname "$0")"
out=${1:-.lake/audits}
mkdir -p "$out"
lake build Levels >"$out/build.log" 2>&1
for audit in Homogeneous Mixed Boundary Spectrum Three Hall Distance Lower Exception Twelve Twenty Census HallCensus Orientations; do
    file=${audit}Audit.lean
    log=$out/$audit.log
    lake env lean -j1 -DElab.async=false "$file" >"$log" 2>&1
    python3 - "$file" "$log" <<'PY'
import re
import sys
from pathlib import Path

file, log = map(Path, sys.argv[1:])
expected = file.read_text().count('#print axioms')
text = log.read_text()
found = re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]", text)
closed = re.findall(r"'([^']+)' does not depend on any axioms", text)
if not expected or len(found) + len(closed) != expected:
    raise SystemExit(f"Check missing audit output in {log}")
for name, axioms in found:
    extra = set(re.split(r',\s*', axioms)) - {'propext', 'Classical.choice', 'Quot.sound'}
    if extra:
        raise SystemExit(f"{name} uses {extra}")
print(file, expected)
PY
done
