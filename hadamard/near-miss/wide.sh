#!/bin/bash
set -euo pipefail
jobs=${1:-3}
python3 - "$jobs" <<'PY'
from batch import runs
import sys
ns=int(sys.argv[1])
parts = [open(f'raw/widein{i}', 'w') for i in range(ns)]
for i,a in enumerate(runs()):
    print(a['id'],a['n'],a['rect_steps'],a['rect_y'],file=parts[i%ns])
for f in parts:
    f.close()
PY
for ((j=0; j<jobs; ++j)); do
    ./wider <"raw/widein$j" >"raw/wideout$j" &
    pids[$j]=$!
done
for pid in "${pids[@]}"; do wait "$pid"; done
for ((j=0; j<jobs; ++j)); do cat "raw/wideout$j"; done >raw/wide
