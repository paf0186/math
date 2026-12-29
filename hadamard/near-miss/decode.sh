#!/bin/bash
set -euo pipefail
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python3 batch.py >raw/kline.csv
for part in 0 1 2; do
    awk -v p="$part" 'NR==1 || (NR-2)%3 == p' raw/kline.csv >"raw/k$part.csv"
    python3 kline/decode.py "raw/k$part.csv" --seed 261207930 -o "raw/d$part.csv" &
    pids[$part]=$!
done
for pid in "${pids[@]}"; do wait "$pid"; done
awk 'NR==1 || FNR!=1' raw/d[012].csv >raw/decoded.csv
