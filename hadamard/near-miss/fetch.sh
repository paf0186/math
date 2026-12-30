#!/bin/bash
set -euo pipefail
mkdir -p data
base=https://users.cecs.anu.edu.au/~bdm/data/hadamard
for f in had{4,8,12,16,20,24,28}.txt had32.txt.gz; do
    if [[ ! -f data/$f ]]; then
        curl --fail --location --retry 3 "$base/$f" -o "data/$f.part"
        mv "data/$f.part" "data/$f"
    fi
done
python3 sample32.py data/had32.txt.gz >data/had32.txt
sha256sum --check checksums
