#!/bin/bash
set -euo pipefail
mkdir -p raw results
make -j3
./test
python3 generate.py >raw/input.csv
python3 four.py >raw/four.csv
for n in {4..32..4}; do
    ./experiment "$n" <raw/input.csv >"raw/run$n.csv"
    if ((n > 4)); then ./experiment "$n" <raw/four.csv >"raw/four$n.csv"; fi
done
for n in 16 20 28 32; do
    cap=6000000000
    if ((n == 16)); then cap=60000000000; fi
    python3 prepare.py "$n" 3
    bash refine.sh "$n" 3 "$cap"
done
python3 polish.py >raw/polishin
./polish 100 <raw/polishin >raw/polished
bash wide.sh
bash decode.sh
bash census.sh
python3 summarize.py
python3 report_tables.py >TABLES.md
