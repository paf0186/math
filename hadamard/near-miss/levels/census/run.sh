#!/usr/bin/env bash
# Run in a scratch directory supplied as the sole argument.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$1"
cd "$1"
if ! test -f nauty2_8_9/nauty.a; then
    sh "$src/nauty.sh" >nauty.log 2>&1
fi
flags=(-O3 -std=c++20 -mpopcnt -Wall -Wextra)
for program in enumerate checks; do
    g++ "${flags[@]}" -I nauty2_8_9 "$src/$program.cpp" nauty2_8_9/nauty.a -o "$program"
done
g++ "${flags[@]}" "$src/classify.cpp" -o classify
files=()
for n in 8 12 16 20; do
    pids=()
    for p in 0 1 2 3 4; do
        file="order$n.$p"
        files+=("$file")
        (ulimit -v 1550000
         ./enumerate "$n" "$p" "$((32*(n-4)))" >"$file" 2>"$file.log") &
        pids+=($!)
    done
    for pid in "${pids[@]}"; do
        wait "$pid"
    done
done
cat "${files[@]}" >all
./classify 1000000000 <all >classes.csv
./checks <all >orbits 2>edits
python3 "$src/summarize.py" .
gzip -n -9 -c classes.csv >classes.csv.gz
cmp counts.csv "$src/counts.csv"
cmp far.csv "$src/far.csv"
