#!/usr/bin/env bash
# Pass a scratch directory. The optional second argument is the thread count.
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$1"
cd "$1"
export OMP_NUM_THREADS=${2:-4}
if ! test -f nauty2_8_9/nauty.a; then
    sh "$src/../../census/nauty.sh" >nauty.log 2>&1
fi
flags=(-O3 -std=c++20 -mpopcnt -Wall -Wextra)
g++ "${flags[@]}" -I nauty2_8_9 "$src/twelve.cpp" nauty2_8_9/nauty.a -o twelve
g++ "${flags[@]}" -mavx2 -fopenmp "$src/count.cpp" -o count
./twelve >q6 2>supports.log
python3 -B "$src/arrays.py" 8 >q8
python3 -B "$src/nine.py" >q9
python3 -B "$src/arrays.py" 10 >q10
for q in 6 8 9 10; do
    ./count <"q$q" >"r$q"
done
python3 -B "$src/direct.py" . >direct
python3 -B "$src/check.py" .
python3 -B "$src/../small.py" >small.csv
cmp small.csv "$src/../small.csv"
