#!/usr/bin/env bash
# Run from paired-widths with the output directory as the only argument.
set -euo pipefail
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
out=${1:?supply an output directory}
mkdir -p "$out"
export TMPDIR=$(realpath "$out")
flags=(-O3 -std=c++17)
c++ "${flags[@]}" ../order-7924/verify_hadamard.cpp -o "$out/verify"
c++ "${flags[@]}" check36.cpp -o "$out/check36"
c++ "${flags[@]}" check_skew.cpp -o "$out/check_skew"
c++ "${flags[@]}" orbits.cpp -o "$out/orbits"

python3 small.py "$out" "$out/verify"
python3 gap_ten.py "$out"
"$out/check36" > "$out/check36.out"
diff -u check36.out "$out/check36.out"
python3 skew.py "$out"
echo "n r label last bits rank parity norm deferred passed"
"$out/check_skew" 0 1 3 < "$out/w3x5"
"$out/check_skew" 0 1 5 < "$out/w3x7"
"$out/check_skew" 0 2 4 5 6 < "$out/w5x3"
"$out/check_skew" 6 2 3 0 < "$out/w7x3"
python3 screen.py "$out/orbits"
