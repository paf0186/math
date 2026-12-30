#!/bin/bash
set -euo pipefail
mkdir -p raw
./census 8 3584 >raw/t8 2>raw/c8
./census 12 288 >raw/t12 2>raw/c12
./census 16 256 >raw/t16 2>raw/c16
cat raw/t8 raw/t12 raw/t16 >raw/trap_inputs
./check_traps <raw/trap_inputs >raw/details.csv
